module
public import Vienna35.FifteenScheduledGraph
public import Vienna35.FifteenMixDisjoint
public import Vienna35.FifteenBinaryScheduleAssembly
public import Vienna35.ElevenPhysicalState

@[expose] public section
namespace Vienna35.Fifteen
noncomputable section
open scoped BigOperators Matrix Classical

structure Factor15 (q n : Nat) where
  branch : Fin n → Config 15 q → ℂ
  masks : List Nat
  mean : ∀ S : Finset (Fin 15), S.card = 7 → ∀ x y : LocalConfig q S,
    ((n : ℂ)⁻¹ * ∑ j, cutCross (branch j) (branch j) S x y) = uniformCutEntry S x y
  fixed : ∀ S : Finset (Fin 15), S.card = 7 → cutMask S ∉ masks → BranchCutUniform branch S

def graphFactor15 {F : Type} [Field F] [Fintype F] [DecidableEq F] {q : Nat}
    {g : GraphInput} {decode : Nat → F} (C : GraphDataVerified g decode)
    (a : Fin q ≃ F) (P : FieldPhase F) (hq : q ≠ 0)
    (hG : ∀ i j, graphCoeff g i j = graphCoeff g j i) : Factor15 q (q^g.labels.length) where
  branch := scheduledGraphBranch g decode a P
  masks := C.bad.map Prod.fst
  mean S hS := graphLabelUniform _ _ _ _ hq hG S hS (checked_all_kernelResponses C S hS)
  fixed S hS h := graphLabelPointwise _ _ _ _ hq hG S hS (unexceptional_full_rank C S hS h)

def absentFactor15 : Factor15 1 1 where
  branch _ _ := 1
  masks := []
  mean S _ x y := by
    rw [Subsingleton.elim y x]
    simp [cutCross,crossReduction,uniformCutEntry,ComplementConfig]
  fixed S _ _ j x y := by
    rw [Subsingleton.elim y x]
    simp [cutCross,crossReduction,uniformCutEntry,ComplementConfig]

theorem masksFixedFromDisjoint {a b c nx ny nz : Nat}
    (A : Factor15 a nx) (B : Factor15 b ny) (C : Factor15 c nz)
    (h : ∀ m, ¬(m∈A.masks ∧ m∈B.masks) ∧ ¬(m∈A.masks ∧ m∈C.masks) ∧
      ¬(m∈B.masks ∧ m∈C.masks))
    (S : Finset (Fin 15)) (hS : S.card = 7) :
    (BranchCutUniform A.branch S ∧ BranchCutUniform B.branch S) ∨
      (BranchCutUniform A.branch S ∧ BranchCutUniform C.branch S) ∨
      (BranchCutUniform B.branch S ∧ BranchCutUniform C.branch S) := by
  obtain ⟨hab,hac,hbc⟩ := h (cutMask S)
  by_cases ha : cutMask S ∈ A.masks
  · exact Or.inr (Or.inr ⟨B.fixed S hS (fun hb => hab ⟨ha,hb⟩),
      C.fixed S hS (fun hc => hac ⟨ha,hc⟩)⟩)
  · by_cases hb : cutMask S ∈ B.masks
    · exact Or.inr (Or.inl ⟨A.fixed S hS ha,C.fixed S hS (fun hc => hbc ⟨hb,hc⟩)⟩)
    · exact Or.inl ⟨A.fixed S hS ha,B.fixed S hS hb⟩

theorem mainFactor_ensemble {a b c N nx ny nz : Nat} {l : List SharedLabel}
    (h : verifyShare l N nx ny nz = true) (hN : N ≠ 0) (hx : nx ≠ 0) (hy : ny ≠ 0) (hz : nz ≠ 0)
    (A : Factor15 a nx) (B : Factor15 b ny) (C : Factor15 c nz)
    (hdis : ∀ m, ¬(m∈A.masks ∧ m∈B.masks) ∧ ¬(m∈A.masks ∧ m∈C.masks) ∧
      ¬(m∈B.masks ∧ m∈C.masks)) :
    ∃ (t : Fin l.length → Config 15 (a*b*c) → ℂ) (w : Fin l.length → ℂ),
      CouplingEnsemble t w := by
  obtain ⟨t,ht⟩ := mainSchedule_ensemble h hN hx hy hz A.branch B.branch C.branch
    A.mean B.mean C.mean (masksFixedFromDisjoint A B C hdis)
  exact ⟨t,_,ht⟩

theorem binaryFactor_ensemble {b c N ny nz : Nat} {l : List SharedLabel}
    (h : verifyShare l N 2 ny nz = true) (hN : N ≠ 0) (hy : ny ≠ 0) (hz : nz ≠ 0)
    (B : Factor15 b ny) (C : Factor15 c nz)
    (hdis : ∀ m, ¬(m∈indexedCosetSupports ∧ m∈B.masks) ∧
      ¬(m∈indexedCosetSupports ∧ m∈C.masks) ∧ ¬(m∈B.masks ∧ m∈C.masks)) :
    ∃ (t : Fin (l.length*4) → Config 15 (2*b*c) → ℂ) (w : Fin (l.length*4) → ℂ),
      CouplingEnsemble t w := by
  apply binary_schedule_ensemble h hN hy hz B.branch C.branch B.mean C.mean
  intro S hS
  obtain ⟨hab,hac,hbc⟩ := hdis (cutMask S)
  by_cases ha : cutMask S ∈ indexedCosetSupports
  · exact Or.inr (Or.inr ⟨B.fixed S hS (fun hb => hab ⟨ha,hb⟩),
      C.fixed S hS (fun hc => hac ⟨ha,hc⟩)⟩)
  · by_cases hb : cutMask S ∈ B.masks
    · exact Or.inr (Or.inl ⟨outsideEveryLogicalSupport_of_cutMask hS ha,
       C.fixed S hS (fun hc => hbc ⟨hb,hc⟩)⟩)
    · exact Or.inl ⟨outsideEveryLogicalSupport_of_cutMask hS ha,B.fixed S hS hb⟩

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem graph4_symm15 : ∀ i j : Fin 15, graphCoeff graph4 i j = graphCoeff graph4 j i := by decide +kernel
theorem graph3_symm15 : ∀ i j : Fin 15, graphCoeff graph3 i j = graphCoeff graph3 j i := by decide +kernel
theorem graph5_symm15 : ∀ i j : Fin 15, graphCoeff graph5 i j = graphCoeff graph5 j i := by decide +kernel
theorem graph3b_symm15 : ∀ i j : Fin 15, graphCoeff graph3binary i j = graphCoeff graph3binary j i := by decide +kernel
theorem graph5b_symm15 : ∀ i j : Fin 15, graphCoeff graph5binary i j = graphCoeff graph5binary j i := by decide +kernel

def factor4 : Factor15 4 16 :=
  graphFactor15 dataQ4 (Fintype.equivFinOfCardEq Eleven.card_F4).symm Eleven.manuscriptPhase
    (by decide) graph4_symm15
def factor3 : Factor15 3 27 :=
  graphFactor15 dataQ3 (ZMod.finEquiv 3).toEquiv (Thirteen.primePhase 3)
    (by decide) graph3_symm15
def factor5 : Factor15 5 5 :=
  graphFactor15 dataQ5 (ZMod.finEquiv 5).toEquiv (Thirteen.primePhase 5)
    (by decide) graph5_symm15
def factor3b : Factor15 3 27 :=
  graphFactor15 dataQ3B (ZMod.finEquiv 3).toEquiv (Thirteen.primePhase 3)
    (by decide) graph3b_symm15
def factor5b : Factor15 5 5 :=
  graphFactor15 dataQ5B (ZMod.finEquiv 5).toEquiv (Thirteen.primePhase 5)
    (by decide) graph5b_symm15

theorem factor4_masks : factor4.masks = Q4BadMasks := Q4BadMasks_eq
theorem factor3_masks : factor3.masks = Q3BadMasks := Q3BadMasks_eq
theorem factor5_masks : factor5.masks = Q5BadMasks := Q5BadMasks_eq
theorem factor3b_masks : factor3b.masks = Q3BBadMasks := Q3BBadMasks_eq
theorem factor5b_masks : factor5b.masks = Q5BBadMasks := Q5BBadMasks_eq

theorem actual_rankRow_ensembles :
    ∀ a R, (a,R) ∈ rankRows →
      ∃ (u : Fin R → Config 15 a → ℂ) (w : Fin R → ℂ), CouplingEnsemble u w := by
  intro a R ha
  simp only [rankRows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ha
  rcases ha with ha|ha|ha|ha|ha|ha|ha|ha|ha|ha|ha|ha <;> obtain ⟨rfl,rfl⟩ := ha
  all_goals
    first
    | apply mainFactor_ensemble schedule_1_verified.1 (by decide) (by decide) (by decide) (by decide)
        absentFactor15 absentFactor15 absentFactor15
    | apply binaryFactor_ensemble schedule_2_verified.1 (by decide) (by decide) (by decide) absentFactor15 absentFactor15
    | apply mainFactor_ensemble schedule_3_verified.1 (by decide) (by decide) (by decide) (by decide)
        absentFactor15 factor3 absentFactor15
    | apply mainFactor_ensemble schedule_4_verified.1 (by decide) (by decide) (by decide) (by decide)
        factor4 absentFactor15 absentFactor15
    | apply mainFactor_ensemble schedule_5_verified.1 (by decide) (by decide) (by decide) (by decide)
        absentFactor15 absentFactor15 factor5
    | apply binaryFactor_ensemble schedule_6_verified.1 (by decide) (by decide) (by decide) factor3b absentFactor15
    | apply binaryFactor_ensemble schedule_10_verified.1 (by decide) (by decide) (by decide) absentFactor15 factor5b
    | apply mainFactor_ensemble schedule_12_verified.1 (by decide) (by decide) (by decide) (by decide)
        factor4 factor3 absentFactor15
    | apply mainFactor_ensemble schedule_15_verified.1 (by decide) (by decide) (by decide) (by decide)
        absentFactor15 factor3 factor5
    | apply mainFactor_ensemble schedule_20_verified.1 (by decide) (by decide) (by decide) (by decide)
        factor4 absentFactor15 factor5
    | apply binaryFactor_ensemble schedule_30_verified.1 (by decide) (by decide) (by decide) factor3b factor5b
    | apply mainFactor_ensemble schedule_60_verified.1 (by decide) (by decide) (by decide) (by decide)
        factor4 factor3 factor5
  all_goals
    intro m
    simp only [absentFactor15,List.not_mem_nil,false_and,and_false,not_false_eq_true,true_and,and_true,
      factor4_masks,factor3_masks,factor5_masks,factor3b_masks,factor5b_masks]
  all_goals
    first
    | trivial
    | exact (main_exception_masks_disjoint m)
    | exact (main_exception_masks_disjoint m).1
    | exact (main_exception_masks_disjoint m).2.1
    | exact (main_exception_masks_disjoint m).2.2
    | exact (binary_exception_masks_disjoint m)
    | exact (binary_exception_masks_disjoint m).1
    | exact (binary_exception_masks_disjoint m).2.1

#print axioms Vienna35.Fifteen.actual_rankRow_ensembles
end
end Vienna35.Fifteen
