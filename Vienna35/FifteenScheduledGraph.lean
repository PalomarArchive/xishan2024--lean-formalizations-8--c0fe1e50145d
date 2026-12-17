module
public import Vienna35.FifteenGraphComponent
public import Vienna35.FifteenCertifiedGraphData

@[expose] public section
namespace Vienna35.Fifteen
noncomputable section
open scoped BigOperators Matrix Classical

def graphLabelEnumeration {F : Type} [Fintype F] {q r : Nat} (a : Fin q ≃ F) :
    Fin (q^r) ≃ (Fin r → F) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_fun,
    ← Fintype.card_congr a,Fintype.card_fin,Fintype.card_fin])).symm

def scheduledGraphBranch {F : Type} [Field F] [Fintype F] {q : Nat}
    (g : GraphInput) (decode : Nat → F) (a : Fin q ≃ F) (P : FieldPhase F)
    (j : Fin (q^g.labels.length)) : Config 15 q → ℂ :=
  graphBranch15 g decode a P (graphLabelEnumeration a j)

theorem graphLabelUniform {F : Type} [Field F] [Fintype F] [DecidableEq F] {q : Nat}
    (g : GraphInput) (decode : Nat → F) (a : Fin q ≃ F) (P : FieldPhase F) (hq : q ≠ 0)
    (hG : ∀ i j, graphCoeff g i j = graphCoeff g j i)
    (S : Finset (Fin 15)) (hS : S.card = 7) (hresponse : KernelResponse g decode S)
    (x y : LocalConfig q S) :
    (((q^g.labels.length : Nat) : ℂ)⁻¹) *
      ∑ j, cutCross (scheduledGraphBranch g decode a P j) (scheduledGraphBranch g decode a P j) S x y =
      uniformCutEntry S x y := by
  rw [Finset.mul_sum]
  apply graphBranch15_mixture g decode a P hq hG S hS (graphLabelEnumeration a)
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast pow_ne_zero g.labels.length hq)
  · intro d hd hk
    rw [← Finset.mul_sum]
    have hs := Equiv.sum_comp (graphLabelEnumeration (r := g.labels.length) a)
      (fun j : Fin g.labels.length → F => P.χ (dotProduct (physicalLabels g decode S *ᵥ d) j))
    rw [hs, fullLabel_phase_zero P _ (hresponse d hd hk),mul_zero]

theorem graphLabelPointwise {F : Type} [Field F] [Fintype F] {q : Nat}
    (g : GraphInput) (decode : Nat → F) (a : Fin q ≃ F) (P : FieldPhase F) (hq : q ≠ 0)
    (hG : ∀ i j, graphCoeff g i j = graphCoeff g j i)
    (S : Finset (Fin 15)) (hS : S.card = 7)
    (hi : Function.Injective (physicalCut g decode S).mulVec) :
    BranchCutUniform (scheduledGraphBranch g decode a P) S := by
  intro j x y
  have h :=
    graphBranch15_mixture g decode a P hq hG S hS (J := Unit)
      (fun _ => graphLabelEnumeration a j) (fun _ => 1) (by simp)
      (fun d hd hk => False.elim (hd (hi (hk.trans (Matrix.mulVec_zero _).symm)))) x y
  simpa [scheduledGraphBranch] using h

end
end Vienna35.Fifteen
