module
public import Vienna35.FifteenScheduledTensor
public import Vienna35.FifteenBinaryBranchStates

@[expose] public section
namespace Vienna35.Fifteen
noncomputable section
open scoped BigOperators Matrix Classical

theorem scalar_three_shared_average {J : Type*} [Fintype J]
    (p u v z : J → ℂ) (U V Z : ℂ)
    (hu : (∑ j,p j * u j) = U) (hv : (∑ j,p j * v j) = V)
    (hz : (∑ j,p j * z j) = Z)
    (hfixed : ((∀ j,u j = U) ∧ (∀ j,v j = V)) ∨
      ((∀ j,u j = U) ∧ (∀ j,z j = Z)) ∨ ((∀ j,v j = V) ∧ (∀ j,z j = Z))) :
    (∑ j, p j * u j * v j * z j) = U*V*Z := by
  rcases hfixed with h|h|h
  · simp_rw [h.1,h.2]
    rw [← hz, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · simp_rw [h.1,h.2]
    rw [← hv,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · simp_rw [h.1,h.2]
    rw [← hu,Finset.sum_mul,Finset.sum_mul]

def binarySignBranches (u v : Fin 4 → BinaryConfig 15 → ℂ)
    (j : Fin 2) : Fin 4 → BinaryConfig 15 → ℂ := if j=0 then u else v

theorem uniformCutEntry_binary (S : Finset (Fin 15)) (hS : S.card = 7)
    (x y : LocalConfig 2 S) :
    uniformCutEntry S x y =
      @ite ℂ ((x : BinaryLocal S) = (y : BinaryLocal S))
        (Classical.propDecidable _) (1/128) 0 := by
  unfold uniformCutEntry
  rw [hS]
  split_ifs <;> first | contradiction | norm_num

theorem binary_schedule_ensemble {b c N ny nz : Nat} {l : List SharedLabel}
    (h : verifyShare l N 2 ny nz = true) (hN : N ≠ 0) (hy : ny ≠ 0) (hz : nz ≠ 0)
    (v : Fin ny → Config 15 b → ℂ) (z : Fin nz → Config 15 c → ℂ)
    (hv : ∀ S : Finset (Fin 15), S.card = 7 → ∀ x y : LocalConfig b S,
      ((ny : ℂ)⁻¹ * ∑ j, cutCross (v j) (v j) S x y) = uniformCutEntry S x y)
    (hw : ∀ S : Finset (Fin 15), S.card = 7 → ∀ x y : LocalConfig c S,
      ((nz : ℂ)⁻¹ * ∑ j, cutCross (z j) (z j) S x y) = uniformCutEntry S x y)
    (hsep : ∀ S : Finset (Fin 15), S.card = 7 →
      (outsideEveryLogicalSupport S ∧ BranchCutUniform v S) ∨
      (outsideEveryLogicalSupport S ∧ BranchCutUniform z S) ∨
      (BranchCutUniform v S ∧ BranchCutUniform z S)) :
    ∃ (u : Fin (l.length*4) → Config 15 (2*b*c) → ℂ) (w : Fin (l.length*4) → ℂ),
      CouplingEnsemble u w := by
  obtain ⟨H1,H2,H3⟩ := laws_of_verifyShare h hN (by decide) hy hz
  obtain ⟨u₀,u₁,huAvg,huCond⟩ := binary15_actual_branches
  let uChoose (j : Fin l.length) := binarySignBranches u₀ u₁ (scheduleLabel l Prod.fst 2 H1.hn j)
  let uPhysical (j : Fin l.length) (k : Fin 4) : Config 15 2 → ℂ := uChoose j k
  let vChoose := scheduledFactor H2 v
  let zChoose := scheduledFactor H3 z
  let T : Fin l.length × Fin 4 → Config 15 (2*b*c) → ℂ :=
    tensorShared (tensorShared (fun p => uPhysical p.1 p.2) (vChoose ∘ Prod.fst)) (zChoose ∘ Prod.fst)
  let aW : Fin l.length × Fin 4 → ℂ := fun p => sqrtMass (scheduleMass l N p.1 / 4)
  have hE : CouplingEnsemble T aW := by
    intro S hS x y
    have hS' : S.card = 7 := hS
    let a := ungroupConfig (2*b) c x
    let t := ungroupConfig (2*b) c y
    let a' := ungroupConfig 2 b a.1
    let t' := ungroupConfig 2 b t.1
    let p (j : Fin l.length) : ℂ := (scheduleMass l N j : ℂ)
    let X (j : Fin l.length) := branchCut15 (uChoose j) S a'.1 t'.1
    let Y (j : Fin l.length) := cutCross (vChoose j) (vChoose j) S a'.2 t'.2
    let Z (j : Fin l.length) := cutCross (zChoose j) (zChoose j) S a.2 t.2
    let U₀ := uniformCutEntry S a'.1 t'.1
    let V₀ := uniformCutEntry S a'.2 t'.2
    let Z₀ := uniformCutEntry S a.2 t.2
    have hnorm {u : ℂ} {dec : Decidable ((a'.1 : BinaryLocal S) = (t'.1 : BinaryLocal S))}
        (hh : u = @ite ℂ ((a'.1 : BinaryLocal S) = (t'.1 : BinaryLocal S)) dec (1/128) 0) :
        u = U₀ := by
      by_cases he : a'.1 = t'.1
      · have he' : (a'.1 : BinaryLocal S) = (t'.1 : BinaryLocal S) := he
        rw [if_pos he'] at hh
        simpa [U₀,uniformCutEntry,hS',he] using hh
      · have he' : (a'.1 : BinaryLocal S) ≠ (t'.1 : BinaryLocal S) := he
        rw [if_neg he'] at hh
        simpa [U₀,uniformCutEntry,hS',he] using hh
    have hp (j : Fin l.length) : 0 ≤ scheduleMass l N j := by unfold scheduleMass; positivity
    have hwt (j : Fin l.length) :
        scheduleAmplitude l N j * star (scheduleAmplitude l N j) = p j :=
      sqrtMass_sq _ (hp j)
    have hX : (∑ j,p j * X j) = U₀ := by
      have hh := schedule_expected_fin l Prod.fst H1.hN H1.hn H1.bound H1.marg
        (fun j => branchCut15 (binarySignBranches u₀ u₁ j) S a'.1 t'.1)
      simp_rw [hwt] at hh
      change (∑ j,p j * X j) = _ at hh
      rw [hh,Fin.sum_univ_two]
      have hh' := hnorm (huAvg S hS' a'.1 t'.1)
      simpa [binarySignBranches,one_div] using hh'
    have hY : (∑ j,p j * Y j) = V₀ := by
      have he := scheduledFactor_uniform H2 v hv S hS a'.2 t'.2
      simp_rw [hwt] at he
      simpa [Y,V₀,uniformCutEntry,hS'] using he
    have hZ : (∑ j,p j * Z j) = Z₀ := by
      have he := scheduledFactor_uniform H3 z hw S hS a.2 t.2
      simp_rw [hwt] at he
      simpa [Z,Z₀,uniformCutEntry,hS'] using he
    have hfixX (ho : outsideEveryLogicalSupport S) (j : Fin l.length) : X j = U₀ := by
      rcases huCond S hS' ho a'.1 t'.1 with ⟨h0,h1⟩
      by_cases he : scheduleLabel l Prod.fst 2 H1.hn j = 0
      · have hh' := hnorm h0
        simpa [X,uChoose,binarySignBranches,he] using hh'
      · have hh' := hnorm h1
        simpa [X,uChoose,binarySignBranches,he] using hh'
    have hfixY (ho : BranchCutUniform v S) (j : Fin l.length) : Y j = V₀ :=
      ho _ _ _
    have hfixZ (ho : BranchCutUniform z S) (j : Fin l.length) : Z j = Z₀ :=
      ho _ _ _
    have hscalar := scalar_three_shared_average p X Y Z U₀ V₀ Z₀ hX hY hZ (by
      rcases hsep S hS' with h|h|h
      · exact Or.inl ⟨hfixX h.1,hfixY h.2⟩
      · exact Or.inr (Or.inl ⟨hfixX h.1,hfixZ h.2⟩)
      · exact Or.inr (Or.inr ⟨hfixY h.1,hfixZ h.2⟩))
    have hsplit (j : Fin l.length) (k : Fin 4) :
        cutCross (T (j,k)) (T (j,k)) S x y =
          cutCross (uPhysical j k) (uPhysical j k) S a'.1 t'.1 * Y j * Z j := by
      unfold T
      rw [tensorShared_cut,tensorShared_cut]
      rfl
    have hmass (j : Fin l.length) (k : Fin 4) :
        aW (j,k) * star (aW (j,k)) = p j / 4 := by
      unfold aW
      rw [sqrtMass_sq _ (div_nonneg (hp j) (by norm_num))]
      simp [p]
    rw [Fintype.sum_prod_type]
    simp_rw [hsplit,hmass]
    rw [← hS]
    change _ = uniformCutEntry S x y
    rw [← uniformCutEntry_tensor S x y]
    change _ = uniformCutEntry S a.1 t.1 * Z₀
    rw [← uniformCutEntry_tensor S a.1 t.1]
    change _ = U₀*V₀*Z₀
    rw [← hscalar]
    apply Finset.sum_congr rfl
    intro j _
    have hXdef : X j = (1/4 : ℂ) *
        ∑ k, cutCross (uPhysical j k) (uPhysical j k) S a'.1 t'.1 := rfl
    rw [hXdef]
    simp only [div_eq_mul_inv,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  let e : Fin (l.length*4) ≃ Fin l.length × Fin 4 := finProdFinEquiv.symm
  refine ⟨T ∘ e,aW ∘ e,?_⟩
  intro S hS x y
  exact (Equiv.sum_comp e (fun p => aW p * star (aW p) * cutCross (T p) (T p) S x y)).trans
    (hE S hS x y)

#print axioms Vienna35.Fifteen.binary_schedule_ensemble
end
end Vienna35.Fifteen
