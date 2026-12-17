module
public import Vienna35.FifteenRangeCoupling

@[expose] public section
namespace Vienna35.Fifteen
noncomputable section
open scoped BigOperators Matrix Classical

def uniformCutEntry {n q : Nat} (S : Finset (Fin n)) (x y : LocalConfig q S) : ℂ :=
  if x=y then (((q^S.card : Nat) : ℂ)⁻¹) else 0

def BranchCutUniform {n q : Nat} {J : Type*} (u : J → Config n q → ℂ)
    (S : Finset (Fin n)) : Prop :=
  ∀ j x y, cutCross (u j) (u j) S x y = uniformCutEntry S x y

theorem uniformCutEntry_tensor {n a b : ℕ} (S : Finset (Fin n))
    (x y : LocalConfig (a*b) S) :
    uniformCutEntry S (ungroupConfig a b x).1 (ungroupConfig a b y).1 *
      uniformCutEntry S (ungroupConfig a b x).2 (ungroupConfig a b y).2 =
      uniformCutEntry S x y := by
  have he : (ungroupConfig a b x).1 = (ungroupConfig a b y).1 ∧
    (ungroupConfig a b x).2 = (ungroupConfig a b y).2 ↔ x = y :=
    Prod.ext_iff.symm.trans (ungroupConfig a b).apply_eq_iff_eq
  by_cases h : x=y
  · subst y
    simp [uniformCutEntry,mul_pow,mul_comm]
  · by_cases h1 : (ungroupConfig a b x).1 = (ungroupConfig a b y).1
    · have h2 : (ungroupConfig a b x).2 ≠ (ungroupConfig a b y).2 :=
        fun h2 => h (he.mp ⟨h1,h2⟩)
      simp [uniformCutEntry,h,h1,h2]
    · simp [uniformCutEntry,h,h1]

def tensorShared {n a b : ℕ} {J : Type*} (u : J → Config n a → ℂ)
    (v : J → Config n b → ℂ) : J → Config n (a*b) → ℂ :=
  fun j => groupedTensor (u j) (v j)

theorem tensorShared_cut {n a b : ℕ} {J : Type*} (u : J → Config n a → ℂ)
    (v : J → Config n b → ℂ) (j : J) (S : Finset (Fin n)) (x y : LocalConfig (a*b) S) :
    cutCross (tensorShared u v j) (tensorShared u v j) S x y =
      cutCross (u j) (u j) S (ungroupConfig a b x).1 (ungroupConfig a b y).1 *
      cutCross (v j) (v j) S (ungroupConfig a b x).2 (ungroupConfig a b y).2 :=
  groupedTensor_cut _ _ _ _ _

theorem tensorShared_branch_uniform {n a b : ℕ} {J : Type*}
    (u : J → Config n a → ℂ) (v : J → Config n b → ℂ) (S : Finset (Fin n))
    (hu : BranchCutUniform u S) (hv : BranchCutUniform v S) :
    BranchCutUniform (tensorShared u v) S := by
  intro j x y
  rw [tensorShared_cut,hu,hv,uniformCutEntry_tensor]

/-- Averaging shared labels is valid when at most one factor can exhibit
label-dependent interference on each cut. -/
theorem tensorShared_ensemble {n a b : ℕ} {J : Type*} [Fintype J]
    (u : J → Config n a → ℂ) (v : J → Config n b → ℂ) (w : J → ℂ)
    (hu : CouplingEnsemble u w) (hv : CouplingEnsemble v w)
    (hsep : ∀ S : Finset (Fin n), S.card = n/2 → BranchCutUniform u S ∨ BranchCutUniform v S) :
    CouplingEnsemble (tensorShared u v) w := by
  intro S hS x y
  let z := ungroupConfig a b x
  let t := ungroupConfig a b y
  have hU : (∑ j, w j * star (w j) * cutCross (u j) (u j) S z.1 t.1) =
      uniformCutEntry S z.1 t.1 := by simpa [uniformCutEntry,hS] using hu S hS z.1 t.1
  have hV : (∑ j, w j * star (w j) * cutCross (v j) (v j) S z.2 t.2) =
      uniformCutEntry S z.2 t.2 := by simpa [uniformCutEntry,hS] using hv S hS z.2 t.2
  rw [← hS]
  change _ = uniformCutEntry S x y
  rw [← uniformCutEntry_tensor S x y]
  change _ = uniformCutEntry S z.1 t.1 * uniformCutEntry S z.2 t.2
  simp_rw [tensorShared_cut]
  rcases hsep S hS with h|h
  · rw [← hV,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [h j]
    ring
  · rw [← hU,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [h j]
    ring

#print axioms Vienna35.Fifteen.tensorShared_ensemble
end
end Vienna35.Fifteen
