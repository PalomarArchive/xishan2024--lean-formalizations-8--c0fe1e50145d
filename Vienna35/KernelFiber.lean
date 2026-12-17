module
public import Mathlib.Tactic

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical

def rowDot {A F : Type*} [Fintype A] [Field F] (x u : A → F) : F := ∑ i, u i * x i

theorem rowDot_complement_sum {A F : Type*} [Fintype A] [Field F] (x u : A → F) (i : A) :
    rowDot x u = (∑ j : {j : A // j ≠ i}, u j * x j) + u i * x i := by
  classical
  rw [rowDot, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  congr 1
  rw [Finset.sum_subtype]
  intro j
  simp

/-- A row orthogonal to a nonzero word is uniquely determined by all but
one of its entries, with that entry solved over the field. -/
def kernelRowEquiv {A F : Type*} [Fintype A] [Field F] (x : A → F) (i : A)
    (hi : x i ≠ 0) : {u : A → F // rowDot x u = 0} ≃ ({j : A // j ≠ i} → F) where
  toFun u j := u.val j
  invFun u := ⟨fun j => if hj : j = i then -(∑ l : {l : A // l ≠ i}, u l * x l) / x i
    else u ⟨j,hj⟩, by
      rw [rowDot_complement_sum _ _ i]
      have hx (j : {j : A // j ≠ i}) :
        (if h : j.val = i then -(∑ l : {l : A // l ≠ i}, u l * x l) / x i
          else u ⟨j.val,h⟩) = u j := by
        rw [dif_neg j.property]
      simp only [hx, dite_true]
      rw [div_mul_cancel₀ _ hi, add_neg_cancel]⟩
  left_inv u := by
    apply Subtype.ext
    funext j
    by_cases hj : j = i
    · subst j
      have hh := u.2
      rw [rowDot_complement_sum _ _ i] at hh
      simp only [dif_pos rfl]
      apply (div_eq_iff hi).mpr
      linear_combination -hh
    · simp [hj]
  right_inv u := by
    funext j
    change (if h : j.val = i then _ else u ⟨j.val,h⟩) = u j
    rw [dif_neg j.property]

theorem card_kernelRow {A F : Type*} [Fintype A] [Fintype F] [Field F]
    (x : A → F) (i : A) (hi : x i ≠ 0) :
    Fintype.card {u : A → F // rowDot x u = 0} =
      (Fintype.card F) ^ (Fintype.card A - 1) := by
  rw [Fintype.card_congr (kernelRowEquiv x i hi)]
  simp [Fintype.card_subtype_compl]

#print axioms Vienna35.card_kernelRow
end
end Vienna35
