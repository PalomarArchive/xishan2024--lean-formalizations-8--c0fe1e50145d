module
public import Vienna35.PolynomialRootBound
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace Vienna35
open scoped BigOperators Classical

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The sum of per-column budgets over permutations is bounded by the
product of the column sums, with no extraneous factorial. Transpose for rows. -/
theorem sum_perm_prod_le_prod_sum (b : J → J → ℝ)
    (hb : ∀ i j, 0 ≤ b i j) :
    (∑ p : Equiv.Perm J, ∏ j, b (p j) j) ≤ ∏ j, ∑ i, b i j := by
  let e : Equiv.Perm J ↪ (J → J) := ⟨fun p => p, fun _ _ h => Equiv.ext (congrFun h)⟩
  let f (u : J → J) : ℝ := ∏ j, b (u j) j
  calc
    _ = ∑ u ∈ Finset.univ.map e, f u := (Finset.sum_map _ e f).symm
    _ ≤ ∑ u, f u := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun u _ _ => Finset.prod_nonneg fun j _ => hb (u j) j)
    _ = _ := (Fintype.prod_sum (fun j i => b i j)).symm

/-- A common column cap B yields B^m, not m! B^m. -/
theorem sum_perm_prod_le_cap (b : J → J → ℝ) (B : ℝ)
    (hb : ∀ i j, 0 ≤ b i j) (hcap : ∀ j, ∑ i, b i j ≤ B) :
    (∑ p : Equiv.Perm J, ∏ j, b (p j) j) ≤ B ^ Fintype.card J := by
  refine (sum_perm_prod_le_prod_sum b hb).trans ?_
  rw [← Finset.card_univ]
  calc
    _ ≤ ∏ _ : J, B := Finset.prod_le_prod₀
      (fun j _ => Finset.sum_nonneg fun i _ => hb i j) (fun j _ => hcap j)
    _ = _ := Finset.prod_const _

#print axioms Vienna35.sum_perm_prod_le_cap
end Vienna35
