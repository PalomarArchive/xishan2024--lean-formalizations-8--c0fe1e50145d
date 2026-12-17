module
public import Vienna35.DeterminantRowBound
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

@[expose] public section
namespace Vienna35
noncomputable section
open Polynomial
open scoped BigOperators Classical

variable {R : Type*} [CommRing R]

def coeffL1 (ρ : RingSeminorm R) (p : Polynomial R) : ℝ :=
  p.sum fun _ a => ρ a

theorem coeffL1_range (ρ : RingSeminorm R) (p : Polynomial R)
    (k : ℕ) (hk : p.natDegree < k) :
    coeffL1 ρ p = ∑ i ∈ Finset.range k, ρ (p.coeff i) :=
  p.sum_over_range' (fun _ => map_zero ρ) k hk

theorem coeffL1_monomial (ρ : RingSeminorm R) (n : ℕ) (r : R) :
    coeffL1 ρ (monomial n r) = ρ r :=
  sum_monomial_index r _ (map_zero ρ)

theorem coeffL1_add_le (ρ : RingSeminorm R) (p q : Polynomial R) :
    coeffL1 ρ (p + q) ≤ coeffL1 ρ p + coeffL1 ρ q := by
  let k := max p.natDegree q.natDegree + 1
  have hp : p.natDegree < k := (le_max_left _ _).trans_lt (Nat.lt_succ_self _)
  have hq : q.natDegree < k := (le_max_right _ _).trans_lt (Nat.lt_succ_self _)
  have hpq : (p + q).natDegree < k := (natDegree_add_le p q).trans_lt (Nat.lt_succ_self _)
  rw [coeffL1_range ρ _ _ hpq, coeffL1_range ρ _ _ hp, coeffL1_range ρ _ _ hq,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by simpa using ρ.add_le' (p.coeff i) (q.coeff i)

theorem coeffL1_sum_le {B : Type*} (ρ : RingSeminorm R) (s : Finset B)
    (p : B → Polynomial R) : coeffL1 ρ (∑ i ∈ s, p i) ≤ ∑ i ∈ s, coeffL1 ρ (p i) := by
  induction s using Finset.induction with
  | empty => simp [coeffL1]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (coeffL1_add_le ρ _ _).trans (add_le_add_right ih _)

theorem coeffL1_mul_le (ρ : RingSeminorm R) (p q : Polynomial R) :
    coeffL1 ρ (p * q) ≤ coeffL1 ρ p * coeffL1 ρ q := by
  rw [mul_eq_sum_sum]
  refine (coeffL1_sum_le ρ _ _).trans ?_
  change (∑ i ∈ p.support, coeffL1 ρ
      (∑ j ∈ q.support, monomial (i+j) (p.coeff i * q.coeff j))) ≤ _
  unfold coeffL1
  change _ ≤ (∑ i ∈ p.support, ρ (p.coeff i)) * ∑ j ∈ q.support, ρ (q.coeff j)
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply (coeffL1_sum_le ρ _ _).trans
  apply Finset.sum_le_sum
  intro j _
  simpa only [coeffL1_monomial] using map_mul_le_mul ρ (p.coeff i) (q.coeff j)

def polynomialCoeffSeminorm (ρ : RingSeminorm R) : RingSeminorm (Polynomial R) where
  toFun := coeffL1 ρ
  map_zero' := by simp [coeffL1]
  add_le' := coeffL1_add_le ρ
  neg' p := by
    rw [coeffL1_range ρ (-p) (p.natDegree+1) (by simp),
      coeffL1_range ρ p (p.natDegree+1) (by omega)]
    simp only [coeff_neg, map_neg_eq_map]
  mul_le' := coeffL1_mul_le ρ

theorem coefficient_seminorm_le {ρ : RingSeminorm R} (p : Polynomial R) (k : ℕ) :
    ρ (p.coeff k) ≤ polynomialCoeffSeminorm ρ p := by
  by_cases hk : k ≤ p.natDegree
  · change ρ (p.coeff k) ≤ coeffL1 ρ p
    rw [coeffL1_range ρ p (p.natDegree+1) (by omega)]
    exact Finset.single_le_sum (fun i _ => apply_nonneg ρ _) (Finset.mem_range.mpr (by omega))
  · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hk), map_zero]
    exact apply_nonneg _ _

def integerAbsSeminorm : RingSeminorm ℤ where
  toFun x := |(x : ℝ)|
  map_zero' := by simp
  add_le' x y := by push_cast; exact abs_add_le _ _
  neg' x := by push_cast; exact abs_neg _
  mul_le' x y := by push_cast; exact (abs_mul _ _).le

theorem integerCoeffSeminorm_eq_mass (P : ℤ[X]) :
    polynomialCoeffSeminorm integerAbsSeminorm P = coefficientMass P :=
  coeffL1_range integerAbsSeminorm _ _ (by omega)

theorem ringSeminorm_sum_le {B : Type*} (ρ : RingSeminorm R) (s : Finset B) (f : B → R) :
    ρ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ρ (f i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add ρ _ _).trans (add_le_add_right ih _)

theorem ringSeminorm_prod_le {B : Type*} (ρ : RingSeminorm R) (h1 : ρ 1 ≤ 1)
    (s : Finset B) (f : B → R) : ρ (∏ i ∈ s, f i) ≤ ∏ i ∈ s, ρ (f i) := by
  induction s using Finset.induction with
  | empty => simpa using h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (map_mul_le_mul ρ _ _).trans (mul_le_mul_of_nonneg_left ih (apply_nonneg ρ _))

theorem ringSeminorm_det_le_of_column_cap {B : Type*} [Fintype B] [DecidableEq B]
    (ρ : RingSeminorm R) (h1 : ρ 1 ≤ 1) (M : Matrix B B R) (C : ℝ)
    (hM : ∀ j, ∑ i, ρ (M i j) ≤ C) : ρ M.det ≤ C ^ Fintype.card B := by
  rw [Matrix.det_apply]
  have hsign (σ : Equiv.Perm B) :
      ρ (Equiv.Perm.sign σ • ∏ i, M (σ i) i) = ρ (∏ i, M (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h, one_smul]
    · rw [h, Units.neg_smul, one_smul, map_neg_eq_map]
  apply (ringSeminorm_sum_le ρ _ _).trans
  simp only [hsign]
  refine (Finset.sum_le_sum (fun σ _ => ringSeminorm_prod_le ρ h1 _ _)).trans ?_
  exact sum_perm_prod_le_cap (fun i j => ρ (M i j)) C (fun i j => apply_nonneg ρ _) hM

#print axioms Vienna35.ringSeminorm_det_le_of_column_cap
#print axioms Vienna35.coeffL1_mul_le
end
end Vienna35
