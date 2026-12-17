module
public import Vienna35.CoefficientSeminorm
public import Vienna35.DeterminantRows

@[expose] public section
namespace Vienna35
noncomputable section
open MvPolynomial
open scoped BigOperators Classical

variable {Y R : Type*} [CommRing R]

def mvL1 (ρ : RingSeminorm R) (p : MvPolynomial Y R) : ℝ :=
  ∑ a ∈ p.support, ρ (p.coeff a)

theorem mvL1_eq_sum_of_subset (ρ : RingSeminorm R) (p : MvPolynomial Y R)
    (s : Finset (Y →₀ ℕ)) (hs : p.support ⊆ s) :
    mvL1 ρ p = ∑ a ∈ s, ρ (p.coeff a) := by
  unfold mvL1
  exact Finset.sum_subset hs (fun a _ ha => by simp [notMem_support_iff.mp ha])

theorem mvL1_monomial (ρ : RingSeminorm R) (a : Y →₀ ℕ) (r : R) :
    mvL1 ρ (monomial a r) = ρ r := by
  change (monomial a r : MvPolynomial Y R).coeff.sum (fun _ b => ρ b) = _
  exact sum_monomial_eq (map_zero ρ)

theorem mvL1_add_le (ρ : RingSeminorm R) (p q : MvPolynomial Y R) :
    mvL1 ρ (p+q) ≤ mvL1 ρ p + mvL1 ρ q := by
  let s := p.support ∪ q.support
  rw [mvL1_eq_sum_of_subset ρ _ s support_add,
    mvL1_eq_sum_of_subset ρ p s Finset.subset_union_left,
    mvL1_eq_sum_of_subset ρ q s Finset.subset_union_right, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  rw [AddMonoidAlgebra.coeff_add]
  exact map_add_le_add ρ _ _

theorem mvL1_neg (ρ : RingSeminorm R) (p : MvPolynomial Y R) :
    mvL1 ρ (-p) = mvL1 ρ p := by
  simp [mvL1, support_neg, map_neg_eq_map]

theorem mvL1_sum_le {B : Type*} (ρ : RingSeminorm R) (s : Finset B)
    (f : B → MvPolynomial Y R) : mvL1 ρ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvL1 ρ (f i) := by
  induction s using Finset.induction with
  | empty => simp [mvL1]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (mvL1_add_le ρ _ _).trans (add_le_add_right ih _)

theorem mvL1_mul_le (ρ : RingSeminorm R) (p q : MvPolynomial Y R) :
    mvL1 ρ (p*q) ≤ mvL1 ρ p * mvL1 ρ q := by
  have he : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support,
      monomial (a+b) (p.coeff a * q.coeff b) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    simp only [Finset.sum_mul, Finset.mul_sum, monomial_mul_monomial]
    rw [Finset.sum_comm]
  rw [he]
  refine (mvL1_sum_le ρ _ _).trans ?_
  unfold mvL1
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply (mvL1_sum_le ρ _ _).trans
  apply Finset.sum_le_sum
  intro j _
  simpa only [mvL1_monomial] using map_mul_le_mul ρ (p.coeff i) (q.coeff j)

theorem mvL1_monomial_shift (ρ : RingSeminorm R) (a : Y →₀ ℕ)
    (p : MvPolynomial Y R) (h1 : ρ 1 ≤ 1) :
    mvL1 ρ (monomial a 1 * p) ≤ mvL1 ρ p :=
  (mvL1_mul_le ρ _ _).trans (by
    rw [mvL1_monomial]
    exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => apply_nonneg ρ _) h1)

theorem mvL1_pderiv_le (ρ : RingSeminorm R)
    (hNat : ∀ n : ℕ, ρ (n : R) ≤ n)
    (p : MvPolynomial Y R) (d : ℕ) (hp : p.IsHomogeneous d) (i : Y) :
    mvL1 ρ (pderiv i p) ≤ (d : ℝ) * mvL1 ρ p := by
  have he : pderiv i p = ∑ a ∈ p.support, monomial (a - Finsupp.single i 1)
      (p.coeff a * a i) := by
    calc
      _ = pderiv i (∑ a ∈ p.support, monomial a (p.coeff a)) :=
        congrArg (fun q => pderiv i q) p.as_sum
      _ = _ := by simp only [map_sum, pderiv_monomial]
  rw [he]
  change _ ≤ (d : ℝ) * ∑ a ∈ p.support, ρ (p.coeff a)
  rw [Finset.mul_sum]
  refine (mvL1_sum_le ρ _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  rw [mvL1_monomial]
  have hd : (a i : ℝ) ≤ d := by
    have h : a.degree = d := by
      rw [Finsupp.degree_apply, ← hp.degree_eq_sum_deg_support ha]
    exact_mod_cast ((Finsupp.le_degree i a).trans_eq h)
  calc
    _ ≤ ρ (p.coeff a) * ρ ((a i : ℕ) : R) := map_mul_le_mul ρ _ _
    _ ≤ ρ (p.coeff a) * (d : ℝ) :=
      mul_le_mul_of_nonneg_left ((hNat _).trans hd) (apply_nonneg ρ _)
    _ = _ := mul_comm _ _

#print axioms Vienna35.mvL1_pderiv_le
end
end Vienna35
