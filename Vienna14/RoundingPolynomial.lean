module
public import Vienna14.PenaltyDetPolynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.MeanValue
@[expose] public section
noncomputable section
namespace Vienna14
open scoped BigOperators

def polynomialL1 (p : Polynomial ℝ) : ℝ :=
  ∑ j ∈ Finset.range (p.natDegree+1), |p.coeff j|

def polynomialValueBound (p : Polynomial ℝ) (A : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (p.natDegree+1), |p.coeff j| * A^j

theorem polynomial_eval_abs_le_bound (p : Polynomial ℝ) (A t : ℝ) (ht : |t| ≤ A) :
    |p.eval t| ≤ polynomialValueBound p A := by
  rw [show p.eval t = ∑ j ∈ Finset.range (p.natDegree+1), p.coeff j * t^j by
    simpa only [Polynomial.eval₂_id, RingHom.id_apply] using polynomial_eval₂_coefficients p (RingHom.id ℝ) t]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht _) (abs_nonneg _)

theorem monic_root_abs_le (p : Polynomial ℝ) (hp : p.Monic) (t : ℝ) (ht : p.eval t = 0) :
    |t| ≤ 1 + polynomialL1 p := by
  have hpL : 0 ≤ polynomialL1 p := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  by_cases h : |t| ≤ 1
  · linarith
  have ht1 : 1 ≤ |t| := le_of_lt (lt_of_not_ge h)
  have htp : 0 < |t| := zero_lt_one.trans_le ht1
  let n := p.natDegree
  have he : (∑ j ∈ Finset.range n, p.coeff j * t^j) + t^n = 0 := by
    have H := polynomial_eval₂_coefficients p (RingHom.id ℝ) t
    rw [Polynomial.eval₂_id,ht,Finset.sum_range_succ,Polynomial.coeff_natDegree,hp] at H
    simpa only [RingHom.id_apply,one_mul] using H.symm
  have hab : |t|^n ≤ ∑ j ∈ Finset.range n, |p.coeff j * t^j| := by
    have hs : t^n = -(∑ j ∈ Finset.range n, p.coeff j * t^j) := by linarith
    rw [← abs_pow,hs,abs_neg]
    exact Finset.abs_sum_le_sum_abs _ _
  by_cases hn0 : n = 0
  · simp [hn0] at he
  · obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    rw [hm] at hab
    change p.natDegree = m+1 at hm
    have hb : (∑ j ∈ Finset.range (m+1), |p.coeff j * t^j|) ≤ polynomialL1 p * |t|^m := by
      rw [polynomialL1,hm,Finset.sum_mul]
      apply (Finset.sum_le_sum (g := fun j => |p.coeff j| * |t|^m) ?_).trans
      · apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.range_mono (by omega)
        · intro i hi hni
          positivity
      · intro i hi
        rw [abs_mul,abs_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ ht1 (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (abs_nonneg _)
    have H := hab.trans hb
    rw [pow_succ,mul_comm (polynomialL1 p)] at H
    have H' := le_of_mul_le_mul_left H (pow_pos htp m)
    linarith

theorem polynomial_eval_lipschitz_bound (p : Polynomial ℝ) (A x y : ℝ)
    (hx : |x| ≤ A) (hy : |y| ≤ A) :
    |p.eval y-p.eval x| ≤ polynomialValueBound p.derivative A * |y-x| := by
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  have he := (convex_Icc (-A) A).norm_image_sub_le_of_norm_deriv_le
    (f := fun t : ℝ => p.eval t)
    (fun t _ => (p.hasDerivAt t).differentiableAt)
    (fun t ht => by rw [(p.hasDerivAt t).deriv,Real.norm_eq_abs]
                    exact polynomial_eval_abs_le_bound _ _ _ (abs_le.mpr ht)) hx' hy'
  simpa only [Real.norm_eq_abs] using he

/-- Integer nearest to z, with ties sent to the smaller integer. -/
def nearestIntegerLowerTie (z : ℝ) : ℤ := ⌈z-(1/2:ℝ)⌉

theorem nearestIntegerLowerTie_error (z : ℝ) :
    |(nearestIntegerLowerTie z : ℝ)-z| ≤ (1/2:ℝ) := by
  have h₁ := Int.le_ceil (z-(1/2:ℝ))
  have h₂ := Int.ceil_lt_add_one (z-(1/2:ℝ))
  rw [abs_le]
  unfold nearestIntegerLowerTie
  constructor <;> linarith

theorem round_polynomial_evaluation_bound (p : Polynomial ℝ) (A ℓ J α a : ℝ)
    (hℓ : 0 < ℓ) (hJ : 0 < J) (hpJ : polynomialValueBound p.derivative A ≤ J)
    (hα : |α| ≤ A) (ha : |a| ≤ A) (hclose : |a-α| ≤ (4*ℓ*J)⁻¹) :
    |(nearestIntegerLowerTie (ℓ*p.eval a) : ℝ)/ℓ - p.eval α| < 1/ℓ := by
  have hdiff := polynomial_eval_lipschitz_bound p A α a hα ha
  have hh : |p.eval a-p.eval α| ≤ (1/4:ℝ)/ℓ := by
    refine hdiff.trans ((mul_le_mul_of_nonneg_right hpJ (abs_nonneg _)).trans ?_)
    apply (mul_le_mul_of_nonneg_left hclose hJ.le).trans
    have he : J * (4*ℓ*J)⁻¹ = (1/4:ℝ)/ℓ := by field_simp
    exact he.le
  have hr : |(nearestIntegerLowerTie (ℓ*p.eval a) : ℝ)/ℓ-p.eval a| ≤ (1/2:ℝ)/ℓ := by
    rw [show (nearestIntegerLowerTie (ℓ*p.eval a) : ℝ)/ℓ-p.eval a =
        ((nearestIntegerLowerTie (ℓ*p.eval a) : ℝ)-ℓ*p.eval a)/ℓ by field_simp,
      abs_div,abs_of_pos hℓ]
    exact (div_le_div_iff_of_pos_right hℓ).mpr (nearestIntegerLowerTie_error _)
  have H := abs_sub_le ((nearestIntegerLowerTie (ℓ*p.eval a) : ℝ)/ℓ) (p.eval a) (p.eval α)
  have HL := add_le_add hr hh
  have Hp : 0 < (1:ℝ)/ℓ := one_div_pos.mpr hℓ
  apply (H.trans HL).trans_lt
  rw [← add_div]
  exact (div_lt_div_iff_of_pos_right hℓ).mpr (by norm_num)
end Vienna14
#print axioms Vienna14.round_polynomial_evaluation_bound

