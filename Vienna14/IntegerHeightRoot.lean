module
public import Vienna14.SamplingHeight
public import Vienna14.RoundingPolynomial
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
@[expose] public section
namespace Vienna14
open Polynomial
noncomputable section

/-- The manuscript's particular height margin, with any initial power of z
removed without enlarging the coefficient norm of the integer polynomial. -/
theorem integer_height_root_bound (p : ℤ[X]) (hp : p ≠ 0) (t : ℝ)
    (ht : 0 < t) (hz : (p.map (Int.castRingHom ℝ)).eval t = 0) :
    (1 + polynomialL1 (p.map (Int.castRingHom ℝ)))⁻¹ ≤ t := by
  let r := p.natTrailingDegree
  have hdvd : X^r ∣ p :=
    X_pow_dvd_iff.mpr fun d hd => coeff_eq_zero_of_lt_natTrailingDegree hd
  obtain ⟨q,hq⟩ := hdvd
  have hq0 : q ≠ 0 := by rintro rfl; simp_all
  have hcoef (j : ℕ) : p.coeff (j+r) = q.coeff j := by
    rw [hq, coeff_X_pow_mul']
    simp
  have hconstant : q.coeff 0 ≠ 0 := by
    rw [← hcoef, zero_add]
    exact coeff_natTrailingDegree_ne_zero.mpr hp
  let f := Int.castRingHom ℝ
  have hqr : (q.map f).eval t = 0 := by
    change (p.map f).eval t = 0 at hz
    rw [hq, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X] at hz
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ ht.ne')
  have hqdeg : (q.map f).natDegree = q.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective q
  have hpdeg : (p.map f).natDegree = p.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective p
  have hroot : (∑ i ∈ Finset.range (q.natDegree+1), (q.coeff i : ℝ) * t^i) = 0 := by
    rw [Polynomial.eval_eq_sum_range, hqdeg] at hqr
    simpa [Polynomial.coeff_map, f] using hqr
  have h := positive_integer_polynomial_root_lower_bound q.natDegree q.coeff hconstant t ht hroot
  have hdeg : p.natDegree = q.natDegree+r := by
    rw [hq, Polynomial.natDegree_mul (pow_ne_zero _ X_ne_zero) hq0, Polynomial.natDegree_X_pow]
    omega
  have he : polynomialL1 (p.map f) =
      ∑ j ∈ Finset.range (q.natDegree+1), |(q.coeff j : ℝ)| := by
    unfold polynomialL1
    rw [hpdeg,hdeg,show q.natDegree + r + 1 = r + (q.natDegree + 1) by omega,
      Finset.sum_range_add]
    have hzero : (∑ j ∈ Finset.range r, |(p.map f).coeff j|) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [Polynomial.coeff_map, coeff_eq_zero_of_lt_natTrailingDegree (Finset.mem_range.mp hj),
        map_zero, abs_zero]
    rw [hzero,zero_add]
    apply Finset.sum_congr rfl
    intro j _
    rw [Polynomial.coeff_map, Nat.add_comm r j, hcoef]
    rfl
  change (1+polynomialL1 (p.map f))⁻¹ ≤ t
  rwa [he]

#print axioms integer_height_root_bound
end
end Vienna14
