module
public import Vienna35.PolynomialGradient

@[expose] public section
namespace Vienna35
noncomputable section
open MvPolynomial
open scoped BigOperators

theorem gradient_self {N d : ℕ} (P : MvPolynomial (Fin N) ℝ) (hP : P.IsHomogeneous d)
    (x : Fin N → ℝ) : polynomialGradient P x x = (d : ℝ) * eval x P := by
  have h := congrArg (eval x) hP.sum_X_mul_pderiv
  simpa [polynomialGradient, ContinuousLinearMap.sum_apply, nsmul_eq_mul, mul_comm]
    using h

def realRadius (N : ℕ) : MvPolynomial (Fin N) ℝ := ∑ i, X i ^ 2

theorem realRadius_homogeneous (N : ℕ) : (realRadius N).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_X_pow i 2)

theorem radiusGradient_basis {N : ℕ} (x : Fin N → ℝ) (j : Fin N) :
    polynomialGradient (realRadius N) x (Pi.single j 1) = 2*x j := by
  rw [polynomialGradient_basis]
  simp [realRadius, map_sum, pderiv_X, Derivation.leibniz_pow, Pi.single_apply, apply_ite, mul_ite, eq_comm, mul_comm]

/-- The radial multiplier at a constrained extremum is fixed by homogeneity. -/
theorem homogeneousQuartic_stationary {N : ℕ} (P : MvPolynomial (Fin N) ℝ)
    (hP : P.IsHomogeneous 4) (x : Fin N → ℝ) (hx : eval x (realRadius N) = 1)
    (he : IsLocalExtrOn (fun y => eval y P)
      {y | eval y (realRadius N) = eval x (realRadius N)} x) (i : Fin N) :
    eval x (pderiv i P) = 4 * eval x P * x i := by
  obtain ⟨a,b,hn,h⟩ := he.exists_multipliers_of_hasStrictFDerivAt_1d
    (strictFDerivAt_polynomial (realRadius N) x) (strictFDerivAt_polynomial P x)
  have hs := DFunLike.congr_fun h x
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.zero_apply, gradient_self _ (realRadius_homogeneous N), gradient_self _ hP,
    hx, mul_one, Nat.cast_ofNat] at hs
  have hb : b ≠ 0 := by
    intro hb
    have ha : a = 0 := by rw [hb, zero_mul, add_zero] at hs; linarith
    exact hn (by simp [ha,hb])
  have hi := DFunLike.congr_fun h (Pi.single i 1)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.zero_apply] at hi
  rw [radiusGradient_basis, polynomialGradient_basis] at hi
  apply mul_left_cancel₀ hb
  linear_combination hi - x i * hs

#print axioms Vienna35.homogeneousQuartic_stationary
end
end Vienna35
