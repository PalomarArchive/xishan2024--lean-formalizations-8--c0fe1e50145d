module
public import Vienna35.DeterminantRows
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.LagrangeMultipliers

@[expose] public section
namespace Vienna35
noncomputable section
open MvPolynomial
open scoped BigOperators

def polynomialGradient {N : ℕ} (P : MvPolynomial (Fin N) ℝ) (x : Fin N → ℝ) :
    (Fin N → ℝ) →L[ℝ] ℝ :=
  ∑ i, (eval x (pderiv i P)) • ContinuousLinearMap.proj i

theorem strictFDerivAt_polynomial {N : ℕ} (P : MvPolynomial (Fin N) ℝ) (x : Fin N → ℝ) :
    HasStrictFDerivAt (fun y => eval y P) (polynomialGradient P x) x := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa [polynomialGradient, pderiv_C] using
      (hasStrictFDerivAt_const (c := a) (x := x))
  | add P Q hp hq =>
    convert hp.add hq using 1
    · ext y; simp
    · ext y; simp [polynomialGradient, Finset.sum_add_distrib, add_mul]
  | mul_X P j hp =>
    have h := hp.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) j).hasStrictFDerivAt (x := x)
    convert h using 1
    · ext y; simp
    · ext y
      simp only [polynomialGradient, pderiv_mul, map_add, map_mul, eval_X, pderiv_X,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
      simp [Finset.mul_sum, Finset.sum_mul, Pi.single_apply, apply_ite, mul_ite, ite_mul, mul_assoc, mul_left_comm, mul_comm, eq_comm] <;> ring

theorem polynomialGradient_basis {N : ℕ} (P : MvPolynomial (Fin N) ℝ) (x : Fin N → ℝ) (i : Fin N) :
    polynomialGradient P x (Pi.single i 1) = eval x (pderiv i P) := by
  simp [polynomialGradient, ContinuousLinearMap.sum_apply, Pi.single_apply, apply_ite, mul_ite, eq_comm]

#print axioms Vienna35.strictFDerivAt_polynomial
end
end Vienna35
