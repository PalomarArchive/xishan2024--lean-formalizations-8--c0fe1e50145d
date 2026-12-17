module
public import Mathlib.RingTheory.Trace.Basic
public import Vienna14.ReductionMulMatrix
public section
noncomputable section
namespace Vienna14
open scoped BigOperators
theorem algebra_trace_basis_sum {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R A) (x : A) :
    Algebra.trace R A x = ∑ i, b.repr (x * b i) i := by
  rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace R b, Matrix.trace]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
  rfl
open MvPolynomial

/-- Trace of the reduction matrix is the regular algebra trace; transposition is
immaterial on the diagonal. -/
theorem reductionMatrix_trace_eq_algebra_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ) (g : ι → MvPolynomial ι ℝ) (hg : ∀ i, (g i).totalDegree < q)
    (W : MvPolynomial ι ℝ) :
    Matrix.trace (reductionMatrix q g hg W) =
      Algebra.trace ℝ (PurePowerQuotient q g) (Ideal.Quotient.mk (purePowerIdeal q g) W) := by
  rw [algebra_trace_basis_sum (purePowerBasis q g hg),Matrix.trace]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Matrix.diag_apply,reductionMatrix_eq_mul_repr]

theorem purePower_trace_pairing_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ) (g : ι → MvPolynomial ι ℝ) (hg : ∀ i, (g i).totalDegree < q)
    (W : MvPolynomial ι ℝ) (a b : ι → Fin q) :
    Matrix.trace (reductionMatrix q g hg
      (W * monomial (boundedMonomial q a + boundedMonomial q b) 1)) =
      Algebra.trace ℝ (PurePowerQuotient q g)
        (Ideal.Quotient.mk (purePowerIdeal q g) W *
          purePowerBasis q g hg a * purePowerBasis q g hg b) := by
  rw [reductionMatrix_trace_eq_algebra_trace,purePowerBasis_apply,purePowerBasis_apply]
  have hmon : (monomial (boundedMonomial q a + boundedMonomial q b) 1 : MvPolynomial ι ℝ) =
      monomial (boundedMonomial q a) 1 * monomial (boundedMonomial q b) 1 := by
    rw [monomial_mul_monomial,mul_one]
  apply congrArg (Algebra.trace ℝ (PurePowerQuotient q g))
  simp only [hmon,map_mul,mul_assoc]

end Vienna14

