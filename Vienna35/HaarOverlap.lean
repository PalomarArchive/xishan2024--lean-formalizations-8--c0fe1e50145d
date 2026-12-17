module
public import Vienna35.HaarTransitivity
public import Vienna35.ReplicaPolynomial

@[expose] public section
namespace Vienna35
noncomputable section
open Set Metric MeasureTheory
open scoped BigOperators Classical InnerProductSpace

variable {X I : Type*} [Fintype X] [Fintype I] [DecidableEq I]

def outerMatrix {Y : Type*} (x : Y → ℂ) : Matrix Y Y ℂ :=
  fun a b => x a * star (x b)

theorem trace_mul_outer {Y : Type*} [Fintype Y] (M : Matrix Y Y ℂ) (x : Y → ℂ) :
    (M * outerMatrix x).trace = matrixExpectation M x := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, outerMatrix, matrixExpectation,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem outer_expectation {Y : Type*} [Fintype Y] (x y : Y → ℂ) :
    matrixExpectation (outerMatrix x) y = (‖∑ j, star (x j) * y j‖ ^ 2 : ℝ) := by
  let b : ℂ := ∑ j, star (x j) * y j
  have hbc : star b = ∑ j, star (y j) * x j := by
    simp [b, star_sum, star_mul', mul_comm]
  have hh (i : Y) : (outerMatrix x).mulVec y i = x i * b := by
    simp only [Matrix.mulVec, dotProduct, outerMatrix, b, Finset.mul_sum, mul_assoc]
  rw [matrixExpectation]
  simp_rw [hh, ← mul_assoc]
  rw [← Finset.sum_mul, ← hbc, mul_comm]
  exact (Complex.mul_conj b).trans (congrArg Complex.ofReal (Complex.sq_norm b).symm)

theorem diagonal_sphereMoment (μ : Measure (UnitVectors X)) [IsFiniteMeasure μ]
    (u : EuclideanSpace ℂ X) :
    matrixExpectation (sphereMoment (I := I) μ) (fun x => ∏ i, u (x i)) =
      ∫ v : UnitVectors X, ((‖⟪u, v.val⟫_ℂ‖ ^ (2 * Fintype.card I) : ℝ) : ℂ) ∂μ := by
  rw [← trace_mul_outer, trace_sphereMoment_mul]
  congr 1
  funext v
  rw [outer_expectation]
  have hprod : (∑ x : I → X, star (∏ i, u (x i)) * ∏ i, v.val (x i)) =
      ⟪u, v.val⟫_ℂ ^ Fintype.card I := by
    simp only [star_prod, ← Finset.prod_mul_distrib,
      ← Fintype.prod_sum (fun (_ : I) (j : X) => star (u j) * v.val j),
      Finset.prod_const, Finset.card_univ]
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  rw [hprod, norm_pow, ← pow_mul, Nat.mul_comm]

#print axioms Vienna35.diagonal_sphereMoment
end
end Vienna35
