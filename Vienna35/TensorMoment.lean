module
public import Vienna35.MomentCriterion
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace Vienna35
open scoped BigOperators Classical

variable {X I : Type*} [Fintype X] [Fintype I] [DecidableEq I]

/-- Matrix of a tensor product in the product basis. -/
noncomputable def tensorMatrix (M : I → Matrix X X ℂ) :
    Matrix (I → X) (I → X) ℂ :=
  fun x y => ∏ i, M i (x i) (y i)

noncomputable def tensorVector (v : I → X → ℂ) : (I → X) → ℂ :=
  fun x => ∏ i, v i (x i)

noncomputable def matrixExpectation {Y : Type*} [Fintype Y]
    (H : Matrix Y Y ℂ) (v : Y → ℂ) : ℂ :=
  ∑ x, star (v x) * H.mulVec v x

/-- Applying a tensor-product matrix to a pure product factors per copy. -/
theorem tensorMatrix_mulVec (M : I → Matrix X X ℂ) (v : I → X → ℂ) (x : I → X) :
    (tensorMatrix M).mulVec (tensorVector v) x = ∏ i, (M i).mulVec (v i) (x i) := by
  simp only [Matrix.mulVec, dotProduct, tensorMatrix, tensorVector, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : I) (j : X) => M i (x i) j * v i j)).symm

/-- Tensoring an observable and vector raises its expectation to the tensor order. -/
theorem tensorMatrix_expectation (M : I → Matrix X X ℂ) (v : I → X → ℂ) :
    matrixExpectation (tensorMatrix M) (tensorVector v) =
      ∏ i, matrixExpectation (M i) (v i) := by
  simp only [matrixExpectation, tensorMatrix_mulVec, tensorVector, star_prod,
    ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : I) (j : X) => star (v i j) * (M i).mulVec (v i) j)).symm

theorem tensorMatrix_expectation_pow (n : ℕ) (M : Matrix X X ℂ) (v : X → ℂ) :
    matrixExpectation (tensorMatrix (fun _ : Fin n => M)) (tensorVector (fun _ : Fin n => v)) =
      matrixExpectation M v ^ n := by
  calc
    _ = ∏ _ : Fin n, matrixExpectation M v :=
      tensorMatrix_expectation (I := Fin n) (fun _ => M) (fun _ => v)
    _ = _ := by simp

#print axioms Vienna35.tensorMatrix_expectation_pow
end Vienna35
