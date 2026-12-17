module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Vienna35
open scoped BigOperators Matrix
open Matrix

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Reduced density matrix, using a computational basis for each side of a cut. -/
noncomputable def reduction (v : A × B → ℂ) : Matrix A A ℂ :=
  fun a x => ∑ b, v (a,b) * star (v (x,b))

/-- Two-copy expectation of the swap on side A. -/
noncomputable def swapExpectation (v : A × B → ℂ) : ℂ :=
  ∑ a : A, ∑ x : A, ∑ b : B, ∑ y : B,
    star (v (a,b)) * star (v (x,y)) * v (x,b) * v (a,y)

/-- The swap trick for the squared purity across any fixed cut. -/
theorem swapExpectation_eq_trace_sq (v : A × B → ℂ) :
    swapExpectation v = Matrix.trace (reduction v * reduction v) := by
  simp only [swapExpectation, Matrix.trace, Matrix.diag, Matrix.mul_apply, reduction,
    Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro y _
  ring

omit [Fintype A] in
theorem reduction_conjTranspose (v : A × B → ℂ) :
    (reduction v)ᴴ = reduction v := by
  ext a x
  simp only [Matrix.conjTranspose_apply, reduction]
  change (starRingEnd ℂ) (∑ b, v (x,b) * (starRingEnd ℂ) (v (a,b))) =
    ∑ b, v (a,b) * (starRingEnd ℂ) (v (x,b))
  simp only [map_sum, map_mul, Complex.conj_conj]
  apply Finset.sum_congr rfl
  intro b _
  exact mul_comm _ _

/-- A normalized bipartite vector gives a unit trace reduced matrix. -/
theorem trace_reduction (v : A × B → ℂ) :
    Matrix.trace (reduction v) = (∑ b : A × B, (Complex.normSq (v b) : ℂ)) := by
  rw [Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag, reduction]
  change (∑ i : A, ∑ b : B, v (i,b) * (starRingEnd ℂ) (v (i,b))) = _
  simp only [Complex.mul_conj]

end Vienna35

#print axioms Vienna35.swapExpectation_eq_trace_sq
#print axioms Vienna35.reduction_conjTranspose
#print axioms Vienna35.trace_reduction
