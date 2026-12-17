module
public import Vienna35.PairReindex
@[expose] public section
namespace Vienna35
open scoped BigOperators Classical

theorem trace_reindexed_mul {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (M N : Matrix Y Y ℂ) :
    (M.submatrix e e * N.submatrix e e).trace = (M * N).trace := by
  rw [Matrix.submatrix_mul_equiv M N e e e]
  exact Equiv.sum_comp e (fun x => (M * N) x x)

#print axioms Vienna35.trace_reindexed_mul
end Vienna35
