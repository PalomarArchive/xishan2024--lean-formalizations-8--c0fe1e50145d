module
public import Vienna35.ReplicaTraceDimension
public import Vienna35.PairMoment

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical
local instance (priority := 10000) instLocalReplicaIntegrandReplica {s : ℕ} : DecidableEq (Fin s × Bool) := Classical.decEq _

theorem expectation_reindex {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (M : Matrix Y Y ℂ) (v : Y → ℂ) :
    matrixExpectation (M.submatrix e e) (v ∘ e) = matrixExpectation M v := by
  unfold matrixExpectation
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
  have hi (z : X) : (∑ j : X, M (e z) (e j) * v (e j)) =
      ∑ j : Y, M (e z) j * v j := Equiv.sum_comp e (fun j => M (e z) j * v j)
  simp only [hi]
  exact Equiv.sum_comp e (fun z => star (v z) * ∑ j : Y, M z j * v j)

def twoCopies {S A : Type*} (v : (S → A) → ℂ) (x : S → Bool → A) : ℂ :=
  v (fun i => x i false) * v (fun i => x i true)

theorem fullCopyProduct_pairCoordinates {S A : Type*} (s : ℕ)
    (v : (S → A) → ℂ) (x : Fin s → S → Bool → A) :
    (∏ i : Replica s, v (fun j => (pairCoordinates s).symm x j i)) =
       tensorVector (fun _ : Fin s => twoCopies v) x := by
  rw [Fintype.prod_prod_type]
  simp [pairCoordinates, tensorVector, twoCopies, Fintype.prod_bool, mul_comm]

/-- The ordered replica integrand is precisely an s-th power of the original
two-copy expectation. -/
theorem replica_integrand_eq_pow {S A Cut : Type*} [Fintype S] [Fintype A] [Fintype Cut]
    (s : ℕ) (c C : ℂ) (inCut : Cut → S → Prop) (v : (S → A) → ℂ) :
    matrixExpectation
      (orderedProduct s (fun j : Fin s => c • blockMatrix (A := A) C (j,false) (j,true) inCut))
      (fun w : S → Replica s → A => ∏ i : Replica s, v (fun j => w j i)) =
      (matrixExpectation (c • blockMatrix C false true inCut) (twoCopies v)) ^ s := by
  let e := (pairCoordinates (S := S) (A := A) s).symm
  rw [← expectation_reindex e]
  rw [normalized_disjoint_blocks_eq_tensor_power]
  have he : (fun w : S → Replica s → A => ∏ i : Replica s, v (fun j => w j i)) ∘ e =
      tensorVector (fun _ : Fin s => twoCopies v) := funext (fullCopyProduct_pairCoordinates s v)
  rw [he]
  exact tensorMatrix_expectation_pow s _ _

#print axioms Vienna35.replica_integrand_eq_pow
end
end Vienna35
