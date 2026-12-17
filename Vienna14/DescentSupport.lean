module
public import Vienna14.DescentRank
public import Vienna14.KernelComplete

@[expose] public section
namespace Vienna14
open Matrix
open scoped BigOperators Matrix InnerProductSpace

theorem euclidean_matrix_mul {ι κ η : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype η] [DecidableEq η] (A : Matrix ι κ ℂ) (B : Matrix κ η ℂ) :
    Matrix.toEuclideanLin (A * B) =
      Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin B :=
  Matrix.toLpLin_mul_same 2 A B

theorem euclidean_column_eq_basis {ι σ : Type*} [Fintype σ] [DecidableEq σ]
    (A : Matrix ι σ ℂ) (i : σ) :
    euclideanColumn A i = Matrix.toEuclideanLin A (EuclideanSpace.basisFun σ ℂ i) := by
  rw [EuclideanSpace.basisFun_apply, Matrix.toLpLin_apply]
  change WithLp.toLp 2 (fun j => A j i) = WithLp.toLp 2 (A *ᵥ Pi.single i 1)
  rw [Matrix.mulVec_single_one]
  rfl

theorem stackR_rowStack {p m k r : ℕ}
    (R : Fin m → Frame p k) (B : Fin m → Frame k r) :
    stackR R * rowStack B = ∑ j, R j * B j := by
  ext i l
  simp only [Matrix.mul_apply, stackR, rowStack, Matrix.sum_apply, Fintype.sum_prod_type]

theorem rowStack_right_mul {m k r s : ℕ} (T : Fin m → Frame k r) (J : Frame r s) :
    rowStack (fun j => T j * J) = rowStack T * J := by
  rfl

/-- The range of J is the support of S. There are no null vectors of the
T stack in that range, since S is its Gram matrix. -/
theorem tStack_support_columns_independent {m k r : ℕ}
    (T : Fin m → Square k) (J : Frame k r)
    (hJ : Isometry J)
    (hrange : (Matrix.toEuclideanLin J).range ≤
      (Matrix.toEuclideanLin ((rowStack T)ᴴ * rowStack T)).range) :
    LinearIndependent ℂ (euclideanColumn (rowStack (fun j => T j * J))) := by
  let A := Matrix.toEuclideanLin (rowStack T)
  let B := Matrix.toEuclideanLin J
  have hId : Matrix.toEuclideanLin Jᴴ ∘ₗ B = .id := by
    rw [← euclidean_matrix_mul]
    exact (hJ : Jᴴ * J = 1) ▸ Matrix.toLpLin_one 2
  have hker : (A ∘ₗ B).ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx1 : B x ∈ A.ker := LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hx)
    have hx2 : B x ∈ A.kerᗮ := by
      rw [LinearMap.orthogonal_ker, ← A.range_adjoint_comp_self]
      rw [euclidean_matrix_mul, Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at hrange
      exact hrange (LinearMap.mem_range_self B x)
    have hz := inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hx2 _ hx1)
    have ht := congrArg (fun G => (G : EuclideanSpace ℂ (Fin r) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin r)) x) hId
    change Matrix.toEuclideanLin Jᴴ (B x) = x at ht
    simpa [hz] using ht.symm
  have he : euclideanColumn (rowStack (fun j => T j * J)) =
      (A ∘ₗ B) ∘ (EuclideanSpace.basisFun (Fin r) ℂ) := by
    funext i
    rw [euclidean_column_eq_basis, rowStack_right_mul, euclidean_matrix_mul]
    rfl
  rw [he]
  exact ((EuclideanSpace.basisFun (Fin r) ℂ).toBasis.linearIndependent.map' (A ∘ₗ B) hker)

theorem tStack_support_columns_in_ker {p m k r : ℕ}
    (R : Fin m → Frame p k) (T : Fin m → Square k) (J : Frame k r)
    (hstationary : ∑ j, R j * T j = 0) :
    ∀ i, euclideanColumn (rowStack (fun j => T j * J)) i ∈
      (Matrix.toEuclideanLin (stackR R)).ker := by
  intro i
  have hs : stackR R * rowStack T = 0 := (stackR_rowStack _ _).trans hstationary
  rw [LinearMap.mem_ker, euclidean_column_eq_basis, rowStack_right_mul,
    euclidean_matrix_mul]
  have hzero := congrArg (fun M : Matrix (Fin p) (Fin k) ℂ => Matrix.toEuclideanLin M) hs
  rw [euclidean_matrix_mul, map_zero] at hzero
  change (Matrix.toEuclideanLin (stackR R) ∘ₗ Matrix.toEuclideanLin (rowStack T))
      (Matrix.toEuclideanLin J (EuclideanSpace.basisFun (Fin r) ℂ i)) = 0
  rw [hzero, LinearMap.zero_apply]

/-- Build the actual complementary block from the matrix stationary equation,
full rank, and the isometry on the Gram support. -/
theorem exists_completed_kernel_from_stationarity {p m k r h : ℕ}
    (R : Fin m → Frame p k) (T : Fin m → Square k) (J : Frame k r)
    (hJ : Isometry J)
    (hrange : (Matrix.toEuclideanLin J).range ≤
      (Matrix.toEuclideanLin ((rowStack T)ᴴ * rowStack T)).range)
    (hstationary : ∑ j, R j * T j = 0)
    (hd : Module.finrank ℂ (Matrix.toEuclideanLin (stackR R)).ker = h) :
    ∃ C : Fin m → Frame k (h-r),
      (Matrix.toEuclideanLin (stackR R)).ker = Submodule.span ℂ
        (Set.range (euclideanColumn (rowStack (fun j => T j * J))) ∪
          Set.range (euclideanColumn (rowStack C))) :=
  exists_descent_C R _ hd (tStack_support_columns_in_ker R T J hstationary)
    (tStack_support_columns_independent T J hJ hrange)

end Vienna14
#print axioms Vienna14.tStack_support_columns_independent
#print axioms Vienna14.tStack_support_columns_in_ker
#print axioms Vienna14.exists_completed_kernel_from_stationarity

