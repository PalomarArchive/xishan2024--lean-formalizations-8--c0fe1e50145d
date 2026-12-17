module
public import Vienna14.DescentSupport

@[expose] public section
namespace Vienna14
open Matrix
open scoped BigOperators Matrix InnerProductSpace

/-- An isometry whose columns span a prescribed ambient subspace. -/
theorem exists_isometry_of_submodule {k : ℕ} (V : Submodule ℂ (EuclideanSpace ℂ (Fin k))) :
    ∃ J : Frame k (Module.finrank ℂ V),
      Isometry J ∧ (Matrix.toEuclideanLin J).range = V := by
  let b := stdOrthonormalBasis ℂ V
  let E := b.repr.symm
  let L := V.subtypeₗᵢ.comp E.toLinearIsometry
  let J := Matrix.toEuclideanLin.symm L.toLinearMap
  have hJ : Matrix.toEuclideanLin J = L.toLinearMap := LinearEquiv.apply_symm_apply _ _
  refine ⟨J, ?_, ?_⟩
  · apply Matrix.toEuclideanLin.injective
    rw [euclidean_matrix_mul, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hJ,
      Matrix.toLpLin_one]
    exact L.adjoint_comp_self'
  · rw [hJ]
    change (V.subtype ∘ₗ E.toLinearEquiv.toLinearMap).range = V
    rw [LinearMap.range_comp,
      LinearMap.range_eq_top.mpr E.toLinearEquiv.surjective, Submodule.map_top,
      Submodule.range_subtype]

theorem projector_left_of_range_le {k r : ℕ} (J : Frame k r) (M : Square k)
    (hJ : Isometry J) (hrange : (Matrix.toEuclideanLin M).range ≤
      (Matrix.toEuclideanLin J).range) :
    (J * Jᴴ) * M = M := by
  apply Matrix.toEuclideanLin.injective
  simp only [euclidean_matrix_mul]
  ext x
  simp only [LinearMap.comp_apply]
  obtain ⟨z,hz⟩ := LinearMap.mem_range.mp
    (hrange (LinearMap.mem_range_self (Matrix.toEuclideanLin M) x))
  rw [← hz]
  have h := congrArg (fun A : Square r => (Matrix.toEuclideanLin A) z)
    (hJ : Jᴴ * J = 1)
  simp only [euclidean_matrix_mul, LinearMap.comp_apply, Matrix.toLpLin_one,
    LinearMap.id_apply] at h
  rw [h]

theorem projector_right_of_range_le {k r : ℕ} (J : Frame k r) (M : Square k)
    (hJ : Isometry J) (hM : Mᴴ = M) (hrange : (Matrix.toEuclideanLin M).range ≤
      (Matrix.toEuclideanLin J).range) :
    M * (J * Jᴴ) = M := by
  have he := congrArg (fun X : Square k => Xᴴ) (projector_left_of_range_le J M hJ hrange)
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hM] using he

/-- S and each T_j are supported on the range of the stack Gram matrix. -/
theorem stack_gram_support {m k : ℕ} (T : Fin m → Square k)
    (hT : ∀ j, (T j)ᴴ = T j) :
    ∀ j, (Matrix.toEuclideanLin (T j)).range ≤
      (Matrix.toEuclideanLin ((rowStack T)ᴴ * rowStack T)).range := by
  let A := Matrix.toEuclideanLin (rowStack T)
  have hker (j : Fin m) : A.ker ≤ (Matrix.toEuclideanLin (T j)).ker := by
    intro x hx
    have e := LinearMap.mem_ker.mp hx
    change (Matrix.toEuclideanLin (rowStack T)) x = 0 at e
    rw [Matrix.toLpLin_apply] at e
    rw [LinearMap.mem_ker, Matrix.toLpLin_apply]
    ext i
    exact congrArg (fun v : EuclideanSpace ℂ (Fin m × Fin k) => v (j,i)) e
  intro j
  rw [euclidean_matrix_mul, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  change (Matrix.toEuclideanLin (T j)).range ≤ (A.adjoint ∘ₗ A).range
  rw [A.range_adjoint_comp_self, ← LinearMap.orthogonal_ker,
    show (Matrix.toEuclideanLin (T j)).range =
      (Matrix.toEuclideanLin (T j)).kerᗮ by
        rw [LinearMap.orthogonal_ker, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hT]]
  exact Submodule.orthogonal_le (hker j)

/-- Trace is preserved by compression to the exact support. -/
theorem trace_projector_compress {k r : ℕ} (J : Frame k r) (T : Square k)
    (h : T * (J * Jᴴ) = T) :
    (Jᴴ * T * J).trace = T.trace := by
  rw [Matrix.trace_mul_cycle Jᴴ T J, Matrix.trace_mul_comm (J * Jᴴ) T, h]

end Vienna14
#print axioms Vienna14.exists_isometry_of_submodule
#print axioms Vienna14.stack_gram_support
#print axioms Vienna14.trace_projector_compress

