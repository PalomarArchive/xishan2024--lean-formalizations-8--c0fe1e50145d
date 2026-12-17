module
public import Vienna14.ObjectiveQuadratic
public import Vienna14.DescentProjection

@[expose] public section
namespace Vienna14
open Matrix Filter Asymptotics
open scoped Matrix Topology BigOperators InnerProductSpace

/-- The $(n-k)$-column isometry spanning the orthogonal complement of X. -/
theorem exists_isometry_complement {n k : ℕ} (X : Frame n k) (hX : Isometry X) :
    ∃ U : Frame n (n-k), Isometry U ∧ Uᴴ * X = 0 := by
  let A := Matrix.toEuclideanLin X
  let V := A.rangeᗮ
  have hId : Matrix.toEuclideanLin Xᴴ ∘ₗ A = .id := by
    rw [← euclidean_matrix_mul]
    exact (hX : Xᴴ * X = 1) ▸ Matrix.toLpLin_one 2
  have hi : Function.Injective A := by
    intro x y h
    have ex := congrArg (fun M => (M : EuclideanSpace ℂ (Fin k) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin k)) x) hId
    have ey := congrArg (fun M => (M : EuclideanSpace ℂ (Fin k) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin k)) y) hId
    change Matrix.toEuclideanLin Xᴴ (A x) = x at ex
    change Matrix.toEuclideanLin Xᴴ (A y) = y at ey
    rw [h] at ex
    exact ex.symm.trans ey
  have hrange : Module.finrank ℂ A.range = k := by
    rw [← (LinearEquiv.ofInjective A hi).finrank_eq, finrank_euclideanSpace_fin]
  have hdim := Submodule.finrank_add_eq_of_isCompl A.range.isCompl_orthogonal
  rw [hrange, finrank_euclideanSpace_fin] at hdim
  have hd : Module.finrank ℂ V = n-k := by
    change k + Module.finrank ℂ V = n at hdim
    omega
  have he : ∃ U : Frame n (n-k), Isometry U ∧ (Matrix.toEuclideanLin U).range = V := by
    rw [← hd]
    exact exists_isometry_of_submodule V
  obtain ⟨U,hU,hRange⟩ := he
  refine ⟨U,hU, ?_⟩
  apply Matrix.toEuclideanLin.injective
  rw [euclidean_matrix_mul, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, map_zero]
  apply LinearMap.ext
  intro x
  change (LinearMap.adjoint (Matrix.toEuclideanLin U)) (A x) = 0
  apply LinearMap.mem_ker.mp
  rw [← LinearMap.orthogonal_range, hRange]
  change A x ∈ (A.rangeᗮ)ᗮ
  rw [Submodule.orthogonal_orthogonal]
  exact LinearMap.mem_range_self A x

/-- Exact common rank-k scalar compression at the manuscript's bound.
Using natural subtraction for h folds the h≤0 case into the same formula. -/
theorem common_scalar_compression {n k m : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (H : Fin m → Square n) (hH : ∀ j, (H j)ᴴ = H j)
    (hbound : let h := (m+1)*k-n; let b := min h k; b*(2*h-b) ≤ m) :
    ∃ X : Frame n k, Isometry X ∧ ∀ j, IsScalar (compress X (H j)) := by
  obtain ⟨X,hX,hmin⟩ := exists_compression_minimizer hkn H
  obtain ⟨U,hU,hUX⟩ := exists_isometry_complement X hX
  let R := fun j => offDiagonalCompression (H j) X U
  let T := fun j => tracelessPart (compress X (H j))
  let D := fun j => shiftedComplement (H j) X U
  have hHerm (j : Fin m) : (T j)ᴴ = T j :=
    tracelessPart_hermitian _ (compressed_hermitian X _ (hH j))
  have hTr (j : Fin m) : (T j).trace = 0 := tracelessPart_trace hk _
  have hbd : let h := m*k-(n-k); let b := min h k; b*(2*h-b) ≤ m := by
    have he : (m+1)*k-n = m*k-(n-k) := by rw [Nat.add_mul, one_mul]; omega
    rw [he] at hbound
    exact hbound
  have hpaths (Y : Frame (n-k) k) :
      ∃ f : ℝ → ℝ,
        (∃ δ > 0, ∀ t, |t| < δ → f 0 ≤ f t) ∧
        ∀ e > 0, ∃ δ > 0, ∀ t, |t| < δ →
          |f t - f 0 - compressionLinear R T Y * t -
            compressionQuadratic R T D (∑ j, T j * T j) Y * t^2| ≤ e*t^2 := by
    let f := fun t => compressionObjective H (exponentialNormalPath X U Y t)
    have h0 : f 0 = compressionObjective H X := by simp [f, exponentialNormalPath_zero]
    have h := normalPath_objective_quadratic H X U Y hk hH hX hU hUX
    have hq : HasQuadraticApprox f (f 0) (compressionLinear R T Y)
        (compressionQuadratic R T D (∑ j, T j*T j) Y) := by rw [h0]; exact h
    refine ⟨f, ⟨1, one_pos, fun t _ => ?_⟩, ?_⟩
    · rw [h0]
      exact hmin _ (exponentialNormalPath_isometry X U Y t hX)
    · intro e he
      obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp
        ((show (fun t => f t - quadraticApprox (f 0) (compressionLinear R T Y)
            (compressionQuadratic R T D (∑ j, T j*T j) Y) t) =o[𝓝 0]
              (fun t : ℝ => t^2) from hq).def he)
      refine ⟨δ,hδ, fun t ht => ?_⟩
      have hs := hδ' (by simpa [Real.dist_eq] using ht)
      simp only [quadraticApprox, Real.norm_eq_abs, abs_pow, sq_abs, smul_eq_mul] at hs
      convert hs using 2
      ring
  have hz := compression_residual_zero_of_local_paths R T D hk hHerm hTr hbd hpaths
  refine ⟨X,hX,fun j => ⟨(compress X (H j)).trace / (k : ℂ), ?_⟩⟩
  exact sub_eq_zero.mp (hz j)

end Vienna14
#print axioms Vienna14.exists_isometry_complement
#print axioms Vienna14.common_scalar_compression

