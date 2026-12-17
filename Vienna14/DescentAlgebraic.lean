module
public import Vienna14.DescentProjection

@[expose] public section
namespace Vienna14
open Matrix
open scoped BigOperators Matrix InnerProductSpace

/-- The rank of the Gram support cannot exceed the kernel dimension
when the actual first-variation balance holds. -/
theorem gram_support_rank_le_kernel {p m k r : ℕ}
    (R : Fin m → Frame p k) (T : Fin m → Square k) (J : Frame k r)
    (hJ : Isometry J)
    (hrange : (Matrix.toEuclideanLin J).range ≤
      (Matrix.toEuclideanLin ((rowStack T)ᴴ * rowStack T)).range)
    (hstationary : ∑ j, R j * T j = 0) :
    r ≤ Module.finrank ℂ (Matrix.toEuclideanLin (stackR R)).ker := by
  let K := (Matrix.toEuclideanLin (stackR R)).ker
  let a (i : Fin r) : K := ⟨euclideanColumn (rowStack (fun j => T j * J)) i,
    tStack_support_columns_in_ker R T J hstationary i⟩
  have hi := tStack_support_columns_independent T J hJ hrange
  have ha : LinearIndependent ℂ a := by
    rw [Fintype.linearIndependent_iff] at hi ⊢
    intro z e i
    apply hi z _ i
    have he := congrArg K.subtype e
    rw [map_sum, map_zero] at he
    simp_rw [map_smul] at he
    exact he
  simpa only [Fintype.card_fin] using ha.fintype_card_le_finrank

/-- Under the manuscript's dimension bound, the two variation conditions
force the compression residuals to vanish. This is the algebraic endpoint;
the first and second variations at a genuine minimizer are separate. -/
theorem compression_residual_zero_of_variation {p m k : ℕ}
    (R : Fin m → Frame p k) (T : Fin m → Square k) (D : Fin m → Square p)
    (hk : 0 < k)
    (hT : ∀ j, (T j)ᴴ = T j) (htr : ∀ j, (T j).trace = 0)
    (hstationary : ∑ j, R j * T j = 0)
    (hquad : ∀ Y, 0 ≤ compressionQuadratic R T D (∑ j, T j * T j) Y)
    (hbound : let h := m*k-p; let b := min h k; b*(2*h-b) ≤ m) :
    ∀ j, T j = 0 := by
  classical
  by_contra! h
  let S := (rowStack T)ᴴ * rowStack T
  have hS : S = ∑ j, T j * T j := by simp only [S, rowStack_gram, hT]
  have hSH : Sᴴ = S := by simp [S]
  have hp : 0 < S.trace.re := by rw [hS]; exact sum_hermitian_sq_trace_pos T hT h
  have hquadS : ∀ Y, 0 ≤ compressionQuadratic R T D S Y := by rwa [hS]
  have hd := (stackR_full_row_rank_of_quadratic_nonneg R T D S htr hp hk hquadS).2
  let V := (Matrix.toEuclideanLin S).range
  have hV : Module.finrank ℂ V ≠ 0 := by
    intro hz
    have he : V = ⊥ := Submodule.finrank_eq_zero.mp hz
    have hs : Matrix.toEuclideanLin S = 0 := LinearMap.range_eq_bot.mp he
    have ht : S = 0 := Matrix.toEuclideanLin.injective (by simpa using hs)
    simp [ht] at hp
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero hV
  have hExists : ∃ J : Frame k (r+1), Isometry J ∧ (Matrix.toEuclideanLin J).range = V := by
    change ∃ J : Frame k r.succ, Isometry J ∧ (Matrix.toEuclideanLin J).range = V
    rw [← hr]
    exact exists_isometry_of_submodule V
  obtain ⟨J,hJ,hJR⟩ := hExists
  have hJR' : (Matrix.toEuclideanLin J).range ≤
      (Matrix.toEuclideanLin ((rowStack T)ᴴ * rowStack T)).range := le_of_eq hJR
  have hrK : r+1 ≤ m*k-p := (gram_support_rank_le_kernel R T J hJ hJR' hstationary).trans_eq hd
  have hrk : r+1 ≤ k := by
    have hh : Module.finrank ℂ V ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin k)) :=
      V.finrank_le
    simpa only [hr, finrank_euclideanSpace_fin] using hh
  have htrace (j : Fin m) : (Jᴴ * T j * J).trace = 0 := by
    have he : (Matrix.toEuclideanLin (T j)).range ≤ (Matrix.toEuclideanLin J).range := by
      rw [hJR]
      exact stack_gram_support T hT j
    rw [trace_projector_compress J (T j) (projector_right_of_range_le J _ hJ (hT j) he), htr j]
  have hSproj : S * (J * Jᴴ) = S :=
    projector_right_of_range_le J S hJ hSH (le_of_eq hJR.symm)
  obtain ⟨C,hC⟩ := exists_completed_kernel_from_stationarity R T J hJ hJR' hstationary hd
  obtain ⟨Y,hY⟩ := high_rank_descent_of_completed_kernel R J T C D S hJ
    (le_of_eq hC) hT htrace hSproj hp (le_min hrK hrk) (min_le_left _ _) hbound
  exact (not_lt_of_ge (hquadS Y)) hY

end Vienna14
#print axioms Vienna14.gram_support_rank_le_kernel
#print axioms Vienna14.compression_residual_zero_of_variation

