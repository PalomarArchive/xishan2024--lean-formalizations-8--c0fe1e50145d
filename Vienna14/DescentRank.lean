module
public import Vienna14.DescentStack

@[expose] public section
namespace Vienna14
open Matrix
open scoped BigOperators Matrix

/-- Gram trace of a rectangular complex matrix as the sum of entry norms. -/
theorem trace_conjTranspose_self_eq_normSq {p r : ℕ} (L : Frame p r) :
    (Lᴴ * L).trace = (↑(∑ i : Fin r, ∑ j : Fin p, Complex.normSq (L j i)) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]
  exact Complex.mul_conj (L j i)

theorem trace_conjTranspose_self_nonneg {p r : ℕ} (L : Frame p r) :
    0 ≤ (Lᴴ * L).trace.re := by
  rw [trace_conjTranspose_self_eq_normSq, Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem trace_conjTranspose_self_pos {p r : ℕ} (L : Frame p r) (hL : L ≠ 0) :
    0 < (Lᴴ * L).trace.re := by
  rw [trace_conjTranspose_self_eq_normSq, Complex.ofReal_re]
  have he : ∃ i j, L j i ≠ 0 := by
    by_contra! h
    apply hL
    ext j i
    exact h i j
  obtain ⟨i,j,hij⟩ := he
  exact Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨j,
      Finset.mem_univ _, lt_of_le_of_ne (Complex.normSq_nonneg _) (fun h => hij
        (Complex.normSq_eq_zero.mp h.symm))⟩⟩

theorem sum_hermitian_sq_trace_pos {k m : ℕ} (T : Fin m → Square k)
    (hT : ∀ j, (T j)ᴴ = T j) (ht : ∃ j, T j ≠ 0) :
    0 < (∑ j, T j * T j).trace.re := by
  rw [Matrix.trace_sum]
  change 0 < Complex.reLm (∑ j, (T j * T j).trace)
  rw [map_sum]
  obtain ⟨i,hi⟩ := ht
  exact Finset.sum_pos' (fun j _ => by
    change 0 ≤ (T j * T j).trace.re
    simpa only [hT j] using trace_conjTranspose_self_nonneg (T j))
    ⟨i, Finset.mem_univ _, by
      change 0 < (T i * T i).trace.re
      simpa only [hT i] using trace_conjTranspose_self_pos (T i) hi⟩

/-- A nontrivial common left kernel contradicts nonnegative q. It suffices
to use the same Hermitian-family descent with J=I and α=0. -/
theorem rank_deficient_negative_direction {p k m : ℕ}
    (R : Fin m → Frame p k) (T : Fin m → Square k) (D : Fin m → Square p)
    (S : Square k) (htr : ∀ j, (T j).trace = 0) (hp : 0 < S.trace.re) (hk : 0 < k)
    (y : Fin p → ℂ) (hy : y ≠ 0) (hker : ∀ j, (R j)ᴴ *ᵥ y = 0) :
    ∃ Y, compressionQuadratic R T D S Y < 0 := by
  classical
  let a : Fin k := ⟨0,hk⟩
  let L : Frame p k := fun i j => if j = a then y i else 0
  have hL : L ≠ 0 := by
    intro h
    apply hy
    funext i
    have e := congrArg (fun M : Frame p k => M i a) h
    simpa [L] using e
  have hR (j : Fin m) : (R j)ᴴ * L = ((0 : ℝ) : ℂ) • (1 : Square k) := by
    ext i v
    change (∑ l, (R j)ᴴ i l * L l v) = ((0 : ℂ) • (1 : Square k)) i v
    rw [zero_smul]
    by_cases hv : v = a
    · have eh := congrFun (hker j) i
      simpa [Matrix.mulVec, dotProduct, L, hv] using eh
    · simp [L, hv]
  apply high_rank_negative_direction L (1 : Square k) R T D S (fun _ => 0)
    hL hR _ _ hp
  · simpa only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using htr
  · simp

/-- Nonnegative q at a positive stationary value forces full row rank of R
and the precise kernel dimension mk-p used in the manuscript. -/
theorem stackR_full_row_rank_of_quadratic_nonneg {p k m : ℕ}
    (R : Fin m → Frame p k) (T : Fin m → Square k) (D : Fin m → Square p)
    (S : Square k) (htr : ∀ j, (T j).trace = 0) (hp : 0 < S.trace.re) (hk : 0 < k)
    (hq : ∀ Y, 0 ≤ compressionQuadratic R T D S Y) :
    let A := Matrix.toEuclideanLin (stackR R)
    A.range = ⊤ ∧ Module.finrank ℂ A.ker = m*k-p := by
  let A := Matrix.toEuclideanLin (stackR R)
  have hc : A.rangeᗮ = ⊥ := by
    rw [LinearMap.orthogonal_range, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hn
    have hy : x.ofLp ≠ 0 := by
      intro h
      apply hn
      exact WithLp.ofLp_injective 2 h
    have hker (j : Fin m) : (R j)ᴴ *ᵥ x.ofLp = 0 := by
      have e : (Matrix.toEuclideanLin (stackR R)ᴴ) x = 0 := LinearMap.mem_ker.mp hx
      rw [Matrix.toLpLin_apply] at e
      funext i
      exact congrArg (fun v : EuclideanSpace ℂ (Fin m × Fin k) => v (j,i)) e
    obtain ⟨Y,hY⟩ := rank_deficient_negative_direction R T D S htr hp hk x.ofLp hy hker
    exact (not_lt_of_ge (hq Y)) hY
  have hfull : A.range = ⊤ := by
    rw [← A.range.orthogonal_orthogonal, hc, Submodule.bot_orthogonal_eq_top]
  have hdim := A.finrank_range_add_finrank_ker
  rw [hfull, finrank_top, finrank_euclideanSpace, finrank_euclideanSpace,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at hdim
  change A.range = ⊤ ∧ Module.finrank ℂ A.ker = m*k-p
  exact ⟨hfull, by omega⟩

end Vienna14
#print axioms Vienna14.sum_hermitian_sq_trace_pos
#print axioms Vienna14.rank_deficient_negative_direction
#print axioms Vienna14.stackR_full_row_rank_of_quadratic_nonneg

