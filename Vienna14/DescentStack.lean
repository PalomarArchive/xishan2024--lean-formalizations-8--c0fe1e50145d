module
public import Vienna14.HighRank
public import Vienna14.DescentCount
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section
namespace Vienna14
open Matrix
open scoped BigOperators Matrix InnerProductSpace

/-- Stack the output rows, preserving the block and row labels. -/
def rowStack {m k r : ℕ} (B : Fin m → Frame k r) :
    Matrix (Fin m × Fin k) (Fin r) ℂ := fun v a => B v.1 v.2 a

def euclideanColumn {ι σ : Type*} (A : Matrix ι σ ℂ) (a : σ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun i => A i a)

theorem rowStack_gram {m k r s : ℕ} (A : Fin m → Frame k r) (B : Fin m → Frame k s) :
    (rowStack A)ᴴ * rowStack B = ∑ j, (A j)ᴴ * B j := by
  ext i l
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rowStack, Matrix.sum_apply,
    Fintype.sum_prod_type]

/-- A columnwise version of range R† = (kernel R) orthogonal. A span
containing the kernel suffices, so we can use the two manuscript blocks
without requiring the particular completion to be orthonormal. -/
theorem adjoint_range_of_column_annihilation {p m k r s u : ℕ}
    (R : Matrix (Fin p) (Fin m × Fin k) ℂ)
    (A : Matrix (Fin m × Fin k) (Fin s) ℂ)
    (C : Matrix (Fin m × Fin k) (Fin u) ℂ)
    (B : Matrix (Fin m × Fin k) (Fin r) ℂ)
    (hspan : (Matrix.toEuclideanLin R).ker ≤ Submodule.span ℂ
      (Set.range (euclideanColumn A) ∪ Set.range (euclideanColumn C)))
    (hA : Aᴴ * B = 0) (hC : Cᴴ * B = 0) :
    ∃ L : Frame p r, Rᴴ * L = B := by
  have hspan' (a : Fin r) : Submodule.span ℂ
      (Set.range (euclideanColumn A) ∪ Set.range (euclideanColumn C)) ≤
      (ℂ ∙ euclideanColumn B a)ᗮ := by
    apply Submodule.span_le.mpr
    rintro x (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      simpa only [PiLp.inner_apply, RCLike.inner_apply, euclideanColumn, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.zero_apply, Complex.star_def, mul_comm]
        using congrArg (fun M : Frame s r => M i a) hA
    · apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      simpa only [PiLp.inner_apply, RCLike.inner_apply, euclideanColumn, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.zero_apply, Complex.star_def, mul_comm]
        using congrArg (fun M : Frame u r => M i a) hC
  have hmem (a : Fin r) : euclideanColumn B a ∈ (Matrix.toEuclideanLin Rᴴ).range := by
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← LinearMap.orthogonal_ker]
    apply (Submodule.mem_orthogonal _ _).mpr
    intro x hx
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hspan' a (hspan hx))
  choose f hf using fun a => LinearMap.mem_range.mp (hmem a)
  refine ⟨fun i a => f a i, ?_⟩
  ext i a
  have e := hf a
  rw [Matrix.toLpLin_apply] at e
  exact congrArg (fun v : EuclideanSpace ℂ (Fin m × Fin k) => v i) e

def stackR {p m k : ℕ} (R : Fin m → Frame p k) :
    Matrix (Fin p) (Fin m × Fin k) ℂ := fun i j => R j.1 i j.2

/-- Recover the simultaneous block equations for nonzero L using the
two kernel-spanning families from the manuscript. -/
theorem exists_descent_L_of_completed_kernel {p m k r u : ℕ}
    (R : Fin m → Frame p k) (J : Frame k (r+1))
    (A : Fin m → Frame k (r+1)) (C : Fin m → Frame k u)
    (hJ : Isometry J)
    (hspan : (Matrix.toEuclideanLin (stackR R)).ker ≤ Submodule.span ℂ
      (Set.range (euclideanColumn (rowStack A)) ∪ Set.range (euclideanColumn (rowStack C))))
    (hH : ∀ j, ((A j)ᴴ * J)ᴴ = (A j)ᴴ * J)
    (htrace : ∀ j, ((A j)ᴴ * J).trace = 0)
    (hcount : (r+1)*(r+1)-1 + 2*(r+1)*u < m) :
    ∃ a : Fin m → ℝ, ∃ L : Frame p (r+1), L ≠ 0 ∧
      ∀ j, (R j)ᴴ * L = (a j : ℂ) • J := by
  obtain ⟨a, ha, hA, hC⟩ := exists_descent_coefficients
    (fun j => (A j)ᴴ * J) (fun j => (C j)ᴴ * J) hH htrace hcount
  let B (j : Fin m) : Frame k (r+1) := (a j : ℂ) • J
  have hA' : (rowStack A)ᴴ * rowStack B = 0 := by
    simpa only [rowStack_gram, B, Matrix.mul_smul] using hA
  have hC' : (rowStack C)ᴴ * rowStack B = 0 := by
    simpa only [rowStack_gram, B, Matrix.mul_smul] using hC
  obtain ⟨L,hL⟩ := adjoint_range_of_column_annihilation
    (stackR R) (rowStack A) (rowStack C) (rowStack B) hspan hA' hC'
  have hmatch (j : Fin m) : (R j)ᴴ * L = B j := by
    ext i v
    exact congrArg (fun M : Matrix (Fin m × Fin k) (Fin (r+1)) ℂ => M (j,i) v) hL
  refine ⟨a, L, ?_, hmatch⟩
  intro hzero
  apply ha
  funext j
  have hBJ : (a j : ℂ) • J = 0 := by
    change B j = 0
    rw [← hmatch j, hzero, Matrix.mul_zero]
  have hscalar := congrArg (fun M : Frame k (r+1) => Jᴴ * M) hBJ
  have hi : Jᴴ * J = 1 := hJ
  simp only [Matrix.mul_smul, hi, Matrix.mul_zero] at hscalar
  have hh := congrArg (fun M : Square (r+1) => M 0 0) hscalar
  have hc : (a j : ℂ) = 0 := by simpa using hh
  exact_mod_cast hc

/-- The complete algebraic high-rank descent implication: the actual
stack annihilator equations and the actual quadratic form, at the
manuscript bound. Kernel completion and analytic stationarity supply
the premises in the compression theorem. -/
theorem high_rank_descent_of_completed_kernel {p m k r h b : ℕ}
    (R : Fin m → Frame p k) (J : Frame k (r+1)) (T : Fin m → Square k)
    (C : Fin m → Frame k (h-(r+1))) (D : Fin m → Square p) (S : Square k)
    (hJ : Isometry J)
    (hspan : (Matrix.toEuclideanLin (stackR R)).ker ≤ Submodule.span ℂ
      (Set.range (euclideanColumn (rowStack (fun j => T j * J))) ∪
        Set.range (euclideanColumn (rowStack C))))
    (hT : ∀ j, (T j)ᴴ = T j)
    (htrace : ∀ j, (Jᴴ * T j * J).trace = 0)
    (hS : S * (J * Jᴴ) = S) (hp : 0 < S.trace.re)
    (hr : r+1 ≤ b) (hb : b ≤ h) (hm : b*(2*h-b) ≤ m) :
    ∃ Y, compressionQuadratic R T D S Y < 0 := by
  have hH (j : Fin m) : ((T j * J)ᴴ * J)ᴴ = (T j * J)ᴴ * J := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hT j, Matrix.mul_assoc]
  have htr (j : Fin m) : ((T j * J)ᴴ * J).trace = 0 := by
    simpa only [Matrix.conjTranspose_mul, hT j] using htrace j
  obtain ⟨a,L,hL,hR⟩ := exists_descent_L_of_completed_kernel R J (fun j => T j * J)
    C hJ hspan hH htr (descent_count_lt_of_compression_bound hr hb hm)
  exact high_rank_negative_direction L J R T D S a hL hR htrace hS hp

end Vienna14
#print axioms Vienna14.adjoint_range_of_column_annihilation
#print axioms Vienna14.exists_descent_L_of_completed_kernel
#print axioms Vienna14.high_rank_descent_of_completed_kernel

