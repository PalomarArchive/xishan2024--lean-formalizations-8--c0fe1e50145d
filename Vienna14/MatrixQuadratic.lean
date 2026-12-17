module
public import Vienna14.QuadraticApprox
public import Vienna14.ExpRemainder
public import Vienna14.NormalPath

@[expose] public section
namespace Vienna14
open Matrix Asymptotics Filter
open scoped Topology Matrix BigOperators Norms.Operator

def HasMatrixQuadratic {ι κ : Type*} (f : ℝ → Matrix ι κ ℂ)
    (a b c : Matrix ι κ ℂ) : Prop :=
  ∀ i j, HasQuadraticApprox (fun t => f t i j) (a i j) (b i j) (c i j)

namespace HasMatrixQuadratic

theorem const {ι κ : Type*} (a : Matrix ι κ ℂ) :
    HasMatrixQuadratic (fun _ => a) a 0 0 :=
  fun i j => HasQuadraticApprox.const (a i j)

theorem star {ι κ : Type*} {f : ℝ → Matrix ι κ ℂ} {a b c : Matrix ι κ ℂ}
    (hf : HasMatrixQuadratic f a b c) :
    HasMatrixQuadratic (fun t => (f t)ᴴ) aᴴ bᴴ cᴴ := by
  intro i j
  exact (hf j i).map Complex.conjCLE.toContinuousLinearMap

theorem mul {ι κ η : Type*} [Fintype κ] {f : ℝ → Matrix ι κ ℂ}
    {g : ℝ → Matrix κ η ℂ} {a b c : Matrix ι κ ℂ} {d e v : Matrix κ η ℂ}
    (hf : HasMatrixQuadratic f a b c) (hg : HasMatrixQuadratic g d e v) :
    HasMatrixQuadratic (fun t => f t * g t) (a*d) (a*e+b*d) (a*v+b*e+c*d) := by
  intro i j
  have he := HasQuadraticApprox.sum Finset.univ (fun u t => f t i u * g t u j)
    (fun u => a i u*d u j) (fun u => a i u*e u j+b i u*d u j)
    (fun u => a i u*v u j+b i u*e u j+c i u*d u j)
    (fun u _ => (hf i u).mul (hg u j))
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using he

end HasMatrixQuadratic

private theorem op_norm_entry_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) (i : ι) (j : κ) : ‖A i j‖ ≤ ‖A‖ := by
  classical
  rw [Matrix.linfty_opNorm_def]
  exact_mod_cast (Finset.single_le_sum (fun k _ => show 0 ≤ ‖A i k‖₊ from zero_le) (Finset.mem_univ j)).trans
    (Finset.le_sup (f := fun k => ∑ l, ‖A k l‖₊) (Finset.mem_univ i))

theorem exp_real_line_matrix_quadratic {n : ℕ} (K : Square n) :
    HasMatrixQuadratic (fun t : ℝ => NormedSpace.exp ((t : ℂ) • K))
      1 K ((2 : ℂ)⁻¹ • K^2) := by
  intro i j
  have hr := exp_real_line_remainder K
  let R (t : ℝ) : Square n := NormedSpace.exp ((t : ℂ) • K) -
       (1 + (t : ℂ) • K + ((t : ℂ)^2 / 2) • K^2)
  have hb : (fun t : ℝ => R t i j) =O[𝓝 0] R :=
    Asymptotics.isBigO_of_le _ (fun t => op_norm_entry_bound (R t) i j)
  refine (hb.trans_isLittleO hr).congr_left fun t => ?_
  simp only [R, quadraticApprox, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Complex.real_smul, smul_eq_mul, Complex.ofReal_pow]
  ring

theorem normalPath_matrix_quadratic {n k p : ℕ}
    (X : Frame n k) (U : Frame n p) (Y : Frame p k)
    (hX : Isometry X) (hU : Isometry U) (hUX : Uᴴ * X = 0) :
    HasMatrixQuadratic (exponentialNormalPath X U Y) X (U*Y)
      (-(2 : ℂ)⁻¹ • (X * (Yᴴ * Y))) := by
  have h := (exp_real_line_matrix_quadratic (normalGenerator X U Y)).mul
    (HasMatrixQuadratic.const X)
  intro i j
  have he := h i j
  simpa only [exponentialNormalPath, Matrix.one_mul, Matrix.mul_zero, zero_add, add_zero,
    Matrix.smul_mul, normalGenerator_apply_frame _ _ _ hX hUX,
    normalGenerator_sq_apply_frame _ _ _ hX hU hUX, smul_neg, neg_smul] using he

end Vienna14
#print axioms Vienna14.normalPath_matrix_quadratic

