module
public import Vienna14.Hermitian
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

@[expose] public section
namespace Vienna14
open Matrix
open scoped BigOperators Matrix

/-- Skew-Hermitian generator of the normal displacement X_perp Y. -/
def normalGenerator {n k p : ℕ} (X : Frame n k) (U : Frame n p) (Y : Frame p k) :
    Square n := U * Y * Xᴴ - X * Yᴴ * Uᴴ

theorem normalGenerator_star {n k p : ℕ} (X : Frame n k) (U : Frame n p) (Y : Frame p k) :
    (normalGenerator X U Y)ᴴ = -normalGenerator X U Y := by
  simp only [normalGenerator, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, neg_sub]

theorem normalGenerator_apply_frame {n k p : ℕ}
    (X : Frame n k) (U : Frame n p) (Y : Frame p k)
    (hX : Isometry X) (hUX : Uᴴ * X = 0) :
    normalGenerator X U Y * X = U * Y := by
  change Xᴴ * X = 1 at hX
  rw [normalGenerator, Matrix.sub_mul,
    Matrix.mul_assoc _ _ X, Matrix.mul_assoc _ _ X, hX, hUX, Matrix.mul_one,
    Matrix.mul_zero, sub_zero]

theorem normalGenerator_apply_normal {n k p : ℕ}
    (X : Frame n k) (U : Frame n p) (Y : Frame p k)
    (hU : Isometry U) (hXU : Xᴴ * U = 0) :
    normalGenerator X U Y * U = -(X * Yᴴ) := by
  change Uᴴ * U = 1 at hU
  rw [normalGenerator, Matrix.sub_mul,
    Matrix.mul_assoc _ _ U, Matrix.mul_assoc _ _ U, hU, hXU, Matrix.mul_one,
    Matrix.mul_zero, zero_sub]

theorem normalGenerator_sq_apply_frame {n k p : ℕ}
    (X : Frame n k) (U : Frame n p) (Y : Frame p k)
    (hX : Isometry X) (hU : Isometry U) (hUX : Uᴴ * X = 0) :
    normalGenerator X U Y ^ 2 * X = -(X * (Yᴴ * Y)) := by
  have hXU := congrArg (fun M : Frame p k => Mᴴ) hUX
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_zero] at hXU
  rw [pow_two, Matrix.mul_assoc, normalGenerator_apply_frame _ _ _ hX hUX,
    ← Matrix.mul_assoc, normalGenerator_apply_normal _ _ _ hU hXU, Matrix.neg_mul,
    Matrix.mul_assoc]

/-- This exact unitary path has the same first and second coefficients
at zero as the paper's normalized graph path. -/
noncomputable def exponentialNormalPath {n k p : ℕ} (X : Frame n k)
    (U : Frame n p) (Y : Frame p k) (s : ℝ) : Frame n k :=
  NormedSpace.exp ((s : ℂ) • normalGenerator X U Y) * X

theorem exponentialNormalPath_zero {n k p : ℕ} (X : Frame n k)
    (U : Frame n p) (Y : Frame p k) : exponentialNormalPath X U Y 0 = X := by
  simp [exponentialNormalPath]

theorem exponentialNormalPath_isometry {n k p : ℕ} (X : Frame n k)
    (U : Frame n p) (Y : Frame p k) (s : ℝ) (hX : Isometry X) :
    Isometry (exponentialNormalPath X U Y s) := by
  let K := (s : ℂ) • normalGenerator X U Y
  have hK : Kᴴ = -K := by
    change ((s : ℂ) • normalGenerator X U Y)ᴴ = _
    rw [Matrix.conjTranspose_smul, normalGenerator_star]
    change (starRingEnd ℂ) (s : ℂ) • -normalGenerator X U Y = _
    rw [Complex.conj_ofReal, smul_neg]
  have he : (NormedSpace.exp K)ᴴ * NormedSpace.exp K = 1 := by
    rw [← Matrix.exp_conjTranspose, hK, ← Matrix.exp_add_of_commute (h := (Commute.refl K).neg_left),
      neg_add_cancel, NormedSpace.exp_zero]
  change (NormedSpace.exp K * X)ᴴ * (NormedSpace.exp K * X) = 1
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc
    (NormedSpace.exp K)ᴴ (NormedSpace.exp K) X, he, Matrix.one_mul]
  exact hX

end Vienna14
#print axioms Vienna14.normalGenerator_sq_apply_frame
#print axioms Vienna14.exponentialNormalPath_isometry

