module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public section
noncomputable section
namespace Vienna14
open scoped Matrix
open Matrix

def matrixQuadratic {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    QuadraticForm ℝ (ι → ℝ) := M.toBilin'.toQuadraticMap

theorem matrixQuadratic_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    matrixQuadratic M x = x ⬝ᵥ (M *ᵥ x) := by
  simp [matrixQuadratic,Matrix.toBilin'_apply,dotProduct,Matrix.mulVec,Finset.mul_sum,mul_assoc]

theorem real_symmetric_matrix_quadratic_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : M.IsHermitian) :
    (QuadraticMap.weightedSumSquares ℝ hM.eigenvalues).Equivalent (matrixQuadratic M) := by
  let P : Matrix ι ι ℝ := hM.eigenvectorUnitary
  have hP : Pᵀ * P = 1 := by
    simpa only [P,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hQ : P * Pᵀ = 1 := by
    have H := Unitary.coe_mul_star_self hM.eigenvectorUnitary
    change P * star P = 1 at H
    simpa only [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using H
  let E : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
    { Matrix.mulVecLin P with
      invFun := Pᵀ.mulVec
      left_inv := by intro x; change Pᵀ *ᵥ (P *ᵥ x) = x; rw [mulVec_mulVec,hP,one_mulVec]
      right_inv := by intro x; change P *ᵥ (Pᵀ *ᵥ x) = x; rw [mulVec_mulVec,hQ,one_mulVec] }
  have hM' : M = P * Matrix.diagonal hM.eigenvalues * Pᵀ := by
    simpa [P,Unitary.conjStarAlgAut_apply,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
      using hM.spectral_theorem
  refine ⟨⟨E,fun x => ?_⟩⟩
  rw [matrixQuadratic_apply]
  change (P *ᵥ x) ⬝ᵥ (M *ᵥ (P *ᵥ x)) = _
  have hMX : M *ᵥ (P *ᵥ x) = P *ᵥ (Matrix.diagonal hM.eigenvalues *ᵥ x) := by
    conv_lhs => rw [hM']
    rw [mulVec_mulVec, mul_assoc (P * Matrix.diagonal hM.eigenvalues),hP,mul_one,← mulVec_mulVec]
  rw [hMX, ← Matrix.dotProduct_transpose_mulVec,mulVec_mulVec,hP,one_mulVec]
  simp only [QuadraticMap.weightedSumSquares_apply, Matrix.mulVec_diagonal, dotProduct,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ring

#print axioms real_symmetric_matrix_quadratic_diagonal
end Vienna14
