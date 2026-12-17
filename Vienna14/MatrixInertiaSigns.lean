module
public import Vienna14.MatrixQuadraticEigen
public import Vienna14.DescartesExact
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public section
noncomputable section
namespace Vienna14
open scoped Matrix BigOperators
open Matrix Polynomial

theorem real_symmetric_neg_charpoly_roots {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : M.IsHermitian) :
    (-M).charpoly.roots = Multiset.map (fun i => -hM.eigenvalues i) Finset.univ.val := by
  let P : Matrix ι ι ℝ := hM.eigenvectorUnitary
  have hP : Pᵀ * P = 1 := by
    simpa only [P,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hM' : M = P * Matrix.diagonal hM.eigenvalues * Pᵀ := by
    simpa [P,Unitary.conjStarAlgAut_apply,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
      using hM.spectral_theorem
  have hf : (-M).charpoly = (Matrix.diagonal (fun i => -hM.eigenvalues i)).charpoly := by
    have hneg : -M = (P * Matrix.diagonal (fun i => -hM.eigenvalues i)) * Pᵀ := by
      have hdiag : Matrix.diagonal (fun i => -hM.eigenvalues i) = -Matrix.diagonal hM.eigenvalues := by
        ext i j
        by_cases h : i = j <;> simp [h]
      rw [hdiag,mul_neg,neg_mul,← hM']
    conv_lhs => rw [hneg]
    rw [Matrix.charpoly_mul_comm,← mul_assoc,hP,one_mul]
  rw [hf,Matrix.charpoly_diagonal,Polynomial.roots_prod]
  · simp
  · exact Finset.prod_ne_zero_iff.mpr (fun i _ => Polynomial.X_sub_C_ne_zero _)


open scoped BigOperators
open Polynomial

lemma signed_indicator_sum {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    (∑ i, if 0 < w i then (1:ℤ) else if w i < 0 then -1 else 0) =
      ({i | 0 < w i}.ncard : ℤ) - ({i | w i < 0}.ncard : ℤ) := by
  classical
  have he (i : ι) : (if 0 < w i then (1:ℤ) else if w i < 0 then -1 else 0) =
      (if 0 < w i then 1 else 0) - (if w i < 0 then 1 else 0) := by
    by_cases h : 0 < w i
    · simp [h,h.not_gt]
    · by_cases g : w i < 0 <;> simp [h,g]
  simp_rw [he,Finset.sum_sub_distrib]
  congr 1
  · rw [Set.ncard_eq_toFinset_card]
    simp
  · rw [Set.ncard_eq_toFinset_card]
    simp

lemma weightedSumSquares_sigInt {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    ((sigPos (QuadraticMap.weightedSumSquares ℝ w)) : ℤ) -
    ((sigNeg (QuadraticMap.weightedSumSquares ℝ w)) : ℤ) =
    ∑ i, if 0 < w i then (1:ℤ) else if w i < 0 then -1 else 0 := by
  rw [QuadraticForm.sigPos_weightedSumSquares,QuadraticForm.sigNeg_weightedSumSquares,
    signed_indicator_sum]


open scoped Matrix BigOperators
open Matrix Polynomial

theorem formSig_matrix_eq_signVariations {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : M.IsHermitian) :
    ((sigPos (matrixQuadratic M)) : ℤ) -
    ((sigNeg (matrixQuadratic M)) : ℤ) =
      (M.charpoly.signVariations : ℤ) - ((-M).charpoly.signVariations : ℤ) := by
  have hdiag := real_symmetric_matrix_quadratic_diagonal M hM
  rw [← hdiag.sigPos_eq,← hdiag.sigNeg_eq,
    QuadraticForm.sigPos_weightedSumSquares, QuadraticForm.sigNeg_weightedSumSquares]
  have hneg : (-M).IsHermitian := hM.neg
  rw [Descartes_exact_of_real_split _ hM.splits_charpoly,
    Descartes_exact_of_real_split _ hneg.splits_charpoly]
  rw [hM.roots_charpoly_eq_eigenvalues,real_symmetric_neg_charpoly_roots M hM]
  congr 1
  · rw [Multiset.countP_map,Set.ncard_eq_toFinset_card]
    simp [← Finset.filter_val]
  · rw [Multiset.countP_map,Set.ncard_eq_toFinset_card]
    simp [← Finset.filter_val]


#print axioms formSig_matrix_eq_signVariations
end Vienna14

