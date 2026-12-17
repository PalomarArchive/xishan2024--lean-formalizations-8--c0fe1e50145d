module
public import Vienna35.ProjectorOrder
public import Vienna35.PairReindex
public import Vienna35.Witness

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical Matrix ComplexOrder MatrixOrder

variable {S I A : Type*} [Fintype S] [Fintype I] [Fintype A]

theorem complexSitePerm_star (p : S → Equiv.Perm I) :
    (complexSitePerm (A := A) p)ᴴ = complexSitePerm (fun s => (p s)⁻¹) := by
  ext x y
  have he : x = (fun s i => y s (p s i)) ↔ y = (fun s i => x s ((p s)⁻¹ i)) := by
    constructor
    · intro h
      funext s i
      have hh := congrFun (congrFun h s) ((p s)⁻¹ i)
      simpa using hh.symm
    · intro h
      funext s i
      have hh := congrFun (congrFun h s) (p s i)
      simpa using hh.symm
  simp [Matrix.conjTranspose_apply, complexSitePerm_apply, he, apply_ite]

theorem involution_sub_psd {Y : Type*} [Fintype Y] [DecidableEq Y] (U : Matrix Y Y ℂ)
    (hU : U.IsHermitian) (hUU : U*U=1) : (1-U).PosSemidef := by
  have h : (1-U)ᴴ * (1-U) = (2 : ℂ) • (1-U) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hU.eq,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hUU]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_mul]
    ring
  have hp := Matrix.posSemidef_conjTranspose_mul_self (1-U)
  rw [h] at hp
  have ht := hp.smul (a := (2 : ℂ)⁻¹) (by norm_num [Complex.nonneg_iff])
  simpa [smul_smul] using ht

theorem block_one_sub_psd {T : Type*} (inCut : T → S → Prop) (t : T) :
    (1 - complexSitePerm (A := A) (blockPerm false true inCut (some t))).PosSemidef := by
  apply involution_sub_psd
  · rw [Matrix.IsHermitian, complexSitePerm_star]
    congr 1
    funext a
    by_cases ht : inCut t a <;> simp [blockPerm, ht]
  · ext x y
    simp only [Matrix.mul_apply, complexSitePerm_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_apply]
    have he : (fun s i => x s (blockPerm false true inCut (some t) s
      (blockPerm false true inCut (some t) s i))) = x := by
      funext a b
      by_cases ht : inCut t a <;> simp [blockPerm, ht]
    simp [he, eq_comm]

theorem normalized_twoCopy_psd {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) :
    ((((localDim n d / (cutCount n * (localDim n d - 1)) : ℝ) : ℂ)) •
      blockMatrix (A := Fin d) (cutCount n : ℂ) false true
        (fun (T : halfCuts n) j => j ∈ T.1)).PosSemidef := by
  unfold blockMatrix
  have hc : (Fintype.card (halfCuts n) : ℂ) = (cutCount n : ℂ) := by
    simp [cutCount, Fintype.card_coe, Finset.card_powersetCard]
  rw [← hc]
  have H :
      (∑ T : halfCuts n, (1 - complexSitePerm (A := Fin d) (blockPerm false true
        (fun (T : halfCuts n) j => j ∈ T.1) (some T)))) =
      (Fintype.card (halfCuts n) : ℂ) • 1 - ∑ T : halfCuts n,
        complexSitePerm (blockPerm false true (fun (T : halfCuts n) j => j ∈ T.1) (some T)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  have h1 := localDim_gt_one hn hd
  have h2 := cutCount_pos n
  have hP := Matrix.posSemidef_sum (R := ℂ) (ι := halfCuts n) Finset.univ
    (fun i _ => block_one_sub_psd (A := Fin d) (fun (T : halfCuts n) j => j ∈ T.1) i)
  have hq : (0 : ℂ) ≤ ((localDim n d / (cutCount n * (localDim n d - 1)) : ℝ) : ℂ) := by
    exact Complex.nonneg_iff.mpr ⟨div_nonneg (by linarith) (mul_nonneg h2.le (sub_nonneg.mpr h1.le)), (Complex.ofReal_im _).symm⟩
  have ht := hP.smul hq
  refine Eq.mpr (congrArg Matrix.PosSemidef ?_) ht
  ext a b
  simp [Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, Matrix.natCast_apply, Matrix.one_apply, mul_ite]


theorem tensorMatrix_conjTranspose {J X : Type*} [Fintype J] [Fintype X]
    (M : J → Matrix X X ℂ) :
    (tensorMatrix M)ᴴ = tensorMatrix (fun j => (M j)ᴴ) := by
  ext x y
  simp [tensorMatrix, star_prod]

theorem tensorMatrix_psd {J X : Type*} [Fintype J] [Fintype X]
    (M : J → Matrix X X ℂ) (h : ∀ j, (M j).PosSemidef) :
    (tensorMatrix M).PosSemidef := by
  have hb (j : J) : ∃ B : Matrix X X ℂ, M j = Bᴴ * B := by
    simpa [Matrix.star_eq_conjTranspose] using CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (h j).nonneg
  choose B hB using hb
  have e : tensorMatrix M = (tensorMatrix B)ᴴ * tensorMatrix B := by
    rw [tensorMatrix_conjTranspose, tensorMatrix_mul]
    congr 1
    exact funext hB
  rw [e]
  exact Matrix.posSemidef_conjTranspose_mul_self _

#print axioms Vienna35.tensorMatrix_psd
end
end Vienna35
