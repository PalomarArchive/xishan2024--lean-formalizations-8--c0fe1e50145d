module
public import Vienna14.PenaltyDetPolynomial
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.FieldTheory.Separable
public import Mathlib.Analysis.Complex.Polynomial.Basic
@[expose] public section
noncomputable section
namespace Vienna14
open scoped BigOperators Matrix

/-- A root of the characteristic polynomial gives a nonzero eigenvector
over the scalar field, directly from the evaluated determinant. -/
theorem matrix_eigenvector_of_charpoly_root {I K : Type*}
    [Fintype I] [DecidableEq I] [Field K] (M : Matrix I I K) (μ : K)
    (hμ : M.charpoly.eval μ = 0) :
    ∃ v : I → K, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  rw [Matrix.eval_charpoly] at hμ
  obtain ⟨v,hv,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hμ
  refine ⟨v,hv,?_⟩
  have he : Matrix.scalar I μ = μ • (1 : Matrix I I K) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.scalar,Matrix.diagonal,h]
  rw [Matrix.sub_mulVec,he,Matrix.smul_mulVec,Matrix.one_mulVec,sub_eq_zero] at h
  exact h.symm

theorem matrix_power_mulVec_of_eigenvector {I K : Type*}
    [Fintype I] [DecidableEq I] [Field K] (M : Matrix I I K) (μ : K)
    (v : I → K) (hv : M *ᵥ v = μ • v) (j : ℕ) :
    M^j *ᵥ v = μ^j • v := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec,hv,Matrix.mulVec_smul,ih,smul_smul,pow_succ,mul_comm]

/-- A separable characteristic polynomial of regular left multiplication
forces the manuscript's cyclic list 1,V,…,V^(B−1) to be independent. -/
theorem powers_linearIndependent_of_mulCharpoly_separable {I A : Type*}
    [Fintype I] [DecidableEq I] [Ring A] [Algebra ℝ A]
    (b : Module.Basis I ℝ A) (V : A) (m : ℕ) (hm : Fintype.card I = m)
    (hsep : ((Algebra.leftMulMatrix b V).charpoly).Separable) :
    LinearIndependent ℝ (fun j : Fin m => V^j.val) := by
  classical
  cases m with
  | zero => exact linearIndependent_empty_type
  | succ m =>
    rw [Fintype.linearIndependent_iff]
    intro w hw j
    let p : Polynomial ℂ := ∑ i : Fin (m+1), Polynomial.monomial i.val (w i : ℂ)
    let L := Algebra.leftMulMatrix b V
    let F : Matrix I I ℝ →ₐ[ℝ] Matrix I I ℂ := (Algebra.ofId ℝ ℂ).mapMatrix
    let LK := F L
    have hzero : (∑ i : Fin (m+1), w i • LK^i.val) = 0 := by
      have H := congrArg (F.comp (Algebra.leftMulMatrix b)) hw
      simpa only [map_sum,map_smul,map_pow,map_zero,AlgHom.comp_apply,L,LK] using H
    have hdeg : p.natDegree ≤ m := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro i _
      exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.isLt)
    have hev (α : L.charpoly.rootSet ℂ) : p.eval (α:ℂ) = 0 := by
      have hα := (Polynomial.mem_rootSet.mp α.2).2
      have hSe : LK.charpoly.eval (α:ℂ) = 0 := by
        change ((L.map (algebraMap ℝ ℂ)).charpoly).eval (α:ℂ) = 0
        rw [Matrix.charpoly_map,Polynomial.eval_map]
        exact hα
      obtain ⟨v,hv,hvμ⟩ := matrix_eigenvector_of_charpoly_root LK (α:ℂ) hSe
      have hh := congrArg (fun M : Matrix I I ℂ => M *ᵥ v) hzero
      simp only [Matrix.sum_mulVec,Matrix.smul_mulVec,
        matrix_power_mulVec_of_eigenvector LK (α:ℂ) v hvμ, Matrix.zero_mulVec] at hh
      have he : (p.eval (α:ℂ)) • v = 0 := by
        rw [show p.eval (α:ℂ) = ∑ i : Fin (m+1), (w i : ℂ)*(α:ℂ)^i.val by
          simp [p,Polynomial.eval_finsetSum,Polynomial.eval_monomial]]
        rw [Finset.sum_smul]
        convert hh using 1
        apply Finset.sum_congr rfl
        intro i hi
        funext k
        change ((w i : ℂ)*(α:ℂ)^i.val) * v k = (w i : ℂ)*((α:ℂ)^i.val*v k)
        ring
      exact (smul_eq_zero.mp he).resolve_right hv
    have hcard : Fintype.card (L.charpoly.rootSet ℂ) = m+1 := by
      rw [Polynomial.card_rootSet_eq_natDegree (K := ℂ) hsep (IsAlgClosed.splits _),
        Matrix.charpoly_natDegree_eq_dim,hm]
    have hz : p = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
      Subtype.val_injective hev (by rw [hcard]; omega)
    have hj := congrArg (fun f : Polynomial ℂ => f.coeff j.val) hz
    have he : p.coeff j.val = (w j : ℂ) := by
      unfold p
      rw [Polynomial.finsetSum_coeff,Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        have h' : i.val ≠ j.val := fun e => hi (Fin.ext e)
        simp [Polynomial.coeff_monomial,h']
      · simp
    rw [he,Polynomial.coeff_zero] at hj
    exact Complex.ofReal_eq_zero.mp hj

end Vienna14
#print axioms Vienna14.powers_linearIndependent_of_mulCharpoly_separable

