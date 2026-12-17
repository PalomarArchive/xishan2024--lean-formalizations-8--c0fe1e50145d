module
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Vienna14.DecisionModelPath
@[expose] public section
noncomputable section
namespace Vienna14
open MvPolynomial Matrix
open scoped BigOperators Matrix
def symbolicError {n e : ℕ} (r : Fin e) (i j : Fin n) :
    MvPolynomial (ErrorCoord n e) ℂ :=
  X (r,i,j,false) + C Complex.I * X (r,i,j,true)

def symbolicErrorStar {n e : ℕ} (r : Fin e) (i j : Fin n) :
    MvPolynomial (ErrorCoord n e) ℂ :=
  X (r,i,j,false) - C Complex.I * X (r,i,j,true)

def evaluateComplexModel {κ : Type*} (a : κ → ℝ) : MvPolynomial κ ℂ →+* ℂ :=
  eval₂Hom (RingHom.id ℂ) (fun i => (a i : ℂ))

def gramColumns {n e : ℕ} (A : Fin e → Square n) : Matrix (Fin n × Fin n) (Fin e) ℂ :=
  fun ij r => A r ij.1 ij.2

def symbolicGram {n e : ℕ} : Matrix (Fin e) (Fin e) (MvPolynomial (ErrorCoord n e) ℂ) :=
  fun r s => ∑ ij : Fin n × Fin n, symbolicErrorStar r ij.1 ij.2 * symbolicError s ij.1 ij.2

theorem evaluate_symbolicGram {n e : ℕ} (a : ErrorCoord n e → ℝ) :
    (symbolicGram (n := n) (e := e)).map (evaluateComplexModel a) =
      (gramColumns (coordinatesToErrors a))ᴴ * gramColumns (coordinatesToErrors a) := by
  classical
  ext r s
  change evaluateComplexModel a _ = _
  rw [symbolicGram,Matrix.mul_apply,map_sum]
  apply Finset.sum_congr rfl
  intro ij h
  have hp (r : Fin e) :
      evaluateComplexModel a (symbolicError r ij.1 ij.2) = coordinatesToErrors a r ij.1 ij.2 := by
    apply Complex.ext <;> simp [evaluateComplexModel, symbolicError,coordinatesToErrors,
      Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
  have hs :
      evaluateComplexModel a (symbolicErrorStar r ij.1 ij.2) = star (coordinatesToErrors a r ij.1 ij.2) := by
    apply Complex.ext <;> simp [evaluateComplexModel,symbolicErrorStar,coordinatesToErrors,
      Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im]
  rw [map_mul,hp,hs]
  rfl

def polynomialRealPart {κ : Type*} (P : MvPolynomial κ ℂ) : MvPolynomial κ ℝ :=
  ∑ u ∈ P.support, monomial u (P.coeff u).re

theorem eval_polynomialRealPart {κ : Type*} (a : κ → ℝ) (P : MvPolynomial κ ℂ) :
    eval a (polynomialRealPart P) = (evaluateComplexModel a P).re := by
  classical
  unfold polynomialRealPart
  rw [map_sum]
  conv_rhs => rw [P.as_sum, map_sum]
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro u hu
  change eval a (monomial u _) = (eval₂ (RingHom.id ℂ) (fun i => (a i : ℂ)) (monomial u _)).re
  rw [eval_monomial,eval₂_monomial]
  simp only [RingHom.id_apply]
  change _ * (∏ i ∈ u.support, a i ^ u i) =
    ((P.coeff u) * ∏ i ∈ u.support, (a i : ℂ) ^ u i).re
  have hp : (∏ i ∈ u.support, (a i : ℂ) ^ u i) =
      ((∏ i ∈ u.support, a i ^ u i : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hp]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

def gramPolynomial (n e : ℕ) : MvPolynomial (ErrorCoord n e) ℝ :=
  polynomialRealPart (symbolicGram (n := n) (e := e)).det

theorem eval_gramPolynomial (n e : ℕ) (a : ErrorCoord n e → ℝ) :
    (eval a (gramPolynomial n e) : ℂ) =
      ((gramColumns (coordinatesToErrors a))ᴴ * gramColumns (coordinatesToErrors a)).det := by
  rw [gramPolynomial,eval_polynomialRealPart,RingHom.map_det]
  change (( ((symbolicGram (n := n) (e := e)).map (evaluateComplexModel a)).det ).re : ℂ) = _
  rw [evaluate_symbolicGram]
  let M := gramColumns (coordinatesToErrors a)
  have he : star (Mᴴ * M).det = (Mᴴ * M).det := by
    rw [← Matrix.det_conjTranspose,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have hi : (Mᴴ * M).det.im = 0 := by
    have h := congrArg Complex.im he
    simp at h
    linarith
  apply Complex.ext <;> simp [M] at hi ⊢
  exact hi.symm

open scoped ComplexOrder in
theorem gramPolynomial_ne_zero_iff (n e : ℕ) (a : ErrorCoord n e → ℝ) :
    eval a (gramPolynomial n e) ≠ 0 ↔ LinearIndependent ℂ (coordinatesToErrors a) := by
  classical
  let M := gramColumns (coordinatesToErrors a)
  have he : eval a (gramPolynomial n e) ≠ 0 ↔ (Mᴴ*M).det ≠ 0 := by
    rw [← eval_gramPolynomial]
    simp
  rw [he, ne_eq, ← Matrix.exists_mulVec_eq_zero_iff, Fintype.linearIndependent_iff]
  constructor
  · intro h w hw r
    by_contra hr
    apply h
    have hMw : M *ᵥ w = 0 := by
      ext ij
      have hs := congrArg (fun A : Square n => A ij.1 ij.2) hw
      simpa [Matrix.mulVec, dotProduct, M, gramColumns,Matrix.sum_apply,Matrix.smul_apply,
        mul_comm] using hs
    exact ⟨w,fun he => hr (congrFun he r), (Matrix.conjTranspose_mul_self_mulVec_eq_zero M w).mpr hMw⟩
  · intro h he
    obtain ⟨w,hw,hww⟩ := he
    have hMw := (Matrix.conjTranspose_mul_self_mulVec_eq_zero M w).mp hww
    apply hw
    funext r
    apply h w _ r
    ext i j
    have hh := congrFun hMw (i,j)
    simpa [Matrix.mulVec,dotProduct,M,gramColumns,Matrix.sum_apply,Matrix.smul_apply,
      mul_comm] using hh

theorem gramPolynomial_ne_zero (n e : ℕ) (he : e ≤ n*n) : gramPolynomial n e ≠ 0 := by
  classical
  let emb : Fin e ↪ Fin n × Fin n := (Fin.castLEEmb he).trans
    (finProdFinEquiv.symm.toEmbedding)
  let a : ErrorCoord n e → ℝ := fun ⟨r,i,j,b⟩ =>
    if b = false ∧ (i,j) = emb r then 1 else 0
  have hA : LinearIndependent ℂ (coordinatesToErrors a) := by
    rw [Fintype.linearIndependent_iff]
    intro w hw r
    have h := congrArg (fun M : Square n => M (emb r).1 (emb r).2) hw
    rw [Matrix.sum_apply,Finset.sum_eq_single r] at h
    · have h1 : coordinatesToErrors a r (emb r).1 (emb r).2 = 1 := by
        apply Complex.ext <;> simp [coordinatesToErrors,a]
      simpa [h1,Matrix.smul_apply] using h
    · intro s _ hs
      have hne : ((emb r).1,(emb r).2) ≠ emb s := by
        intro he
        exact hs (emb.injective he.symm)
      have h0 : coordinatesToErrors a s (emb r).1 (emb r).2 = 0 := by
        apply Complex.ext <;> simp [coordinatesToErrors,a,hne]
      simp [Matrix.smul_apply,h0]
    · simp
  intro hzero
  exact (gramPolynomial_ne_zero_iff n e a).mpr hA (by simp [hzero])

end Vienna14
#print axioms Vienna14.eval_gramPolynomial
#print axioms Vienna14.gramPolynomial_ne_zero_iff
#print axioms Vienna14.gramPolynomial_ne_zero

