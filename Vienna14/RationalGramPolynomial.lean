module
public import Vienna14.GramPolynomial
public import Mathlib.Algebra.MvPolynomial.Funext
@[expose] public section
namespace Vienna14
open MvPolynomial
noncomputable section

def pairMul {R : Type*} [CommRing R] (z w : R × R) : R × R :=
  (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1)
def pairValue {R : Type*} [CommRing R] (f : R →+* ℝ) (z : R × R) : ℂ :=
  ⟨f z.1,f z.2⟩
theorem pairValue_mul {R : Type*} [CommRing R] (f : R →+* ℝ) (z w : R × R) :
    pairValue f (pairMul z w) = pairValue f z * pairValue f w := by
  apply Complex.ext <;> simp [pairValue,pairMul,Complex.mul_re,Complex.mul_im]

def pairDet {R : Type*} [CommRing R] : (n : ℕ) → (Fin n → Fin n → R × R) → R × R
  | 0, _ => (1,0)
  | n+1, A =>
    let term (j : Fin (n+1)) := pairMul (pairMul (((-1:R)^j.val),0) (A 0 j))
      (pairDet n (fun r c => A r.succ (j.succAbove c)))
    (∑ j, (term j).1, ∑ j, (term j).2)

theorem pairValue_det {R : Type*} [CommRing R] (f : R →+* ℝ) (n : ℕ)
    (A : Fin n → Fin n → R × R) :
    pairValue f (pairDet n A) = (Matrix.of (fun i j => pairValue f (A i j))).det := by
  induction n with
  | zero =>
    rw [Matrix.det_fin_zero]
    apply Complex.ext <;> simp [pairDet,pairValue]
  | succ n ih =>
    rw [Matrix.det_succ_row_zero]
    let term (j : Fin (n+1)) := pairMul (pairMul (((-1:R)^j.val),0) (A 0 j))
      (pairDet n (fun r c => A r.succ (j.succAbove c)))
    change pairValue f (∑ j, (term j).1, ∑ j, (term j).2) = _
    have he : pairValue f (∑ j, (term j).1, ∑ j, (term j).2) =
        ∑ j, pairValue f (term j) := by
      apply Complex.ext <;> simp [pairValue,Complex.re_sum,Complex.im_sum]
    rw [he]
    apply Finset.sum_congr rfl
    intro j _
    unfold term
    rw [pairValue_mul,pairValue_mul,ih]
    have ho : pairValue f (((-1:R)^j.val),0) = (-1:ℂ)^j.val := by
      have h (c : R) : pairValue f (c,0) = Complex.ofReal (f c) := by
        apply Complex.ext <;> simp [pairValue]
      rw [h]
      simp
    rw [ho]
    rfl

def rationalGramPairEntry {n e : ℕ} (r s : Fin e) :
    MvPolynomial (ErrorCoord n e) ℚ × MvPolynomial (ErrorCoord n e) ℚ :=
  let term (ij : Fin n × Fin n) : MvPolynomial (ErrorCoord n e) ℚ × MvPolynomial (ErrorCoord n e) ℚ :=
    pairMul (X (r,ij.1,ij.2,false),-X (r,ij.1,ij.2,true))
      (X (s,ij.1,ij.2,false),X (s,ij.1,ij.2,true))
  (∑ ij, (term ij).1,∑ ij, (term ij).2)

theorem rationalGramPairEntry_eq {n e : ℕ} (v : ErrorCoord n e → ℝ) (r s : Fin e) :
    pairValue (eval₂Hom (Rat.castHom ℝ) v) (rationalGramPairEntry (n := n) r s) =
      (Matrix.conjTranspose (gramColumns (coordinatesToErrors v)) *
        gramColumns (coordinatesToErrors v)) r s := by
  rw [Matrix.mul_apply]
  let term (ij : Fin n × Fin n) : MvPolynomial (ErrorCoord n e) ℚ × MvPolynomial (ErrorCoord n e) ℚ :=
    pairMul (X (r,ij.1,ij.2,false),-X (r,ij.1,ij.2,true))
      (X (s,ij.1,ij.2,false),X (s,ij.1,ij.2,true))
  let f := eval₂Hom (Rat.castHom ℝ) v
  change pairValue f (∑ j, (term j).1, ∑ j, (term j).2) = _
  have h : pairValue f (∑ j, (term j).1, ∑ j, (term j).2) =
      ∑ j, pairValue f (term j) := by
    apply Complex.ext <;> simp [pairValue,Complex.re_sum,Complex.im_sum]
  rw [h]
  apply Finset.sum_congr rfl
  intro ⟨i,j⟩ _
  dsimp only [term]
  rw [pairValue_mul]
  congr 1
  all_goals (apply Complex.ext <;>
    simp [f,pairValue,gramColumns,coordinatesToErrors,Matrix.conjTranspose_apply])

def rationalGramPolynomial (n e : ℕ) : MvPolynomial (ErrorCoord n e) ℚ :=
  (pairDet e (rationalGramPairEntry (n := n))).1

theorem rationalGramPolynomial_cast (n e : ℕ) :
    MvPolynomial.map (Rat.castHom ℝ) (rationalGramPolynomial n e) = gramPolynomial n e := by
  apply MvPolynomial.funext
  intro a
  rw [MvPolynomial.eval_map]
  let f := eval₂Hom (Rat.castHom ℝ) a
  have h := pairValue_det f e (rationalGramPairEntry (n := n))
  rw [show Matrix.of (fun i j => pairValue f (rationalGramPairEntry (n := n) i j)) =
      Matrix.conjTranspose (gramColumns (coordinatesToErrors a)) *
        gramColumns (coordinatesToErrors a) by
      ext i j
      exact rationalGramPairEntry_eq a i j, ← eval_gramPolynomial] at h
  exact congrArg Complex.re h

#print axioms rationalGramPolynomial_cast
end
end Vienna14
