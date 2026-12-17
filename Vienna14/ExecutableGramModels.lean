module
public import Vienna14.RoundedModelDecision
@[expose] public section
namespace Vienna14

/-- Executable rational arithmetic for Gaussian rational matrix entries. -/
def gaussRatValue (z : ℚ × ℚ) : ℂ := ⟨(z.1:ℝ),(z.2:ℝ)⟩

def gaussRatMul (z w : ℚ × ℚ) : ℚ × ℚ :=
  (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1)

theorem gaussRatValue_mul (z w : ℚ × ℚ) :
    gaussRatValue (gaussRatMul z w) = gaussRatValue z * gaussRatValue w := by
  apply Complex.ext <;> simp [gaussRatValue, gaussRatMul, Complex.mul_re, Complex.mul_im]

def gaussRatDet : (n : ℕ) → (Fin n → Fin n → ℚ × ℚ) → ℚ × ℚ
  | 0, _ => (1,0)
  | n+1, A =>
    let term (j : Fin (n+1)) := gaussRatMul
      (gaussRatMul (((-1:ℚ)^j.val),0) (A 0 j))
      (gaussRatDet n (fun r c => A r.succ (j.succAbove c)))
    (∑ j, (term j).1, ∑ j, (term j).2)

theorem gaussRatValue_det (n : ℕ) (A : Fin n → Fin n → ℚ × ℚ) :
    gaussRatValue (gaussRatDet n A) = (Matrix.of (fun i j => gaussRatValue (A i j))).det := by
  induction n with
  | zero =>
    rw [Matrix.det_fin_zero]
    apply Complex.ext <;> simp [gaussRatDet,gaussRatValue]
  | succ n ih =>
    rw [Matrix.det_succ_row_zero]
    let term (j : Fin (n+1)) := gaussRatMul
      (gaussRatMul (((-1:ℚ)^j.val),0) (A 0 j))
      (gaussRatDet n (fun r c => A r.succ (j.succAbove c)))
    change gaussRatValue (∑ j, (term j).1, ∑ j, (term j).2) = _
    have he : gaussRatValue (∑ j, (term j).1, ∑ j, (term j).2) =
        ∑ j, gaussRatValue (term j) := by
      apply Complex.ext <;> simp [gaussRatValue,Complex.re_sum,Complex.im_sum]
    rw [he]
    apply Finset.sum_congr rfl
    intro j _
    unfold term
    rw [gaussRatValue_mul,gaussRatValue_mul,ih]
    have ho : gaussRatValue (((-1:ℚ)^j.val),0) = (-1:ℂ)^j.val := by
      have h (c : ℚ) : gaussRatValue (c,0) = Complex.ofReal c := by
        apply Complex.ext <;> simp [gaussRatValue]
      rw [h]
      push_cast
      simp
    rw [ho]
    rfl

def rationalModelGramEntry {n e : ℕ} (v : ErrorCoord n e → ℤ) (r s : Fin e) : ℚ × ℚ :=
  let term (ij : Fin n × Fin n) :=
    gaussRatMul ((v (r,ij.1,ij.2,false):ℚ),-(v (r,ij.1,ij.2,true):ℚ))
      ((v (s,ij.1,ij.2,false):ℚ),(v (s,ij.1,ij.2,true):ℚ))
  (∑ ij, (term ij).1,∑ ij, (term ij).2)

theorem rationalModelGramEntry_eq {n e : ℕ} (v : ErrorCoord n e → ℤ) (r s : Fin e) :
    gaussRatValue (rationalModelGramEntry v r s) =
      (Matrix.conjTranspose (gramColumns (coordinatesToErrors (fun i => (v i:ℝ)))) *
        gramColumns (coordinatesToErrors (fun i => (v i:ℝ)))) r s := by
  rw [Matrix.mul_apply]
  let term (ij : Fin n × Fin n) :=
    gaussRatMul ((v (r,ij.1,ij.2,false):ℚ),-(v (r,ij.1,ij.2,true):ℚ))
      ((v (s,ij.1,ij.2,false):ℚ),(v (s,ij.1,ij.2,true):ℚ))
  change gaussRatValue (∑ j, (term j).1, ∑ j, (term j).2) = _
  have h : gaussRatValue (∑ j, (term j).1, ∑ j, (term j).2) =
      ∑ j, gaussRatValue (term j) := by
    apply Complex.ext <;> simp [gaussRatValue,Complex.re_sum,Complex.im_sum]
  rw [h]
  apply Finset.sum_congr rfl
  intro ⟨i,j⟩ _
  dsimp only [term]
  rw [gaussRatValue_mul]
  congr 1
  all_goals (apply Complex.ext <;>
    simp [gaussRatValue,gramColumns,coordinatesToErrors,Matrix.conjTranspose_apply])

def executableGramModel (n e : ℕ) (v : ErrorCoord n e → ℤ) : ℚ :=
  (gaussRatDet e (rationalModelGramEntry v)).1

theorem executableGramModel_eq (n e : ℕ) (v : ErrorCoord n e → ℤ) :
    (executableGramModel n e v : ℝ) =
      MvPolynomial.eval (fun i => (v i:ℝ)) (gramPolynomial n e) := by
  unfold executableGramModel
  have h := gaussRatValue_det e (rationalModelGramEntry v)
  rw [show Matrix.of (fun i j => gaussRatValue (rationalModelGramEntry v i j)) =
      Matrix.conjTranspose (gramColumns (coordinatesToErrors (fun i => (v i:ℝ)))) *
        gramColumns (coordinatesToErrors (fun i => (v i:ℝ))) by
      ext i j
      exact rationalModelGramEntry_eq v i j, ← eval_gramPolynomial] at h
  exact congrArg Complex.re h

theorem corrects_all_iff_rounded_models_executable_gram (n k e : ℕ) (hk : 0 < k)
    (p : ErrorCoord n e → Polynomial ℚ) (ell : ℕ) (hell : 0 < ell)
    (brackets : Finset (ℚ × ℚ))
    (hcovers : ∀ a ∈ decisionPositiveSet n k e (gramPolynomial n e),
      ∃ b ∈ brackets, JoinedIn (decisionPositiveSet n k e (gramPolynomial n e)) a
        (fun i => (roundedRationalBracketModel p ell b i : ℝ)/(ell:ℝ))) :
    (∀ a, LinearIndependent ℂ (coordinatesToErrors a) → correctsCoordinates n k e a) ↔
      ∀ v ∈ roundedIndependentModels n e p ell brackets (executableGramModel n e),
        correctsCoordinates n k e (fun i => (v i : ℝ)) :=
  corrects_all_iff_rounded_models n k e hk p ell hell brackets
    (executableGramModel n e) (executableGramModel_eq n e) hcovers

#print axioms executableGramModel_eq
#print axioms corrects_all_iff_rounded_models_executable_gram
end Vienna14
