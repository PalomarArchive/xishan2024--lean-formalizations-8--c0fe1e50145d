module
public import Vienna35.ManuscriptQuartic
public import Vienna35.Purity

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Matrix

def realValue {N : ℕ} (x : Fin N → ℝ) (p : QuarticData N) : ℝ :=
  MvPolynomial.eval₂ (Int.castRingHom ℝ) x p

def pairValue {N : ℕ} (x : Fin N → ℝ) (p : PairPoly N) : ℂ :=
  ⟨realValue x p.1, realValue x p.2⟩

theorem pairValue_mul {N : ℕ} (x : Fin N → ℝ) (p q : PairPoly N) :
    pairValue x (pairMul p q) = pairValue x p * pairValue x q := by
  apply Complex.ext <;> simp [pairValue, pairMul, realValue, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]

def amplitude {N D : ℕ} (r i : Fin D → Fin N) (x : Fin N → ℝ) (j : Fin D) : ℂ :=
  ⟨x (r j), x (i j)⟩

theorem coordPair_value {N : ℕ} (x : Fin N → ℝ) (r i : Fin N) :
    pairValue x (coordPair r i false) = ⟨x r, x i⟩ := by
  apply Complex.ext <;> simp [coordPair, pairValue, realValue]

theorem coordPair_conj_value {N : ℕ} (x : Fin N → ℝ) (r i : Fin N) :
    pairValue x (coordPair r i true) = (starRingEnd ℂ) ⟨x r, x i⟩ := by
  apply Complex.ext <;> simp [coordPair, pairValue, realValue]

def cutMatrix {N D A B : ℕ} (e : Fin A × Fin B ≃ Fin D)
    (r i : Fin D → Fin N) (x : Fin N → ℝ) : Matrix (Fin A) (Fin B) ℂ :=
  fun a b => amplitude r i x (e (a,b))

theorem trace_gram_square {A B : Type*} [Fintype A] [Fintype B]
    (V : Matrix A B ℂ) :
    Matrix.trace ((V * Vᴴ) * (V * Vᴴ)) =
      ∑ a : A, ∑ c : A, ∑ b : B, ∑ d : B,
        (V a b * (starRingEnd ℂ) (V c b)) * (V c d * (starRingEnd ℂ) (V a d)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun c _ => Finset.sum_comm))

theorem cutTraceTerm_value {N D A B : ℕ} (e : Fin A × Fin B ≃ Fin D)
    (r i : Fin D → Fin N) (x : Fin N → ℝ) (u v : Fin A × Fin B) :
    pairValue x (cutTraceTerm e r i (e u) (e v)) =
      (cutMatrix e r i x u.1 u.2 * (starRingEnd ℂ) (cutMatrix e r i x v.1 u.2)) *
      (cutMatrix e r i x v.1 v.2 * (starRingEnd ℂ) (cutMatrix e r i x u.1 v.2)) := by
  simp only [cutTraceTerm, Equiv.symm_apply_apply, pairValue_mul, coordPair_value, coordPair_conj_value,
    cutMatrix, amplitude]

theorem cutPurityQuartic_value {S : Type*} [Fintype S] {N D A B : ℕ}
    (e : S → Fin A × Fin B ≃ Fin D) (r i : Fin D → Fin N) (x : Fin N → ℝ) :
    realValue x (cutPurityQuartic e r i) =
      ∑ s, let V := cutMatrix (e s) r i x; (Matrix.trace ((V * Vᴴ) * (V * Vᴴ))).re := by
  simp only [realValue, cutPurityQuartic, MvPolynomial.eval₂_sum]
  apply Finset.sum_congr rfl
  intro s _
  let V := cutMatrix (e s) r i x
  let f (u v : Fin A × Fin B) :=
    (V u.1 u.2 * (starRingEnd ℂ) (V v.1 u.2)) * (V v.1 v.2 * (starRingEnd ℂ) (V u.1 v.2))
  have he : (∑ jk : Fin D × Fin D, (pairValue x (cutTraceTerm (e s) r i jk.1 jk.2)).re) =
      ∑ uv : (Fin A × Fin B) × (Fin A × Fin B), (f uv.1 uv.2).re := by
    symm
    exact Fintype.sum_equiv ((e s).prodCongr (e s)) _ _
      (fun uv => congrArg Complex.re (cutTraceTerm_value (e s) r i x uv.1 uv.2).symm)
  change (∑ jk : Fin D × Fin D, (pairValue x (cutTraceTerm (e s) r i jk.1 jk.2)).re) = _
  rw [he, trace_gram_square]
  simp only [Fintype.sum_prod_type, Complex.re_sum, f]
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_comm

#print axioms Vienna35.cutPurityQuartic_value
end
end Vienna35
