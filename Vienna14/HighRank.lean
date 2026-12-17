module
public import Vienna14.Descent
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
namespace Vienna14
open Matrix
open scoped BigOperators Matrix

/-- Zero padding makes the diagonal and two off-diagonal directions a
rectangular finite index type. Only its nonzero entries are used as directions. -/
noncomputable def concreteDirection {r : ℕ} (t : Fin r × Fin r × Bool) : Square r :=
  let a := t.1
  let b := t.2.1
  let A : Square r := Matrix.single a b 1
  let B : Square r := Matrix.single b a 1
  let c : ℂ := ↑((Real.sqrt 2)⁻¹)
  if a < b then
    if t.2.2 then c • (A + B) else c • (Complex.I • (B - A))
  else if a = b ∧ t.2.2 = true then A else 0

theorem concreteDirection_hermitian {r : ℕ} (t : Fin r × Fin r × Bool) :
    (concreteDirection t)ᴴ = concreteDirection t := by
  rcases t with ⟨a, b, e⟩
  have hR : ∀ x y : Fin r, (Matrix.single x y (1 : ℂ))ᴴ = Matrix.single y x 1 :=
    fun x y => by simp [Matrix.conjTranspose_single]
  by_cases h : a < b
  · cases e
    · simp only [concreteDirection, h, ite_true, Bool.false_eq_true, ite_false,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, hR]
      change (starRingEnd ℂ) (↑((Real.sqrt 2)⁻¹) : ℂ) •
        ((starRingEnd ℂ) Complex.I • (Matrix.single a b 1 - Matrix.single b a 1)) = _
      simp only [Complex.conj_ofReal, Complex.conj_I, neg_smul]
      rw [← smul_neg, neg_sub]
    · simp only [concreteDirection, h, ite_true, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_add, hR]
      change (starRingEnd ℂ) (↑((Real.sqrt 2)⁻¹) : ℂ) •
        (Matrix.single b a 1 + Matrix.single a b 1) = _
      rw [Complex.conj_ofReal, add_comm]
  · by_cases he : a = b
    · subst b
      cases e <;> simp [concreteDirection, hR]
    · simp [concreteDirection, h, he]

private theorem descent_scale_sandwich {r : ℕ} (Z M : Square r) :
    let c : ℂ := ↑((Real.sqrt 2)⁻¹)
    (c • M) * Z * (c • M) = (2 : ℂ)⁻¹ • (M * Z * M) := by
  dsimp only
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul]
  have hc : ((↑((Real.sqrt 2)⁻¹) : ℂ) * ↑((Real.sqrt 2)⁻¹)) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num),
      Complex.ofReal_inv, Complex.ofReal_ofNat]
  rw [hc]

theorem concreteDirection_twirl {r : ℕ} (Z : Square r) :
    (∑ i : Fin r × Fin r × Bool, concreteDirection i * Z * concreteDirection i) =
      Z.trace • (1 : Square r) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  rw [← hermitian_basis_twirl Z]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : a < b
  · simp only [concreteDirection, h, ite_true, Bool.false_eq_true, ite_false]
    rw [descent_scale_sandwich, descent_scale_sandwich, ← smul_add]
  · by_cases he : a = b
    · subst b
      simp [concreteDirection]
    · simp [concreteDirection, h, he]



private theorem descent_gram_trace {p r : ℕ} (L : Frame p r) :
    (Lᴴ * L).trace = (↑(∑ i : Fin r, ∑ j : Fin p, Complex.normSq (L j i)) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]
  exact Complex.mul_conj (L j i)

private theorem descent_gram_trace_pos {p r : ℕ} (L : Frame p r) (hL : L ≠ 0) :
    0 < (∑ i : Fin r, ∑ j : Fin p, Complex.normSq (L j i)) := by
  have he : ∃ i j, L j i ≠ 0 := by
    by_contra! h
    apply hL
    ext j i
    exact h i j
  obtain ⟨i,j,hij⟩ := he
  exact Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨j,
      Finset.mem_univ _, lt_of_le_of_ne (Complex.normSq_nonneg _) (fun h => hij
        (Complex.normSq_eq_zero.mp h.symm))⟩⟩

/-- The algebraic second variation of the manuscript's compression objective. -/
noncomputable def compressionQuadratic {p k m : ℕ}
    (R : Fin m → Frame p k) (T : Fin m → Square k) (D : Fin m → Square p)
    (S : Square k) (Y : Frame p k) : ℝ :=
  (∑ j, let B := (R j)ᴴ * Y + Yᴴ * R j
        let tB := B - (B.trace / (k : ℂ)) • (1 : Square k)
        ∑ a, ∑ b, Complex.normSq (tB a b)) +
    2 * (∑ j, (T j * (Yᴴ * D j * Y)).trace).re -
    2 * (S * (Yᴴ * Y)).trace.re

/-- The manuscript's basis directions give a strictly negative sum when L
is nonzero and S has positive trace. Hence q cannot be nonnegative in every
direction. The existence of L and the Hessian identification are separate. -/
theorem high_rank_negative_direction {p k r m : ℕ}
    (L : Frame p r) (J : Frame k r) (R : Fin m → Frame p k)
    (T : Fin m → Square k) (D : Fin m → Square p) (S : Square k)
    (α : Fin m → ℝ) (hL : L ≠ 0)
    (hR : ∀ j, (R j)ᴴ * L = (α j : ℂ) • J)
    (hT : ∀ j, (Jᴴ * T j * J).trace = 0)
    (hS : S * (J * Jᴴ) = S) (hp : 0 < S.trace.re) :
    ∃ Y, compressionQuadratic R T D S Y < 0 := by
  classical
  let F : Fin r × Fin r × Bool → Square r := concreteDirection
  let Y : Fin r × Fin r × Bool → Frame p k := fun i => descentDirection L J (F i)
  have hb (i : Fin r × Fin r × Bool) (j : Fin m) :
      (R j)ᴴ * Y i + (Y i)ᴴ * R j = 0 :=
    descentDirection_first_zero L J _ (concreteDirection_hermitian i) _ _ (hR j)
  have hm : (∑ i, ∑ j, (T j * ((Y i)ᴴ * D j * Y i)).trace) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => descent_middle_sum L J (T j) (D j) F
      concreteDirection_hermitian concreteDirection_twirl (hT j)
  have hg : (∑ i, (Y i)ᴴ * Y i) = (Lᴴ * L).trace • (J * Jᴴ) :=
    descent_gram_sum L J F concreteDirection_hermitian concreteDirection_twirl
  have hs : (∑ i, (S * ((Y i)ᴴ * Y i)).trace) =
      (Lᴴ * L).trace * S.trace := by
    rw [← Matrix.trace_sum, ← Matrix.mul_sum, hg, Matrix.mul_smul, hS,
      Matrix.trace_smul, smul_eq_mul]
  have hq : (∑ i, compressionQuadratic R T D S (Y i)) =
      -(2 * ((Lᴴ * L).trace * S.trace).re) := by
    simp only [compressionQuadratic, hb, Matrix.trace_zero, zero_div, zero_smul, sub_zero]
    simp only [Matrix.zero_apply, map_zero, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hm' := congrArg Complex.reLm hm
    have hs' := congrArg Complex.reLm hs
    rw [map_sum] at hm' hs'
    change (∑ i, (∑ j, (T j * ((Y i)ᴴ * D j * Y i)).trace).re) = 0 at hm'
    change (∑ i, (S * ((Y i)ᴴ * Y i)).trace.re) = ((Lᴴ * L).trace * S.trace).re at hs'
    rw [hm', hs', mul_zero, zero_sub]
  by_contra! h
  have hn : 0 ≤ ∑ i, compressionQuadratic R T D S (Y i) :=
    Finset.sum_nonneg fun i _ => h (Y i)
  rw [hq, descent_gram_trace, Complex.mul_re] at hn
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hn
  linarith [mul_pos (descent_gram_trace_pos L hL) hp]


end Vienna14
#print axioms Vienna14.concreteDirection_hermitian
#print axioms Vienna14.concreteDirection_twirl
#print axioms Vienna14.high_rank_negative_direction

