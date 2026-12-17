module

public import Vienna35.Swap
public import Mathlib.Tactic

@[expose] public section

namespace Vienna35
open scoped BigOperators Matrix
open Matrix

variable {A : Type*} [Fintype A]

/-- Squared Frobenius norm, as a real finite sum. -/
noncomputable def frobeniusSq (Q : Matrix A A ℂ) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (Q i j)

theorem frobeniusSq_nonneg (Q : Matrix A A ℂ) : 0 ≤ frobeniusSq Q :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem frobeniusSq_eq_zero_iff (Q : Matrix A A ℂ) : frobeniusSq Q = 0 ↔ Q = 0 := by
  constructor
  · intro h
    unfold frobeniusSq at h
    ext i j
    have hi := Finset.sum_eq_zero_iff_of_nonneg
      (f := fun i => ∑ j, Complex.normSq (Q i j))
      (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _) |>.mp h i (Finset.mem_univ _)
    have hj := Finset.sum_eq_zero_iff_of_nonneg
      (f := fun j => Complex.normSq (Q i j))
      (fun j _ => Complex.normSq_nonneg _) |>.mp hi j (Finset.mem_univ _)
    exact Complex.normSq_eq_zero.mp hj
  · rintro rfl
    simp [frobeniusSq]

theorem trace_conj_mul (Q : Matrix A A ℂ) :
    Matrix.trace (Qᴴ * Q) = (frobeniusSq Q : ℂ) := by
  unfold frobeniusSq
  push_cast
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  change (∑ i : A, ∑ j : A, (starRingEnd ℂ) (Q j i) * Q j i) = _
  simp only [← Complex.normSq_eq_conj_mul_self]
  exact Finset.sum_comm

/-- Purity deficit from I/d is the squared Frobenius distance to I/d.
No eigenbasis or spectral theorem is needed for the lower bound. -/
theorem purity_deficit (R : Matrix A A ℂ) [Nonempty A] [DecidableEq A] (hR : Rᴴ = R)
    (ht : Matrix.trace R = 1) :
    Matrix.trace (R * R) =
      (frobeniusSq (R - ((Fintype.card A : ℂ)⁻¹ : ℂ) • (1 : Matrix A A ℂ)) : ℂ) +
        ((Fintype.card A : ℂ)⁻¹ : ℂ) := by
  let d : ℂ := (Fintype.card A : ℂ)
  let c : ℂ := d⁻¹
  have hd : d ≠ 0 := by
    dsimp [d]
    exact_mod_cast (Fintype.card_pos (α := A)).ne'
  let Q := R - c • (1 : Matrix A A ℂ)
  rw [← trace_conj_mul Q]
  have hstar : star c = c := by
    dsimp [c, d]
    change (starRingEnd ℂ) ((Fintype.card A : ℂ)⁻¹) = _
    simp only [map_inv₀, map_natCast]
  have hQ : Qᴴ = Q := by
    dsimp [Q]
    rw [Matrix.conjTranspose_sub, hR, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hstar]
  rw [hQ]
  change Matrix.trace (R * R) = Matrix.trace ((R - c • 1) * (R - c • 1)) + c
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, Matrix.trace_smul,
    Matrix.trace_sub, ht, Matrix.trace_one, smul_eq_mul]
  change Matrix.trace (R * R) = Matrix.trace (R * R) - c * 1 - (c * 1 - c * (c * d)) + c
  have hcd : c * d = 1 := inv_mul_cancel₀ hd
  rw [hcd]
  ring

theorem purity_lower (R : Matrix A A ℂ) [Nonempty A] [DecidableEq A] (hR : Rᴴ = R)
    (ht : Matrix.trace R = 1) :
    (Fintype.card A : ℝ)⁻¹ ≤ (Matrix.trace (R * R)).re := by
  rw [purity_deficit R hR ht, Complex.add_re, Complex.ofReal_re,
    ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
  exact le_add_of_nonneg_left (frobeniusSq_nonneg _)

theorem purity_eq_min_iff (R : Matrix A A ℂ) [Nonempty A] [DecidableEq A] (hR : Rᴴ = R)
    (ht : Matrix.trace R = 1) :
    Matrix.trace (R * R) = (Fintype.card A : ℂ)⁻¹ ↔
      R = (Fintype.card A : ℂ)⁻¹ • (1 : Matrix A A ℂ) := by
  rw [purity_deficit R hR ht, add_eq_right, Complex.ofReal_eq_zero,
    frobeniusSq_eq_zero_iff, sub_eq_zero]

end Vienna35

#print axioms Vienna35.purity_deficit
#print axioms Vienna35.purity_lower
#print axioms Vienna35.purity_eq_min_iff
