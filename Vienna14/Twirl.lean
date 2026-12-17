module
public import Vienna14.Hermitian
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Tactic.NoncommRing

@[expose] public section
namespace Vienna14
open scoped BigOperators Matrix

/-- The two Hermitian off-diagonal directions together cancel the terms with
the same matrix unit on both sides. The factor 1/2 accounts for normalization. -/
theorem hermitian_pair_sandwich {r : ℕ} (Z A B : Square r) :
    (2 : ℂ)⁻¹ • ((A + B) * Z * (A + B) +
      (Complex.I • (B - A)) * Z * (Complex.I • (B - A))) =
      A * Z * B + B * Z * A := by
  have hI : (Complex.I • (B - A)) * Z * (Complex.I • (B - A)) =
      -((B - A) * Z * (B - A)) := by
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.I_mul_I, neg_one_smul]
  rw [hI]
  have h : (A + B) * Z * (A + B) + -((B - A) * Z * (B - A)) =
      (A * Z * B + B * Z * A) + (A * Z * B + B * Z * A) := by
    noncomm_ring
  rw [h, ← two_smul ℂ, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

/-- Matrix-unit form of the trace twirl. -/
theorem matrix_unit_twirl {r : ℕ} (Z : Square r) :
    (∑ a : Fin r, ∑ b : Fin r,
      Matrix.single a b (1 : ℂ) * Z * Matrix.single b a 1) =
      Z.trace • (1 : Square r) := by
  classical
  simp only [Matrix.single_mul_mul_single, one_mul, mul_one]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.single, Matrix.one_apply, Matrix.trace, Matrix.diag]
  by_cases h : i = j
  · subst j
    simp
  · have hzero (a : Fin r) : ¬(a = i ∧ a = j) := fun hx => h (hx.1.symm.trans hx.2)
    simp [h, hzero]

private theorem triangular_sum {r : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin r → Fin r → M) :
    (∑ a : Fin r, ∑ b : Fin r, if a < b then f a b + f b a
        else if a = b then f a b else 0) = ∑ a, ∑ b, f a b := by
  have hswap : (∑ a : Fin r, ∑ b : Fin r, if a < b then f b a else 0) =
      ∑ a : Fin r, ∑ b : Fin r, if b < a then f a b else 0 := Finset.sum_comm
  calc
    _ = ∑ a : Fin r, ∑ b : Fin r,
        ((if a ≤ b then f a b else 0) + (if a < b then f b a else 0)) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rcases lt_trichotomy a b with hab | rfl | hba
      · simp [hab, hab.le]
      · simp
      · simp [hba.not_ge, hba.not_gt, hba.ne.symm]
    _ = (∑ a : Fin r, ∑ b : Fin r, if a ≤ b then f a b else 0) +
        ∑ a : Fin r, ∑ b : Fin r, if b < a then f a b else 0 := by
      simp only [Finset.sum_add_distrib, hswap]
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      simp_rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rcases le_or_gt a b with h | h
      · simp [h, not_lt_of_ge h]
      · simp [h, not_le_of_gt h]

/-- Trace twirl in the diagonal plus paired real/imaginary Hermitian basis.
The half prefactor places the two off-diagonal directions at unit norm. -/
theorem hermitian_basis_twirl {r : ℕ} (Z : Square r) :
    (∑ a : Fin r, ∑ b : Fin r,
      let A := Matrix.single a b (1 : ℂ)
      let B := Matrix.single b a (1 : ℂ)
      if a < b then (2 : ℂ)⁻¹ • ((A + B) * Z * (A + B) +
        (Complex.I • (B - A)) * Z * (Complex.I • (B - A)))
      else if a = b then A * Z * B else 0) = Z.trace • (1 : Square r) := by
  simp only [hermitian_pair_sandwich]
  rw [triangular_sum]
  exact matrix_unit_twirl Z

end Vienna14
#print axioms Vienna14.hermitian_pair_sandwich
#print axioms Vienna14.matrix_unit_twirl
#print axioms Vienna14.hermitian_basis_twirl
