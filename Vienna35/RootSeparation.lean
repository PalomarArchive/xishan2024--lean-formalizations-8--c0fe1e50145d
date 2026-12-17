module
public import Vienna35.Cutoff

@[expose] public section
namespace Vienna35
open scoped BigOperators

/-- A nonzero constant coefficient of an integer polynomial forces every
root in (0,1] to be separated from zero by the reciprocal coefficient bound.
Use the coefficients after factoring out the largest power of the variable. -/
theorem positive_root_separation (n : ℕ) (a : Fin (n+1) → ℤ) (z L : ℝ)
    (hz : 0 < z) (hz₁ : z ≤ 1) (ha : a 0 ≠ 0)
    (hroot : (∑ i, (a i : ℝ) * z ^ i.val) = 0)
    (hL : (∑ i, |(a i : ℝ)|) ≤ L) :
    1 / L ≤ z := by
  have ha₁ : (1 : ℝ) ≤ |(a 0 : ℝ)| := by
    exact_mod_cast Int.one_le_abs ha
  have hpow (k : ℕ) : z ^ (k+1) ≤ z := by
    rw [pow_succ]
    exact mul_le_of_le_one_left hz.le (pow_le_one₀ hz.le hz₁)
  rw [Fin.sum_univ_succ] at hroot hL
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ] at hroot
  have heq : (a 0 : ℝ) = -(∑ i : Fin n, (a i.succ : ℝ) * z ^ (i.val + 1)) := by
    linarith
  have habs : |(a 0 : ℝ)| ≤ (∑ i : Fin n, |(a i.succ : ℝ)|) * z := by
    rw [heq, abs_neg, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul, abs_of_nonneg (pow_nonneg hz.le _)]
    exact mul_le_mul_of_nonneg_left (hpow _) (abs_nonneg _)
  have hnonneg : 0 ≤ ∑ i : Fin n, |(a i.succ : ℝ)| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have htail : (∑ i : Fin n, |(a i.succ : ℝ)|) ≤ L := by
    linarith [abs_nonneg (a 0 : ℝ)]
  have hLpos : 0 < L := by linarith
  exact (div_le_iff₀ hLpos).mpr
    ((ha₁.trans habs).trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right htail hz.le))

#print axioms Vienna35.positive_root_separation
end Vienna35
