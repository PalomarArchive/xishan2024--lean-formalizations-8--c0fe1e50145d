module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section
namespace Vienna35

/-- The manuscript's moment order, here expressed using positive integer D and L. -/
def cutoffOrder (D L : ℕ) : ℕ := (4 * D * L)^2

/-- Explicit separation of a deficient moment from one at the manuscript's cutoff.
The premise on g is the gap supplied by the determinant construction. -/
theorem cutoff_moment_lt_one {D L : ℕ} (hD : 0 < D) (hL : 0 < L)
    {g : ℝ} (hg0 : 0 ≤ g) (hg : g ≤ 1 - 1 / (L : ℝ)) :
    ((D : ℝ) + 2 * (cutoffOrder D L : ℝ)) ^ D * g ^ cutoffOrder D L < 1 := by
  let r := cutoffOrder D L
  let a : ℝ := 4 * (D : ℝ) * (L : ℝ)
  have hD' : 1 ≤ (D : ℝ) := by exact_mod_cast hD
  have hL' : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have haD : (D : ℝ) ≤ a := by
    dsimp [a]
    nlinarith [mul_nonneg (show 0 ≤ (D : ℝ) by linarith) (show 0 ≤ (L : ℝ) - 1 by linarith)]
  have ha : 1 ≤ a := hD'.trans haD
  have hr : (r : ℝ) = a ^ 2 := by
    dsimp [r, cutoffOrder, a]
    push_cast
    rfl
  have hdr : (D : ℝ) ≤ (r : ℝ) := by
    rw [hr]
    nlinarith [mul_nonneg (show 0 ≤ a by linarith) (show 0 ≤ a - 1 by linarith)]
  have hx : 0 < (D : ℝ) + 2 * (r : ℝ) := by positivity
  have hb : 0 < 2 * a := by linarith
  have hlog : Real.log ((D : ℝ) + 2 * (r : ℝ)) < 4 * a := by
    calc
      Real.log ((D : ℝ) + 2 * (r : ℝ)) ≤ Real.log ((2 * a)^2) :=
        Real.log_le_log hx (by rw [hr] at *; nlinarith [sq_nonneg a])
      _ = 2 * Real.log (2 * a) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * (2 * a - 1) := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hb) (by norm_num)
      _ < 4 * a := by linarith
  have hexponent : (D : ℝ) * Real.log ((D : ℝ) + 2 * (r : ℝ)) < (r : ℝ) / (L : ℝ) := by
    calc
      _ < (D : ℝ) * (4 * a) := mul_lt_mul_of_pos_left hlog (by positivity)
      _ = _ := by rw [hr]; dsimp [a]; field_simp
  have hpow : g ^ r ≤ Real.exp (-(r : ℝ) / (L : ℝ)) := by
    have hge : g ≤ Real.exp (-1 / (L : ℝ)) := by
      apply hg.trans
      simpa only [neg_div, add_comm, sub_eq_add_neg] using Real.add_one_le_exp (-1 / (L : ℝ))
    calc
      g ^ r ≤ Real.exp (-1 / (L : ℝ)) ^ r := pow_le_pow_left₀ hg0 hge _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  change ((D : ℝ) + 2 * (r : ℝ)) ^ D * g ^ r < 1
  calc
    _ ≤ ((D : ℝ) + 2 * (r : ℝ)) ^ D * Real.exp (-(r : ℝ) / (L : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = Real.exp ((D : ℝ) * Real.log ((D : ℝ) + 2 * (r : ℝ)) - (r : ℝ) / (L : ℝ)) := by
      nth_rw 1 [← Real.exp_log hx]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    _ < 1 := Real.exp_lt_one_iff.mpr (sub_neg.mpr hexponent)

end Vienna35

#print axioms Vienna35.cutoff_moment_lt_one
