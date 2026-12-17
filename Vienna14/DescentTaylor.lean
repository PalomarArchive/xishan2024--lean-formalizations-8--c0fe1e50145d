module
public import Vienna14.DescentAlgebraic

@[expose] public section
namespace Vienna14
open scoped BigOperators Matrix

/-- A real function with quadratic remainder o(t²) at a local minimum has
zero linear coefficient and a nonnegative quadratic coefficient. -/
theorem variation_signs_of_quadratic_remainder (f : ℝ → ℝ) (a b : ℝ)
    (hmin : ∃ δ > 0, ∀ t, |t| < δ → f 0 ≤ f t)
    (hrem : ∀ e > 0, ∃ δ > 0, ∀ t, |t| < δ →
      |f t - f 0 - a*t - b*t^2| ≤ e*t^2) :
    a = 0 ∧ 0 ≤ b := by
  obtain ⟨δ₀,hδ₀,h₀⟩ := hmin
  have hab : ∀ e > 0, ∃ δ > 0, ∀ t, |t| < δ → 0 ≤ a*t + (b+e)*t^2 := by
    intro e he
    obtain ⟨δ₁,hδ₁,h₁⟩ := hrem e he
    refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, ?_⟩
    intro t ht
    have ha := (abs_le.mp (h₁ t (ht.trans_le (min_le_right _ _)))).2
    have hb := h₀ t (ht.trans_le (min_le_left _ _))
    nlinarith
  have ha0 : a = 0 := by
    obtain ⟨δ,hδ,hδ'⟩ := hab 1 one_pos
    by_contra ha
    let q : ℝ := |b+1|+1
    have hq : 0 < q := by dsimp [q]; positivity
    let s : ℝ := min (δ/2) (|a| / (2*q))
    have hs : 0 < s := lt_min (by positivity)
      (div_pos (abs_pos.mpr ha) (by positivity))
    have hsδ : s < δ := (min_le_left _ _).trans_lt (by linarith)
    have hsQ : s * q ≤ |a|/2 := by
      have hh := (le_div_iff₀ (show 0 < 2*q by positivity)).mp (min_le_right (δ/2) (|a|/(2*q)))
      change s * (2*q) ≤ |a| at hh
      linarith
    have hsB : (b+1)*s ≤ |a|/2 := by
      have hb : b+1 ≤ q := (le_abs_self _).trans (by dsimp [q]; linarith)
      have hh := mul_le_mul_of_nonneg_right hb hs.le
      nlinarith
    have hneg : (b+1)*s < |a| := hsB.trans_lt (by linarith [abs_pos.mpr ha])
    rcases lt_or_gt_of_ne ha with hlt | hgt
    · have hns := hδ' s (by rwa [abs_of_pos hs])
      rw [abs_of_neg hlt] at hneg
      have hn : s * (a + (b+1)*s) < 0 := mul_neg_of_pos_of_neg hs (by linarith)
      nlinarith
    · have hns := hδ' (-s) (by rwa [abs_neg, abs_of_pos hs])
      rw [abs_of_pos hgt] at hneg
      have hn : s * (-a + (b+1)*s) < 0 := mul_neg_of_pos_of_neg hs (by linarith)
      nlinarith
  refine ⟨ha0, ?_⟩
  by_contra! hb
  obtain ⟨δ,hδ,hh⟩ := hab (-b/2) (by linarith)
  have he := hh (δ/2) (by rw [abs_of_pos (by positivity)]; linarith)
  rw [ha0, zero_mul, zero_add] at he
  have hn := mul_neg_of_neg_of_pos (show b + -b/2 < 0 by linarith)
    (show 0 < (δ/2)^2 by positivity)
  linarith

/-- The manuscript's first-variation coefficient in an arbitrary normal
direction, before imposing stationarity. -/
noncomputable def compressionLinear {p k m : ℕ}
    (R : Fin m → Frame p k) (T : Fin m → Square k) (Y : Frame p k) : ℝ :=
  4 * (Yᴴ * (∑ j, R j * T j)).trace.re

theorem first_variation_stationary {p k m : ℕ}
    (R : Fin m → Frame p k) (T : Fin m → Square k)
    (h : ∀ Y, compressionLinear R T Y = 0) :
    ∑ j, R j * T j = 0 := by
  by_contra hn
  let M := ∑ j, R j * T j
  have hp : 0 < (Mᴴ * M).trace.re := trace_conjTranspose_self_pos M hn
  have he : 4 * (Mᴴ * M).trace.re = 0 := h M
  linarith

/-- Given the local-minimum paths and the manuscript's Taylor expansion,
the two necessary variation conditions and the descent are now assembled. -/
theorem compression_residual_zero_of_local_paths {p m k : ℕ}
    (R : Fin m → Frame p k) (T : Fin m → Square k) (D : Fin m → Square p)
    (hk : 0 < k) (hT : ∀ j, (T j)ᴴ = T j) (htr : ∀ j, (T j).trace = 0)
    (hbound : let h := m*k-p; let b := min h k; b*(2*h-b) ≤ m)
    (hpaths : ∀ Y : Frame p k, ∃ f : ℝ → ℝ,
      (∃ δ > 0, ∀ t, |t| < δ → f 0 ≤ f t) ∧
      ∀ e > 0, ∃ δ > 0, ∀ t, |t| < δ →
        |f t - f 0 - compressionLinear R T Y * t -
          compressionQuadratic R T D (∑ j, T j * T j) Y * t^2| ≤ e*t^2) :
    ∀ j, T j = 0 := by
  have hs (Y : Frame p k) : compressionLinear R T Y = 0 ∧
      0 ≤ compressionQuadratic R T D (∑ j, T j * T j) Y := by
    obtain ⟨f,hmin,hrem⟩ := hpaths Y
    exact variation_signs_of_quadratic_remainder f _ _ hmin hrem
  exact compression_residual_zero_of_variation R T D hk hT htr
    (first_variation_stationary R T (fun Y => (hs Y).1))
    (fun Y => (hs Y).2) hbound

end Vienna14
#print axioms Vienna14.variation_signs_of_quadratic_remainder
#print axioms Vienna14.compression_residual_zero_of_local_paths

