module
public import Vienna35.ThirteenPhysicalCancel

@[expose] public section
namespace Vienna35.Thirteen
noncomputable section
open scoped BigOperators Classical

theorem chart_weighted_cut {J X Y : Type} [Fintype J] [Fintype Y] {d : ℕ}
    (S : Finset (Fin 13)) (R : LocalConfig d S ≃ X)
    (u : J → Config 13 d → ℂ) (v : J → X × Y → ℂ) (w : J → ℝ)
    (hp : ∀ j, 0 ≤ w j)
    (x y : LocalConfig d S)
    (htrace : ∀ j, cutCross (u j) (u j) S x y = crossReduction (v j) (v j) (R x) (R y))
    (c : ℂ)
    (hweight : (∑ j, Complex.ofReal (w j) * crossReduction (v j) (v j) (R x) (R y)) =
      if R x = R y then c else 0) :
    (∑ j, sqrtMass (w j) * star (sqrtMass (w j)) * cutCross (u j) (u j) S x y) =
      if x = y then c else 0 := by
  have he : ∀ j, sqrtMass (w j) * star (sqrtMass (w j)) * cutCross (u j) (u j) S x y =
      Complex.ofReal (w j) * crossReduction (v j) (v j) (R x) (R y) := by
    intro j
    rw [sqrtMass_sq _ (hp j),htrace j]
  simpa only [R.injective.eq_iff] using
    (Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => he j).trans hweight

theorem binary_ternary_cut_scalar (A : List (Fin 13)) :
    ((mixture6B A).norm * star (mixture6B A).norm * ↑(Fintype.card (Fin 7 → ZMod 2))) *
    ((mixture6T A).norm * star (mixture6T A).norm * ↑(Fintype.card (Fin 7 → ZMod 3))) =
    (↑(6^6 : ℕ) : ℂ)⁻¹ := by
  simp only [mixture6B,mixture6T,singleCutState,Fintype.card_pi_const,ZMod.card]
  rw [graphNormal_cut_value 2 13 6 7 (by decide) rfl,graphNormal_cut_value 3 13 6 7 (by decide) rfl]
  rw [mul_comm,← mul_inv_rev,← Nat.cast_mul,← mul_pow]
  rfl

theorem paired_ternary_cut_scalar (A : List (Fin 13)) :
    ((mixture12B A).norm * star (mixture12B A).norm * ↑(Fintype.card (Fin 14 → ZMod 2))) *
    ((mixture12T A).norm * star (mixture12T A).norm * ↑(Fintype.card (Fin 7 → ZMod 3))) =
    (↑(12^6 : ℕ) : ℂ)⁻¹ := by
  simp only [mixture12B,mixture12T,pairCutState,singleCutState,Fintype.card_pi_const,ZMod.card]
  rw [graphNormal_cut_value 2 26 12 14 (by decide) rfl,graphNormal_cut_value 3 13 6 7 (by decide) rfl]
  rw [mul_comm,← mul_inv_rev,← Nat.cast_mul,show (2:ℕ)^12 = 4^6 by decide,← mul_pow]
  rfl

end
end Vienna35.Thirteen
