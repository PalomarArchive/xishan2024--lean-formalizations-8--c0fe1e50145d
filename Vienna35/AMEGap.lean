module
public import Vienna35.AMEQuartic
public import Vienna35.ManuscriptGap

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators

def heightBase (n d : ℕ) : ℕ :=
   4 * d^(n/2) * (16 * n.choose (n/2) * (d^n)^2 + 1 + n.choose (n/2) * (d^n+d^n))

def heightBound (n d : ℕ) : ℕ :=
   (heightBase n d) ^ ((3*(d^n+d^n)).choose (d^n+d^n-1))

theorem quartic_deficit_eq_witness {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    (x : Fin (d^n+d^n) → ℝ) :
    minDeficit ((d^(n/2) : ℕ) : ℤ) ((n.choose (n/2) : ℕ) : ℤ) (realValue x (amtQuartic n d)) =
      1 - witness (realToState x) := by
  rw [amtQuartic_value, minDeficit, witness]
  simp_rw [swapExpectation_eq_trace_sq, cutDensity]
  rw [Finset.sum_sub_distrib]
  simp [cutCount, localDim, Finset.card_powersetCard]
  have hc := cutCount_pos n
  have hh := localDim_gt_one hn hd
  simp only [cutCount, localDim] at hc hh
  field_simp
  ring

theorem exists_max_witness_gap {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) :
    ∃ v : Config n d → ℂ, IsUnitState v ∧
      (∀ w : Config n d → ℂ, IsUnitState w → witness w ≤ witness v) ∧
      ((¬ ∃ w : Config n d → ℂ, AME w) → witness v ≤ 1 - 1 / (heightBound n d : ℝ)) := by
  have hD : 0 < d^n := pow_pos (by omega) _
  obtain ⟨x,hx,hm⟩ := exists_perturbed_min (by omega : 0 < d^n+d^n) (amtQuartic n d) 0
  let v := realToState x
  have hv : IsUnitState v := (realToState_unit x).mpr hx
  have hH := localDim_gt_one hn hd
  have hC := cutCount_pos n
  refine ⟨v,hv,?_,?_⟩
  · intro w hw
    obtain ⟨y,rfl⟩ := realToState_surjective w
    have hmy := hm ((realToState_unit y).mp hw)
    simp only [perturbedQuartic_eval, zero_mul, add_zero] at hmy
    have hdif : minDeficit ((d^(n/2) : ℕ) : ℤ) ((n.choose (n/2) : ℕ) : ℤ)
        (realValue x (amtQuartic n d)) ≤ minDeficit ((d^(n/2) : ℕ) : ℤ)
        ((n.choose (n/2) : ℕ) : ℤ) (realValue y (amtQuartic n d)) := by
      unfold minDeficit
      apply div_le_div_of_nonneg_right _ (by simp [localDim] at hH; push_cast; linarith)
      apply sub_le_sub_right
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hmy (by positivity)
    rwa [quartic_deficit_eq_witness hn hd, quartic_deficit_eq_witness hn hd,
      sub_le_sub_iff_left] at hdif
  · intro hnone
    have hne : witness v ≠ 1 := fun h => hnone ⟨v, (witness_eq_one_iff hn hd hv).mp h⟩
    have hz₀ : 0 < 1 - witness v := sub_pos.mpr (lt_of_le_of_ne (witness_le_one hn hd hv) hne)
    have hz₁ : 1 - witness v ≤ 1 := sub_le_self _ (witness_nonneg hn hd hv)
    have hh : (1 : ℤ) < ((d^(n/2) : ℕ) : ℤ) := by
      exact_mod_cast (show (1 : ℝ) < ((d^(n/2) : ℕ) : ℝ) by simpa [localDim] using hH)
    have hc : (0 : ℤ) < ((n.choose (n/2) : ℕ) : ℤ) := by
      exact_mod_cast Nat.choose_pos (Nat.div_le_self n 2)
    have hgap := manuscript_positive_min_gap (by omega : 0 < d^n+d^n) _ (amtQuartic_homogeneous n d)
      _ _ hh hc _ (amtQuartic_height n d) hx hm
      ((quartic_deficit_eq_witness hn hd x).symm ▸ hz₀)
      ((quartic_deficit_eq_witness hn hd x).symm ▸ hz₁)
    rw [quartic_deficit_eq_witness hn hd] at hgap
    have H : determinantRowCap (d^n+d^n) ((d^(n/2) : ℕ) : ℤ) ((n.choose (n/2) : ℕ) : ℤ)
        (16 * cutCount n * ((d^n : ℕ) : ℝ)^2) = (heightBase n d : ℝ) := by
      simp [determinantRowCap, heightBase, cutCount]
      <;> ring
    rw [H, ← Nat.cast_pow] at hgap
    dsimp [heightBound, v]
    linarith only [hgap]

#print axioms Vienna35.exists_max_witness_gap
end
end Vienna35
