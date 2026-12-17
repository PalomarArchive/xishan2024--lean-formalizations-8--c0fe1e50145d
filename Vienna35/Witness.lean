module

public import Vienna35.AME
public import Vienna35.Upper

@[expose] public section

namespace Vienna35
open scoped BigOperators

abbrev halfCuts (n : ℕ) := (Finset.univ : Finset (Fin n)).powersetCard (n / 2)

noncomputable def localDim (n d : ℕ) : ℝ := (d : ℝ) ^ (n / 2)
noncomputable def cutCount (n : ℕ) : ℝ := (Nat.choose n (n / 2) : ℝ)

/-- The normalized sum of the manuscript's two-copy witnesses. -/
noncomputable def witness {n d : ℕ} (v : Config n d → ℂ) : ℝ :=
  localDim n d / (cutCount n * (localDim n d - 1)) *
    ∑ S ∈ halfCuts n, (1 - (swapExpectation (v ∘ (cutEquiv S).symm)).re)

theorem localDim_gt_one {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) : 1 < localDim n d := by
  unfold localDim
  have hd' : (1 : ℝ) < d := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hd)
  exact one_lt_pow₀ hd' (by omega)

theorem cutCount_pos (n : ℕ) : 0 < cutCount n := by
  unfold cutCount
  exact_mod_cast Nat.choose_pos (Nat.div_le_self n 2)

theorem cutDistance_eq_re_swap {n d : ℕ} (hd : 0 < d) {v : Config n d → ℂ}
    (hv : IsUnitState v) {S : Finset (Fin n)} (hS : S ∈ halfCuts n) :
    cutDistance v S = (swapExpectation (v ∘ (cutEquiv S).symm)).re - (localDim n d)⁻¹ := by
  have h := congrArg Complex.re (cutDistance_eq_swap_deficit hd hv S)
  have hcard := (Finset.mem_powersetCard.mp hS).2
  simp only [Complex.ofReal_re, Complex.sub_re] at h
  rw [hcard, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re] at h
  simpa only [localDim, Nat.cast_pow] using h

theorem witness_eq_one_sub_deficit {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    {v : Config n d → ℂ} (hv : IsUnitState v) :
    witness v =
      1 - localDim n d / (cutCount n * (localDim n d - 1)) * totalDeficit v := by
  let h := localDim n d
  let C := cutCount n
  have hh : 1 < h := localDim_gt_one hn hd
  have hh0 : h ≠ 0 := by linarith
  have hh1 : h - 1 ≠ 0 := by linarith
  have hC : C ≠ 0 := (cutCount_pos n).ne'
  change h / (C * (h - 1)) * (∑ S ∈ halfCuts n, (1 - _)) = _
  have hsum :
      (∑ S ∈ halfCuts n, (1 - (swapExpectation (v ∘ (cutEquiv S).symm)).re)) =
        ∑ S ∈ halfCuts n, (1 - h⁻¹ - cutDistance v S) := by
    apply Finset.sum_congr rfl
    intro S hS
    rw [cutDistance_eq_re_swap (by omega) hv hS]
    change 1 - _ = 1 - h⁻¹ - (_ - h⁻¹)
    ring
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]
  change h / (C * (h - 1)) * (C * (1 - h⁻¹) - totalDeficit v) =
    1 - h / (C * (h - 1)) * totalDeficit v
  field_simp

theorem witness_nonneg {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    {v : Config n d → ℂ} (hv : IsUnitState v) : 0 ≤ witness v := by
  have hh := localDim_gt_one hn hd
  have hC := cutCount_pos n
  unfold witness
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro S _
  apply sub_nonneg.mpr
  apply swapExpectation_re_le_one
  change ∑ x, Complex.normSq (v ((cutEquiv S).symm x)) = 1
  rw [Equiv.sum_comp (cutEquiv S).symm (fun x => Complex.normSq (v x))]
  exact hv

theorem witness_le_one {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    {v : Config n d → ℂ} (hv : IsUnitState v) : witness v ≤ 1 := by
  rw [witness_eq_one_sub_deficit hn hd hv]
  apply sub_le_self
  have hh := localDim_gt_one hn hd
  have hC := cutCount_pos n
  exact mul_nonneg (by positivity) (totalDeficit_nonneg v)

theorem witness_eq_one_iff {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    {v : Config n d → ℂ} (hv : IsUnitState v) : witness v = 1 ↔ AME v := by
  rw [witness_eq_one_sub_deficit hn hd hv, sub_eq_self, ame_iff_totalDeficit_zero, and_iff_right hv,
    mul_eq_zero]
  have hh := localDim_gt_one hn hd
  have hC := cutCount_pos n
  have hp : 0 < localDim n d / (cutCount n * (localDim n d - 1)) := by positivity
  simp only [hp.ne', false_or]

end Vienna35

#print axioms Vienna35.witness_eq_one_iff
#print axioms Vienna35.witness_nonneg
#print axioms Vienna35.witness_le_one

