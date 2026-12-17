module
public import Vienna35.OddLabelCompression
public import Vienna35.GraphCharacterCut

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical

theorem record_weighted_indicator_expectation {C L : Type} [Fintype L]
    {V : C → Type} [∀ c, Fintype (V c)] (r : L → ∀ c, V c)
    (p : L → ℝ) (c : C) (g : V c → ℂ) :
    (∑ l, (p l : ℂ) * g (r l c)) = ∑ v, (recordWeight r p c v : ℂ) * g v := by
  symm
  unfold recordWeight
  simp only [Complex.ofReal_sum, apply_ite, Complex.ofReal_zero, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  simp

theorem zero_branch_phase_of_uniform_record {C L : Type} [Fintype L] {V : C → Type}
    [∀ c, Fintype (V c)] (r : L → ∀ c, V c) (p : L → ℝ) (c : C)
    (h : ∀ v, recordWeight r p c v = (Fintype.card (V c) : ℝ)⁻¹)
    (g : V c → ℂ) (hs : ∑ v, g v = 0) :
    (∑ l, (p l : ℂ) * g (r l c)) = 0 := by
  rw [record_weighted_indicator_expectation]
  simp_rw [h]
  rw [← Finset.mul_sum, hs, mul_zero]

#print axioms Vienna35.zero_branch_phase_of_uniform_record
end
end Vienna35
