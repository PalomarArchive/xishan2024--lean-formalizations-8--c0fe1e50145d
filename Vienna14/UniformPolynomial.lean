module
public import Vienna14.DecisionSeparation

@[expose] public section
noncomputable section
namespace Vienna14
open scoped BigOperators

/-- A family of polynomials with uniformly bounded lower coefficients and
leading coefficient bounded away from zero is uniformly nonzero on a positive tail. -/
theorem uniform_eventually_nonzero_polynomial {α : Type*} (D : Set α) (n : ℕ)
    (c : α → ℕ → ℝ) (δ K : ℝ) (hδ : 0 < δ) (hK : 0 ≤ K)
    (hlead : ∀ s ∈ D, δ ≤ |c s n|)
    (hlow : ∀ s ∈ D, ∀ i < n, |c s i| ≤ K) :
    ∃ B : ℝ, ∀ t ≥ B, ∀ s ∈ D,
      (∑ i ∈ Finset.range (n+1), c s i * t^i) ≠ 0 := by
  refine ⟨(n : ℝ) * K / δ + 1, ?_⟩
  intro t ht s hs hzero
  have hnc : 0 ≤ (n : ℝ) * K := mul_nonneg (Nat.cast_nonneg _) hK
  have ht1 : 1 ≤ t := (le_add_of_nonneg_left (div_nonneg hnc hδ.le)).trans ht
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hbig : (n : ℝ) * K < δ * t := by
    have hp : ((n : ℝ) * K / δ + 1) * δ ≤ t * δ :=
      mul_le_mul_of_nonneg_right ht hδ.le
    rw [add_mul, div_mul_cancel₀ _ hδ.ne'] at hp
    linarith
  rw [Finset.sum_range_succ] at hzero
  have he : c s n * t^n = -(∑ i ∈ Finset.range n, c s i * t^i) := by linarith
  have hh : |c s n| * t^n ≤ (∑ i ∈ Finset.range n, |c s i * t^i|) := by
    rw [← abs_of_pos (pow_pos ht0 n), ← abs_mul, he, abs_neg]
    exact Finset.abs_sum_le_sum_abs (fun i => c s i * t^i) (Finset.range n)
  cases n with
  | zero =>
      simp at hh
      have H := hlead s hs
      rw [hh, abs_zero] at H
      exact (not_le_of_gt hδ) H
  | succ m =>
      have hsum : (∑ i ∈ Finset.range (m+1), |c s i * t^i|) ≤
          ((m+1 : ℕ) : ℝ) * K * t^m := by
        calc
          _ ≤ ∑ i ∈ Finset.range (m+1), K * t^m := by
            apply Finset.sum_le_sum
            intro i hi
            have hi' := Finset.mem_range.mp hi
            rw [abs_mul, abs_of_pos (pow_pos ht0 _)]
            exact mul_le_mul (hlow s hs i hi') (pow_le_pow_right₀ ht1 (Nat.le_of_lt_succ hi'))
              (pow_nonneg ht0.le _) hK
          _ = _ := by simp [mul_assoc]
      have hc := (mul_le_mul_of_nonneg_right (hlead s hs) (pow_nonneg ht0.le (m+1))).trans
        (hh.trans hsum)
      rw [pow_succ, mul_left_comm δ] at hc
      rw [mul_comm (((m+1 : ℕ) : ℝ) * K)] at hc
      have hc' := le_of_mul_le_mul_left hc (pow_pos ht0 m)
      exact (not_le_of_gt hbig) hc'

theorem compact_uniform_eventually_nonzero_polynomial {α : Type*} [TopologicalSpace α]
    (D : Set α) (hD : IsCompact D) (hDn : D.Nonempty) (n : ℕ)
    (c : α → ℕ → ℝ) (hc : ∀ i, Continuous (fun s => c s i))
    (hlead : ∀ s ∈ D, c s n ≠ 0) :
    ∃ B : ℝ, ∀ t ≥ B, ∀ s ∈ D,
      (∑ i ∈ Finset.range (n+1), c s i * t^i) ≠ 0 := by
  obtain ⟨s₀,hs₀,hm⟩ := hD.exists_isMinOn hDn (hc n).abs.continuousOn
  let δ := |c s₀ n|
  have hδ : 0 < δ := abs_pos.mpr (hlead s₀ hs₀)
  let L (s : α) := ∑ i ∈ Finset.range n, |c s i|
  have hL : Continuous L := continuous_finsetSum _ (fun i _ => (hc i).abs)
  obtain ⟨s₁,hs₁,hM⟩ := hD.exists_isMaxOn hDn hL.continuousOn
  let K := L s₁
  have hK : 0 ≤ K := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  apply uniform_eventually_nonzero_polynomial D n c δ K hδ hK
    (fun s hs => hm hs)
  intro s hs i hi
  exact (Finset.single_le_sum (f := fun j => |c s j|)
    (fun j _ => abs_nonneg _) (Finset.mem_range.mpr hi)).trans (hM hs)

end Vienna14
#print axioms Vienna14.compact_uniform_eventually_nonzero_polynomial

