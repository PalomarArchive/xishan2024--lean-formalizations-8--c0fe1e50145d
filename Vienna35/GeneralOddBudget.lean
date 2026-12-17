module
public import Vienna35.GeneralOddRangeReduction
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical

theorem odd_factorValue_ge_base (k d : ℕ) {p : ℕ} (hp : p ∈ oddSmallFactors k d) :
    p ≤ p^d.factorization p := by
  have hmem : p ∈ d.primeFactors := (Finset.mem_filter.mp hp).1
  have hprime := Nat.prime_of_mem_primeFactors hmem
  have hpos := hprime.factorization_pos_of_dvd (by
    intro h
    subst d
    simpa using hmem) (Nat.dvd_of_mem_primeFactors hmem)
  simpa using Nat.pow_le_pow_right hprime.pos (show 1 ≤ d.factorization p by omega)

theorem odd_smallFields_product_le (k d : ℕ) :
    (∏ p ∈ oddSmallFactors k d, (1 + ((p^d.factorization p : ℕ) : ℝ)⁻¹)) ≤
      ∏ p ∈ oddPrimes k, (1 + (p : ℝ)⁻¹) := by
  trans ∏ p ∈ oddSmallFactors k d, (1 + (p : ℝ)⁻¹)
  · apply Finset.prod_le_prod₀
    · intro p _
      positivity
    · intro p hp
      apply add_le_add_right
      apply inv_anti₀
      · exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
      · exact_mod_cast odd_factorValue_ge_base k d hp
  · rw [← Finset.prod_sdiff (oddSmallFactors_subset k d)]
    apply le_mul_of_one_le_left
    · positivity
    · apply Finset.one_le_prod₀
      intro p _
      have : 0 ≤ (p : ℝ)⁻¹ := by positivity
      linarith

theorem odd_round_graph_budget (k d J : ℕ)
    (hJ : (J : ℝ) ≤
      (Nat.choose (2*k+1) k : ℝ) *
        ((∏ p ∈ oddSmallFactors k d, (1+((p^d.factorization p : ℕ) : ℝ)⁻¹))-1)) :
    J ≤ oddManuscriptJstar k := by
  have hc : 0 ≤ (Nat.choose (2*k+1) k : ℝ) := by positivity
  have ht : (J : ℝ) ≤ (Nat.choose (2*k+1) k : ℝ) *
      ((∏ p ∈ oddPrimes k, (1 + (p : ℝ)⁻¹))-1) :=
    hJ.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (odd_smallFields_product_le k d) _) hc)
  unfold oddManuscriptJstar
  clear hJ hc
  by_cases h0 : J = 0
  · simp [h0]
  · have htq : (J : ℚ) ≤ (Nat.choose (2*k+1) k : ℚ) *
        ((∏ p ∈ oddPrimes k, (1 + (p : ℚ)⁻¹)) - 1) := by
      apply (Rat.cast_le (K := ℝ)).mp
      push_cast
      exact ht
    exact Nat.le_floor htq

#print axioms odd_round_graph_budget
end
end Vienna35
