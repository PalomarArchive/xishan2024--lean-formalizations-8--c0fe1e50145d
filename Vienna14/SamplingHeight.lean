module
public import Vienna14.DecisionPenalty
public import Mathlib.Topology.Order.Compact
public import Mathlib.Algebra.Polynomial.Degree.Support

@[expose] public section
noncomputable section
namespace Vienna14

/-- Bounded perturbation of a positive maximizer on a compact cell closure.
For sufficiently small perturbations every global maximizer is interior and
has almost the original maximum value. -/
theorem perturbed_maximum_inside {α : Type*} [TopologicalSpace α]
    (K : Set α) (hK : IsCompact K) (D : Set α)
    (H R : α → ℝ) (hH : ContinuousOn H K) (hR : ContinuousOn R K)
    (hboundary : ∀ y ∈ K, y ∉ D → H y ≤ 0)
    (B : ℝ) (hB : ∀ y ∈ K, |R y| ≤ B)
    (U : ℝ) (hU : 0 < U)
    (z : α) (hz : z ∈ K) (hpos : 2 * (B/U) < H z) :
    ∃ y ∈ K, y ∈ D ∧ H z - 2*(B/U) ≤ H y ∧
      ∀ x ∈ K, H x - R x / U ≤ H y - R y / U := by
  have hG : ContinuousOn (fun x => H x - R x / U) K :=
    hH.sub (hR.div_const U)
  obtain ⟨y,hy,hmax⟩ := hK.exists_isMaxOn ⟨z,hz⟩ hG
  have hz' : R z / U ≤ B / U :=
    (div_le_div_iff_of_pos_right hU).mpr ((le_abs_self _).trans (hB z hz))
  have hy' : - (B / U) ≤ R y / U := by
    rw [← neg_div]
    exact (div_le_div_iff_of_pos_right hU).mpr (neg_le.mp ((neg_le_abs _).trans (hB y hy)))
  have hmaxz : H z - R z / U ≤ H y - R y / U := hmax hz
  have hh : H z - 2*(B/U) ≤ H y := by linarith
  refine ⟨y,hy,?_,hh,fun x hx => hmax hx⟩
  by_contra hy'
  linarith [hboundary y hy hy']

open scoped BigOperators

/-- A positive real root of a polynomial with integer coefficients and
nonzero constant is uniformly separated from zero by its coefficient norm. -/
theorem positive_integer_polynomial_root_lower_bound (n : ℕ) (a : ℕ → ℤ)
    (h0 : a 0 ≠ 0) (x : ℝ) (hx : 0 < x)
    (hr : (∑ i ∈ Finset.range (n+1), (a i : ℝ) * x^i) = 0) :
    (1 + (∑ i ∈ Finset.range (n+1), |(a i : ℝ)|))⁻¹ ≤ x := by
  let L := ∑ i ∈ Finset.range (n+1), |(a i : ℝ)|
  have hL : 0 ≤ L := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hh : 0 < 1+L := by linarith
  change (1+L)⁻¹ ≤ x
  by_cases hl : 1 ≤ x
  · exact (inv_le_one_of_one_le₀ (by linarith)).trans hl
  have hx1 : x ≤ 1 := (lt_of_not_ge hl).le
  rw [Finset.sum_range_succ'] at hr
  simp only [pow_zero,mul_one] at hr
  have habs : |(a 0 : ℝ)| ≤ ∑ i ∈ Finset.range n, |(a (i+1) : ℝ) * x^(i+1)| := by
    have he : (a 0 : ℝ) = -(∑ i ∈ Finset.range n, (a (i+1) : ℝ) * x^(i+1)) := by linarith
    rw [he,abs_neg]
    exact Finset.abs_sum_le_sum_abs _ _
  have ha0 : 1 ≤ |(a 0 : ℝ)| := by
    exact_mod_cast (Int.one_le_abs h0)
  have hsum : (∑ i ∈ Finset.range n, |(a (i+1) : ℝ) * x^(i+1)|) ≤ L*x := by
    calc
      _ ≤ ∑ i ∈ Finset.range n, |(a (i+1) : ℝ)| * x := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul,abs_of_pos (pow_pos hx _), pow_succ]
        have hp : x^i ≤ 1 := pow_le_one₀ hx.le hx1
        have hp' : x^i * x ≤ x := by simpa using (mul_le_mul_of_nonneg_right hp hx.le)
        exact mul_le_mul_of_nonneg_left hp' (abs_nonneg _)
      _ = (∑ i ∈ Finset.range n, |(a (i+1) : ℝ)|) * x := (Finset.sum_mul _ _ _).symm
      _ ≤ L*x := by
        apply mul_le_mul_of_nonneg_right _ hx.le
        unfold L
        rw [Finset.sum_range_succ']
        exact le_add_of_nonneg_right (abs_nonneg _)
  rw [← one_div, div_le_iff₀ hh]
  linarith [ha0.trans (habs.trans hsum)]

end Vienna14
#print axioms Vienna14.positive_integer_polynomial_root_lower_bound
#print axioms Vienna14.perturbed_maximum_inside

