module
public import Vienna14.UniformPolynomial
public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public section
noncomputable section
namespace Vienna14
open Polynomial
open scoped BigOperators

theorem polynomial_positive_tail_of_positive_leading (p : ℝ[X]) (hp : 0 < p.leadingCoeff) :
    ∃ B : ℝ, ∀ t ≥ B, 0 < p.eval t := by
  let n := p.natDegree
  let K := ∑ i ∈ Finset.range n, |p.coeff i|
  have hK : 0 ≤ K := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨K / p.leadingCoeff + 1,fun t ht => ?_⟩
  have ht1 : 1 ≤ t := (le_add_of_nonneg_left (div_nonneg hK hp.le)).trans ht
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hH : K < p.leadingCoeff * t := by
    have h := mul_le_mul_of_nonneg_right ht hp.le
    rw [add_mul,div_mul_cancel₀ _ hp.ne'] at h
    linarith
  rw [eval_eq_sum_range,Finset.sum_range_succ,coeff_natDegree]
  change 0 < (∑ i ∈ Finset.range n, p.coeff i * t^i) + p.leadingCoeff * t^n
  cases hn : n with
  | zero => simpa [hn] using hp
  | succ m =>
    have hsum : |∑ i ∈ Finset.range (m+1), p.coeff i * t^i| ≤ K * t^m := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [show K = ∑ i ∈ Finset.range (m+1), |p.coeff i| by simp [K,hn],Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul,abs_of_pos (pow_pos ht0 _)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (abs_nonneg _)
    have hbig := mul_lt_mul_of_pos_right hH (pow_pos ht0 m)
    rw [pow_succ]
    have hle := (neg_le_abs (∑ i ∈ Finset.range (m+1), p.coeff i * t^i)).trans hsum
    nlinarith only [hle,hbig]

theorem polynomial_sign_tail_eq_leading (p : ℝ[X]) :
    ∃ B : ℝ, ∀ t ≥ B, SignType.sign (p.eval t) = SignType.sign p.leadingCoeff := by
  rcases lt_trichotomy p.leadingCoeff 0 with h|h|h
  · have hn : 0 < (-p).leadingCoeff := by simpa using h
    obtain ⟨B,hB⟩ := polynomial_positive_tail_of_positive_leading (-p) hn
    refine ⟨B,fun t ht => ?_⟩
    have hh : p.eval t < 0 := by simpa using hB t ht
    simp [h,hh]
  · have h0 := leadingCoeff_eq_zero.mp h
    simp [h0]
  · obtain ⟨B,hB⟩ := polynomial_positive_tail_of_positive_leading p h
    exact ⟨B,fun t ht => by simp [h,hB t ht]⟩


open Polynomial Filter
open scoped BigOperators

@[expose] def leadingCharpolyVariations {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ[X]) : ℕ :=
  List.signVariations ((List.range (Fintype.card ι + 1)).reverse.map
    fun i => (M.charpoly.coeff i).leadingCoeff)

theorem matrix_charpoly_variations_eventually_eq_leading {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ[X]) :
    ∃ B : ℝ, ∀ t ≥ B, (M.map (Polynomial.evalRingHom t)).charpoly.signVariations =
      leadingCharpolyVariations M := by
  have ht (i : Fin (Fintype.card ι + 1)) :
      ∀ᶠ t : ℝ in atTop, SignType.sign ((M.charpoly.coeff i).eval t) =
        SignType.sign (M.charpoly.coeff i).leadingCoeff :=
    Filter.eventually_atTop.mpr (polynomial_sign_tail_eq_leading (M.charpoly.coeff i))
  obtain ⟨B,hB⟩ := Filter.eventually_atTop.mp (Filter.eventually_all.mpr ht)
  refine ⟨B,fun t ht => ?_⟩
  have hn : (M.map (Polynomial.evalRingHom t)).charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  rw [Polynomial.signVariations,coeffList_of_ne_zero hn,Matrix.charpoly_natDegree_eq_dim,
    leadingCharpolyVariations]
  apply List.signVariations_congr
  simp only [List.map_map]
  apply List.map_congr_left
  intro i hi
  have hi' : i < Fintype.card ι + 1 := List.mem_range.mp (List.mem_reverse.mp hi)
  change SignType.sign ((M.map (Polynomial.evalRingHom t)).charpoly.coeff i) = _
  rw [Matrix.charpoly_map,Polynomial.coeff_map]
  exact hB t ht ⟨i,hi'⟩

#print axioms matrix_charpoly_variations_eventually_eq_leading
end Vienna14

