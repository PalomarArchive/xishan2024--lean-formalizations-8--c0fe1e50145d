module
public import Vienna35.PerturbedMinimum
public import Vienna35.PolynomialRootBound

@[expose] public section
namespace Vienna35
noncomputable section
open MvPolynomial Filter
open scoped BigOperators Topology

theorem fourthSum_deriv {N : ℕ} (x : Fin N → ℝ) (j : Fin N) :
    eval x (pderiv j (fourthSum N)) = 4 * x j ^ 3 := by
  simp [fourthSum, map_sum, pderiv_X, Derivation.leibniz_pow, Pi.single_apply,
    apply_ite, mul_ite, ite_mul, eq_comm, mul_comm]

theorem perturbedQuartic_deriv {N : ℕ} (P : QuarticData N) (t : ℝ) (x : Fin N → ℝ) (j : Fin N) :
    eval x (pderiv j (perturbedQuartic P t)) =
      realValue x (pderiv j P) + (4*t) * x j ^ 3 := by
  simp [perturbedQuartic, realValue, pderiv_map, pderiv_C_mul, eval_map, fourthSum_deriv]
  ring

theorem stationarityBase_eval {N : ℕ} (P : QuarticData N)
    (h c : ℤ) (x : Fin N → ℝ) (z : ℝ) (j : Fin N) (hx : x ∈ radiusSphere N) :
    (stationarityBase P h c j).eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℝ) z) x =
      (h : ℝ) * realValue x (pderiv j P) - 4 * (c : ℝ) * (1 + ((h : ℝ)-1)*z) * x j := by
  have he : (Polynomial.eval₂RingHom (Int.castRingHom ℝ) z).comp Polynomial.C = Int.castRingHom ℝ := by
    ext a; simp
  have hcast (a : ℤ) : (Int.cast a : SpatialPoly N).eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℝ) z) x = (a : ℝ) := by
    change (C (Polynomial.C a)).eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℝ) z) x = _
    rw [MvPolynomial.eval₂_C]
    exact Polynomial.eval₂_C (a := a) (Int.castRingHom ℝ) z
  simp [stationarityBase, pderiv_map, valueFactor, radiusPoly,
    MvPolynomial.eval₂_map, he, realValue, (radiusSphere_eq x).mp hx, Int.cast_mul, Int.cast_sub, hcast]

def minDeficit (h c : ℤ) (lam : ℝ) : ℝ :=
  ((h : ℝ) * lam / c - 1) / ((h : ℝ) - 1)

theorem perturbed_min_det_zero {N : ℕ} (P : QuarticData N) (hP : P.IsHomogeneous 4)
    (h c : ℤ) (hh : 1 < h) (hc : 0 < c) (t : ℝ) {x : Fin N → ℝ} (hx : x ∈ radiusSphere N)
    (hm : IsMinOn (fun x => eval x (perturbedQuartic P t)) (radiusSphere N) x) :
    perturbationEval (manuscriptDeterminant P h c) t
      (minDeficit h c (eval x (perturbedQuartic P t))) = 0 := by
  apply manuscriptDeterminant_eval_zero P hP
  · by_contra! h0
    have hk := (radiusSphere_eq x).mp hx
    have hz : ∀ j, x j = 0 := h0
    simp [hz] at hk
  intro i
  have hr : eval x (realRadius N) = 1 := hx
  have he := homogeneousQuartic_stationary _ (perturbedQuartic_homogeneous P hP t) x hr
    (by rw [hr]; exact Or.inl hm.isLocalMinOn) i
  rw [perturbedQuartic_deriv] at he
  rw [stationarityBase_eval _ _ _ _ _ _ hx]
  have hh' : (1 : ℝ) < h := by exact_mod_cast hh
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hz : 4 * (c : ℝ) * (1 + ((h : ℝ)-1) * minDeficit h c (eval x (perturbedQuartic P t))) =
      4 * (h : ℝ) * eval x (perturbedQuartic P t) := by
    unfold minDeficit
    field_simp
    ring
  rw [hz]
  linear_combination (h : ℝ) * he

/-- Exact reciprocal-height gap for the value of the manuscript's quartic minimum. -/
theorem manuscript_positive_min_gap {N : ℕ} (hN : 0 < N) (P : QuarticData N)
    (hP : P.IsHomogeneous 4) (h c : ℤ) (hh : 1 < h) (hc : 0 < c)
    (K : ℝ) (hK : mvL1 integerAbsSeminorm P ≤ K)
    {x₀ : Fin N → ℝ} (hx₀ : x₀ ∈ radiusSphere N)
    (hm₀ : IsMinOn (fun x => eval x (perturbedQuartic P 0)) (radiusSphere N) x₀)
    (hz₀ : 0 < minDeficit h c (realValue x₀ P)) (hz₁ : minDeficit h c (realValue x₀ P) ≤ 1) :
    1 / (determinantRowCap N h c K ^ ((3*N).choose (N-1))) ≤ minDeficit h c (realValue x₀ P) := by
  choose x hx hm using exists_perturbed_min hN P
  let lam (t : ℝ) := eval (x t) (perturbedQuartic P t)
  have h₀ : Tendsto (fun _ : ℝ => realValue x₀ P) (𝓝[>] 0) (𝓝 (realValue x₀ P)) :=
    tendsto_const_nhds
  have h₁ : Tendsto (fun t : ℝ => realValue x₀ P + t) (𝓝[>] 0) (𝓝 (realValue x₀ P)) := by
    simpa using h₀.add (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hlam : Tendsto lam (𝓝[>] 0) (𝓝 (realValue x₀ P)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₀ h₁ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t ht
      exact (perturbed_min_gap P t ht.le hx₀ (hx t) hm₀ (hm t)).1
    · filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t ht
      exact (perturbed_min_gap P t ht.le hx₀ (hx t) hm₀ (hm t)).2
  have hlim : Tendsto (minDeficit h c ∘ lam) (𝓝[>] 0) (𝓝 (minDeficit h c (realValue x₀ P))) :=
    (show Continuous (minDeficit h c) by unfold minDeficit; fun_prop).continuousAt.tendsto.comp hlam
  have hdet : manuscriptDeterminant P h c ≠ 0 := by
    intro h0
    have ht := manuscriptDeterminant_top P h c hN
    rw [h0, Polynomial.coeff_zero] at ht
    exact (pow_ne_zero _ (by omega : 4*h ≠ 0)) (by simpa using ht.symm)
  refine determinant_limit_root_gap _ hdet _ _ _ hlim
    (fun t _ => perturbed_min_det_zero P hP h c hh hc t (hx t) (hm t)) hz₀ hz₁ ?_
  rw [← card_manuscriptRows N hN]
  exact manuscriptTrailingCoeff_height P hP h c (by omega) (by omega) K hK

#print axioms Vienna35.manuscript_positive_min_gap
end
end Vienna35
