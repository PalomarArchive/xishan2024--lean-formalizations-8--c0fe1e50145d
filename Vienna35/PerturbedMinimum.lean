module
public import Vienna35.StationarySphere
public import Vienna35.QuarticEvaluation

@[expose] public section
namespace Vienna35
noncomputable section
open MvPolynomial
open scoped BigOperators

def radiusSphere (N : ℕ) : Set (Fin N → ℝ) :=
  { x | eval x (realRadius N) = 1 }

theorem radiusSphere_eq {N : ℕ} (x : Fin N → ℝ) :
    x ∈ radiusSphere N ↔ ∑ i, (x i)^2 = 1 := by
  simp [radiusSphere, realRadius, map_sum]

theorem radiusSphere_nonempty {N : ℕ} (hN : 0 < N) : (radiusSphere N).Nonempty :=
  ⟨Pi.single ⟨0,hN⟩ 1, (radiusSphere_eq _).mpr (by simp [Pi.single_apply, ite_pow])⟩

theorem radiusSphere_square_le {N : ℕ} {x : Fin N → ℝ} (hx : x ∈ radiusSphere N) (i : Fin N) :
    (x i)^2 ≤ 1 := by
  rw [← (radiusSphere_eq x).mp hx]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)

theorem radiusSphere_compact (N : ℕ) : IsCompact (radiusSphere N) := by
  have hc : Continuous (fun x : Fin N → ℝ => eval x (realRadius N)) := by
    exact continuous_iff_continuousAt.mpr fun x => (strictFDerivAt_polynomial (realRadius N) x).continuousAt
  refine (isCompact_univ_pi (fun _ : Fin N => isCompact_Icc (α := ℝ) (a := -1) (b := 1))).of_isClosed_subset
    (isClosed_eq hc continuous_const) ?_
  intro x hx
  exact Set.mem_pi.mpr fun i _ => ⟨by nlinarith [radiusSphere_square_le hx i],
    by nlinarith [radiusSphere_square_le hx i]⟩

def fourthSum (N : ℕ) : MvPolynomial (Fin N) ℝ := ∑ i, X i ^ 4

theorem fourthSum_eval_le {N : ℕ} {x : Fin N → ℝ} (hx : x ∈ radiusSphere N) :
    0 ≤ eval x (fourthSum N) ∧ eval x (fourthSum N) ≤ 1 := by
  simp only [fourthSum, map_sum, map_pow, eval_X]
  refine ⟨Finset.sum_nonneg fun i _ => by positivity, ?_⟩
  rw [← (radiusSphere_eq x).mp hx]
  exact Finset.sum_le_sum fun i _ => by
    nlinarith [mul_nonneg (sub_nonneg.mpr (radiusSphere_square_le hx i)) (sq_nonneg (x i))]

def perturbedQuartic {N : ℕ} (P : QuarticData N) (t : ℝ) : MvPolynomial (Fin N) ℝ :=
  map (Int.castRingHom ℝ) P + C t * fourthSum N

theorem perturbedQuartic_eval {N : ℕ} (P : QuarticData N) (t : ℝ) (x : Fin N → ℝ) :
    eval x (perturbedQuartic P t) = realValue x P + t * eval x (fourthSum N) := by
  simp [perturbedQuartic, realValue, eval_map]

theorem perturbedQuartic_homogeneous {N : ℕ} (P : QuarticData N)
    (hP : P.IsHomogeneous 4) (t : ℝ) : (perturbedQuartic P t).IsHomogeneous 4 := by
  apply (hP.map _).add
  have hf : (fourthSum N).IsHomogeneous 4 := IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_X_pow i 4)
  simpa using (isHomogeneous_C (σ := Fin N) t).mul hf

theorem exists_perturbed_min {N : ℕ} (hN : 0 < N) (P : QuarticData N) (t : ℝ) :
    ∃ x ∈ radiusSphere N, IsMinOn (fun x => eval x (perturbedQuartic P t)) (radiusSphere N) x :=
  (radiusSphere_compact N).exists_isMinOn (radiusSphere_nonempty hN)
    (continuous_iff_continuousAt.mpr fun x => (strictFDerivAt_polynomial _ x).continuousAt).continuousOn

theorem perturbed_min_gap {N : ℕ} (P : QuarticData N) (t : ℝ) (ht : 0 ≤ t)
    {x₀ xt : Fin N → ℝ} (h₀ : x₀ ∈ radiusSphere N) (hx : xt ∈ radiusSphere N)
    (m₀ : IsMinOn (fun x => eval x (perturbedQuartic P 0)) (radiusSphere N) x₀)
    (mt : IsMinOn (fun x => eval x (perturbedQuartic P t)) (radiusSphere N) xt) :
    realValue x₀ P ≤ eval xt (perturbedQuartic P t) ∧
      eval xt (perturbedQuartic P t) ≤ realValue x₀ P + t := by
  have hx₀ := m₀ hx
  have hxt := mt h₀
  simp only [perturbedQuartic_eval, zero_mul, add_zero] at hx₀ hxt
  rw [perturbedQuartic_eval]
  refine ⟨hx₀.trans (le_add_of_nonneg_right (mul_nonneg ht (fourthSum_eval_le hx).1)), ?_⟩
  exact hxt.trans (add_le_add_right (mul_le_of_le_one_right ht (fourthSum_eval_le h₀).2) _)

#print axioms Vienna35.perturbed_min_gap
end
end Vienna35
