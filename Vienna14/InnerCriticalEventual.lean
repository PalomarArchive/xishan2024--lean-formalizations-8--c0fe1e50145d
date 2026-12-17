module
public import Vienna14.SymbolicCritical
public section
namespace Vienna14
open MvPolynomial
theorem inner_critical_positive_eventually_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial ι ℝ) (hP : Continuous (fun x : ι → ℝ => eval x P))
    (hn : ∀ x, 0 ≤ eval x P) (C₀ C₁ : ℝ) (hC₀ : C₀ < C₁) (hC₁ : 0 ≤ C₁)
    (hw : (∃ x, eval x P = 0) → ∃ x, eval x P = 0 ∧ sixthPenalty x ≤ C₀) :
    ∃ B : ℝ, ∀ T ≥ B, (∃ x, eval x P = 0) ↔
      ∃ x : ι → ℝ, (∀ i, x i ^ 5 = eval x (symbolicRelations P (-(T/6)) i)) ∧
        0 < eval x (symbolicObjective P T C₁) := by
  have he (T : ℝ) (x : ι → ℝ) : eval x (symbolicObjective P T C₁) =
      C₁ - penalizedObjective (fun y => eval y P) T x := by
    simp [symbolicObjective,penalizedObjective,sixthPenalty]
    ring
  by_cases hz : ∃ x, eval x P = 0
  · refine ⟨0,fun T hT => ⟨fun _ => ?_,fun _ => hz⟩⟩
    obtain ⟨w,hw₀,hw₁⟩ := hw hz
    obtain ⟨x,hx⟩ := penalizedObjective_has_min _ hP hn T hT
    have hm (y : ι → ℝ) : eval x (perturbedDecisionPoly P T) ≤
        eval y (perturbedDecisionPoly P T) := by
      simpa only [eval_perturbedDecisionPoly] using hx y
    refine ⟨x,fun i => ?_,?_⟩
    · simpa [symbolicRelations] using perturbed_min_critical_equations P T x hm i
    · have h := hx w
      simp [penalizedObjective,hw₀] at h
      rw [he,sub_pos]
      exact ((h.trans hw₁).trans_lt hC₀)
  · push Not at hz
    obtain ⟨B,hB⟩ := penalizedObjective_eventually_gt_of_no_zero _ hP hn hz C₁ hC₁
    refine ⟨B,fun T hT => ⟨fun ⟨x,hx⟩ => (hz x hx).elim,?_⟩⟩
    rintro ⟨x,_,hx⟩
    rw [he,sub_pos] at hx
    exact ((hB T hT x).not_gt hx).elim
#print axioms inner_critical_positive_eventually_iff
end Vienna14

