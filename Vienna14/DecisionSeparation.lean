module

public import Vienna14.DecisionCrossing

@[expose] public section

namespace Vienna14

/-- On any continuous parameter path on which critical values uniformly avoid
the positive level for sufficiently large penalties, feasibility cannot change.
The concrete critical determinant is one way to certify the avoidance condition. -/
theorem feasible_path_endpoints_iff {ι : Type*} [Fintype ι]
    (P : ℝ → (ι → ℝ) → ℝ) (hP : Continuous (fun z : ℝ × (ι → ℝ) => P z.1 z.2))
    (hn : ∀ s x, 0 ≤ P s x) (C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ s ∈ Set.Icc (0 : ℝ) 1, (∃ x, P s x = 0) →
      ∃ x, P s x = 0 ∧ sixthPenalty x ≤ C)
    (B : ℝ) (havoid : ∀ t ≥ B, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      (∀ y, penalizedObjective (P s) t x ≤ penalizedObjective (P s) t y) →
      penalizedObjective (P s) t x ≠ C) :
    (∃ x, P 0 x = 0) ↔ ∃ x, P 1 x = 0 := by
  have forward (Q : ℝ → (ι → ℝ) → ℝ)
      (hQ : Continuous (fun z : ℝ × (ι → ℝ) => Q z.1 z.2))
      (hnQ : ∀ s x, 0 ≤ Q s x)
      (hwQ : (∃ x, Q 0 x = 0) → ∃ x, Q 0 x = 0 ∧ sixthPenalty x ≤ C)
      (havQ : ∀ t ≥ B, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x,
        (∀ y, penalizedObjective (Q s) t x ≤ penalizedObjective (Q s) t y) →
        penalizedObjective (Q s) t x ≠ C)
      (ha : ∃ x, Q 0 x = 0) : ∃ x, Q 1 x = 0 := by
    by_contra hb
    push Not at hb
    obtain ⟨T,hT⟩ := penalizedObjective_eventually_gt_of_no_zero (Q 1)
      (hQ.comp (continuous_const.prodMk continuous_id)) (hnQ 1) hb C hC
    let t := max (max T B) 0
    have hTt : T ≤ t := (le_max_left _ _).trans (le_max_left _ _)
    have hBt : B ≤ t := (le_max_right _ _).trans (le_max_left _ _)
    obtain ⟨x,hx,hx'⟩ := hwQ ha
    obtain ⟨s,hs,z,hz,hMin⟩ := penalized_min_path_crossing Q hQ hnQ t C
      (le_max_right _ _) ⟨x, by simpa [penalizedObjective,hx] using hx'⟩
      (fun y => (hT t hTt y).le)
    exact havQ t hBt s hs z hMin hz
  constructor
  · exact forward P hP hn (hw 0 ⟨le_rfl,zero_le_one⟩) havoid
  · let Q (s : ℝ) := P (1-s)
    have hq : Continuous (fun z : ℝ × (ι → ℝ) => Q z.1 z.2) :=
      hP.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)
    intro h
    have H := forward Q hq (fun s x => hn (1-s) x)
      (by simpa [Q] using hw 1 ⟨zero_le_one,le_rfl⟩)
      (fun t ht s hs x hmin => havoid t ht (1-s)
        ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩ x hmin)
      (by simpa [Q] using h)
    simpa [Q] using H

end Vienna14
#print axioms Vienna14.feasible_path_endpoints_iff

