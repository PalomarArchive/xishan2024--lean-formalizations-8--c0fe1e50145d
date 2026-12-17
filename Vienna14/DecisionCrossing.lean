module
public import Vienna14.DecisionPenalty
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section
namespace Vienna14
open scoped BigOperators

/-- The perturbed minimum is continuous along any compact parameter path.
The common compact sublevel is chosen once, uniformly over the path. -/
theorem continuous_penalized_min_path {ι : Type*} [Fintype ι]
    (P : ℝ → (ι → ℝ) → ℝ) (hP : Continuous (fun z : ℝ × (ι → ℝ) => P z.1 z.2))
    (hn : ∀ s x, 0 ≤ P s x) (t : ℝ) (ht : 0 ≤ t) :
    ∃ v : ℝ → ℝ, ContinuousOn v (Set.Icc 0 1) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ x,
        v s = penalizedObjective (P s) t x ∧ ∀ y, v s ≤ penalizedObjective (P s) t y := by
  classical
  let J := Set.Icc (0 : ℝ) 1
  let F (z : ℝ × (ι → ℝ)) := penalizedObjective (P z.1) t z.2
  have hF : Continuous F :=
    (continuous_const.mul hP).add (sixthPenalty_continuous.comp continuous_snd)
  have h0J : (0 : ℝ) ∈ J := ⟨le_rfl, zero_le_one⟩
  have hparam : Continuous (fun s : ℝ => F (s,0)) :=
    hF.comp (continuous_id.prodMk continuous_const)
  obtain ⟨s₀,hs₀,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,h0J⟩ hparam.continuousOn
  let C := F (s₀,0)
  let S := {x : ι → ℝ | sixthPenalty x ≤ C}
  have hC : 0 ≤ C := by
    exact add_nonneg (mul_nonneg ht (hn _ _)) (sixthPenalty_nonneg _)
  have h0 : (0 : ι → ℝ) ∈ S := by simpa [S, sixthPenalty] using hC
  have hS := sixthPenalty_sublevel_compact (ι := ι) C
  have hg (s : ℝ) :
      ∃ x ∈ S, ∀ y ∈ S, F (s,x) ≤ F (s,y) := by
    exact hS.exists_isMinOn ⟨0,h0⟩ (hF.comp
      (continuous_const.prodMk continuous_id : Continuous (fun z : ι → ℝ => (s,z)))).continuousOn
  choose m hm hmin using hg
  let v (s : ℝ) := F (s,m s)
  have hglobal (s : ℝ) (hs : s ∈ J) (y : ι → ℝ) : v s ≤ F (s,y) := by
    by_cases hy : y ∈ S
    · exact hmin s y hy
    · have hh : C < sixthPenalty y := lt_of_not_ge hy
      exact ((hmin s 0 h0).trans (hmax hs)).trans
        (hh.le.trans (le_add_of_nonneg_left (mul_nonneg ht (hn s y))))
  have huc : UniformContinuousOn F (J ×ˢ S) :=
    ((isCompact_Icc : IsCompact J).prod hS).uniformContinuousOn_of_continuous hF.continuousOn
  refine ⟨v, ?_, fun s hs => ⟨m s,rfl,hglobal s hs⟩⟩
  apply Metric.continuousOn_iff.mpr
  intro b hb ε he
  obtain ⟨δ,hδ,hU⟩ := Metric.uniformContinuousOn_iff.mp huc ε he
  refine ⟨δ,hδ, fun a ha hab => ?_⟩
  have hd (x : ι → ℝ) : dist (a,x) (b,x) < δ := by
    rw [Prod.dist_eq, dist_self]
    exact max_lt hab hδ
  have ha' := hU (a,m b) ⟨ha,hm b⟩ (b,m b) ⟨hb,hm b⟩ (hd (m b))
  have hb' := hU (a,m a) ⟨ha,hm a⟩ (b,m a) ⟨hb,hm a⟩ (hd (m a))
  rw [Real.dist_eq, abs_lt] at ha' hb' ⊢
  have hla := hmin a (m b) (hm b)
  have hlb := hmin b (m a) (hm a)
  dsimp [v]
  exact ⟨by linarith [hb'.1], by linarith [ha'.2]⟩

/-- If two endpoints lie on opposite sides, a true global minimum on the
parameter path hits the threshold. This is the crossing step of cell separation. -/
theorem penalized_min_path_crossing {ι : Type*} [Fintype ι]
    (P : ℝ → (ι → ℝ) → ℝ) (hP : Continuous (fun z : ℝ × (ι → ℝ) => P z.1 z.2))
    (hn : ∀ s x, 0 ≤ P s x) (t C : ℝ) (ht : 0 ≤ t)
    (hlo : ∃ x, penalizedObjective (P 0) t x ≤ C)
    (hhi : ∀ x, C ≤ penalizedObjective (P 1) t x) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ x,
      penalizedObjective (P s) t x = C ∧
        ∀ y, penalizedObjective (P s) t x ≤ penalizedObjective (P s) t y := by
  obtain ⟨v,hv,hm⟩ := continuous_penalized_min_path P hP hn t ht
  obtain ⟨w,hw⟩ := hlo
  obtain ⟨x,hx,hMin⟩ := hm 0 ⟨le_rfl,zero_le_one⟩
  obtain ⟨y,hy,hMin'⟩ := hm 1 ⟨zero_le_one,le_rfl⟩
  have hC : C ∈ Set.Icc (v 0) (v 1) := ⟨(hMin w).trans hw, hy.symm ▸ hhi y⟩
  obtain ⟨s,hs,hsC⟩ := intermediate_value_Icc zero_le_one hv hC
  obtain ⟨z,hz,hz'⟩ := hm s hs
  exact ⟨s,hs,z,hz.symm.trans hsC, fun q => hz ▸ hz' q⟩

end Vienna14
#print axioms Vienna14.continuous_penalized_min_path
#print axioms Vienna14.penalized_min_path_crossing

