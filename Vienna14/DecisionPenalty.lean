module
public import Vienna14.CompressionMin

@[expose] public section
namespace Vienna14
open scoped BigOperators

noncomputable def sixthPenalty {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ∑ i, x i ^ 6

theorem sixthPenalty_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    0 ≤ sixthPenalty x :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem sixthPenalty_continuous {ι : Type*} [Fintype ι] :
    Continuous (sixthPenalty : (ι → ℝ) → ℝ) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).pow 6

theorem sixthPenalty_sublevel_compact {ι : Type*} [Fintype ι] (C : ℝ) :
    IsCompact {x : ι → ℝ | sixthPenalty x ≤ C} := by
  classical
  have hc : IsClosed {x : ι → ℝ | sixthPenalty x ≤ C} :=
    isClosed_le sixthPenalty_continuous continuous_const
  have hb : IsCompact ((Set.univ : Set ι).pi
      (fun _ => Metric.closedBall (0 : ℝ) (max 1 C))) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hb.of_isClosed_subset hc ?_
  intro x hx
  rw [Set.mem_pi]
  intro i _
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  by_contra! hi
  have hs : |x i| ≤ |x i|^6 :=
    le_self_pow₀ ((le_max_left 1 C).trans hi.le) (by decide)
  have he : |x i|^6 = (x i)^6 := by
    calc
      _ = (|x i|^2)^3 := by rw [← pow_mul]
      _ = ((x i)^2)^3 := by rw [sq_abs]
      _ = _ := by rw [← pow_mul]
  rw [he] at hs
  have hle : x i ^ 6 ≤ sixthPenalty x :=
    Finset.single_le_sum (f := fun j => x j^6) (fun _ _ => by positivity) (Finset.mem_univ i)
  exact ((le_max_right 1 C).trans_lt hi).not_ge (hs.trans (hle.trans hx))

noncomputable def penalizedObjective {ι : Type*} [Fintype ι]
    (P : (ι → ℝ) → ℝ) (t : ℝ) (x : ι → ℝ) : ℝ :=
  t * P x + sixthPenalty x

/-- The coercive perturbed objective attains a genuine global minimum. -/
theorem penalizedObjective_has_min {ι : Type*} [Fintype ι]
    (P : (ι → ℝ) → ℝ) (hp : Continuous P) (hn : ∀ x, 0 ≤ P x) (t : ℝ) (ht : 0 ≤ t) :
    ∃ x, ∀ y, penalizedObjective P t x ≤ penalizedObjective P t y := by
  let C := t * P 0
  let S := {x : ι → ℝ | sixthPenalty x ≤ C}
  have h0 : (0 : ι → ℝ) ∈ S := by
    change sixthPenalty 0 ≤ t * P 0
    simpa [sixthPenalty, Pi.zero_apply] using mul_nonneg ht (hn 0)
  have ht' : Continuous (penalizedObjective P t) :=
    (continuous_const.mul hp).add sixthPenalty_continuous
  obtain ⟨x,hx,hm⟩ := (sixthPenalty_sublevel_compact C).exists_isMinOn ⟨0,h0⟩ ht'.continuousOn
  refine ⟨x, fun y => ?_⟩
  by_cases hy : y ∈ S
  · exact hm hy
  · have hm0 := hm h0
    have hz : penalizedObjective P t 0 = C := by simp [penalizedObjective, sixthPenalty, C]
    change penalizedObjective P t x ≤ penalizedObjective P t 0 at hm0
    rw [hz] at hm0
    have hlt : C < sixthPenalty y := lt_of_not_ge hy
    exact hm0.trans (hlt.le.trans (le_add_of_nonneg_left (mul_nonneg ht (hn y))))

/-- If the nonnegative base polynomial has no zero, all sufficiently
large penalties have minimum strictly above the test threshold. -/
theorem penalizedObjective_eventually_gt_of_no_zero {ι : Type*} [Fintype ι]
    (P : (ι → ℝ) → ℝ) (hp : Continuous P) (hn : ∀ x, 0 ≤ P x)
    (hz : ∀ x, P x ≠ 0) (C : ℝ) (hC : 0 ≤ C) :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ x, C < penalizedObjective P t x := by
  let S := {x : ι → ℝ | sixthPenalty x ≤ C}
  have h0 : (0 : ι → ℝ) ∈ S := by simpa [S, sixthPenalty] using hC
  obtain ⟨u,hu,hm⟩ := (sixthPenalty_sublevel_compact C).exists_isMinOn ⟨0,h0⟩ hp.continuousOn
  have hpos : 0 < P u := lt_of_le_of_ne (hn u) (Ne.symm (hz u))
  refine ⟨(C+1)/P u, fun t ht x => ?_⟩
  have ht0 : 0 ≤ t := (div_nonneg (by linarith) hpos.le).trans ht
  by_cases hx : x ∈ S
  · have hh := mul_le_mul_of_nonneg_left (hm hx) ht0
    have hu := (div_le_iff₀ hpos).mp ht
    have hs := sixthPenalty_nonneg x
    dsimp [penalizedObjective]
    linarith
  · have hh : C < sixthPenalty x := lt_of_not_ge hx
    exact hh.trans_le (le_add_of_nonneg_left (mul_nonneg ht0 (hn x)))

end Vienna14
#print axioms Vienna14.penalizedObjective_has_min
#print axioms Vienna14.penalizedObjective_eventually_gt_of_no_zero

