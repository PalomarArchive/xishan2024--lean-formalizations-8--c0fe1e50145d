module
public import Vienna14.FiniteDecisionGrid
public section
noncomputable section
namespace Vienna14
open MvPolynomial

def decisionOuterDegree (n k e : ℕ) (g : MvPolynomial (ErrorCoord n e) ℝ) : ℕ :=
  2 * ((decisionCellPolynomial n k e g).totalDegree + 1)

theorem decisionCellPolynomial_lt_outerDegree (n k e : ℕ)
    (g : MvPolynomial (ErrorCoord n e) ℝ) :
    (decisionCellPolynomial n k e g).totalDegree < decisionOuterDegree n k e g - 1 := by
  unfold decisionOuterDegree
  omega

/-- Any sufficiently large perturbation parameter, not just one specially
chosen real value, simultaneously samples every positive decision component. -/
theorem outer_critical_hits_cells_for_all_large_U (n k e : ℕ)
    (g : MvPolynomial (ErrorCoord n e) ℝ) :
    ∃ U₀ : ℝ, 0 < U₀ ∧ ∀ U ≥ U₀, ∀ a ∈ decisionPositiveSet n k e g,
      ∃ x : ErrorCoord n e → ℝ, JoinedIn (decisionPositiveSet n k e g) a x ∧
        ∀ i, x i ^ (decisionOuterDegree n k e g - 1) =
          eval x (outerCriticalRealRelations (decisionCellPolynomial n k e g)
            (decisionOuterDegree n k e g) U i) := by
  let H := decisionCellPolynomial n k e g
  let d := decisionOuterDegree n k e g
  have hd : H.totalDegree < d - 1 := decisionCellPolynomial_lt_outerDegree n k e g
  let A := outerHeightPolynomial H d hd
  obtain ⟨η,hη,hlo⟩ := heightRoot_uniform_positive_bound A (outerHeightPolynomial_ne_zero H d hd)
  let B : ℝ := (Fintype.card (ErrorCoord n e) : ℝ)*((d:ℝ)+1)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let U₀ : ℝ := 2*B/η+1
  have hU₀ : 0 < U₀ := by dsimp [U₀]; positivity
  refine ⟨U₀,hU₀,fun U hU a ha => ?_⟩
  have hUpos := hU₀.trans_le hU
  have hsmall : 2*(B/U) < η := by
    rw [← mul_div_assoc, div_lt_iff₀ hUpos]
    have h := mul_le_mul_of_nonneg_right hU hη.le
    dsimp [U₀] at h
    rw [add_mul,div_mul_cancel₀ _ hη.ne',one_mul] at h
    nlinarith only [h,hη]
  let D := pathComponentIn (decisionPositiveSet n k e g) a
  let K := closure D
  have hK := decisionCellClosure_compact n k e g a
  have hD := (decisionPositiveSet_open n k e g).pathComponentIn a
  have haK : a ∈ K := subset_closure (mem_pathComponentIn_self ha)
  obtain ⟨z,hz,hmax⟩ := hK.exists_isMaxOn ⟨a,haK⟩ (mvPolynomial_real_eval_continuous H).continuousOn
  have hmax' (x : ErrorCoord n e → ℝ) (hx : x ∈ K) : eval x H ≤ eval z H := hmax hx
  have hzpos : 0 < eval z H := (show 0 < eval a H from ha).trans_le (hmax' a haK)
  have hboundary (x : ErrorCoord n e → ℝ) (hx : x ∈ K) (hx' : x ∉ D) : eval x H ≤ 0 :=
    decisionCellClosure_boundary n k e g a x hx hx'
  have hzroot := compact_cell_height_root H d hd K D hK hD subset_closure hboundary z hz hzpos hmax'
  have hB' (x : ErrorCoord n e → ℝ) (hx : x ∈ K) : |eval x (outerPerturbation d)| ≤ B :=
    outerPerturbation_bound _ _ (decisionCellClosure_unitCube n k e g a x hx)
  obtain ⟨b,hbK,hbD,hb,hbm⟩ := perturbed_maximum_inside K hK D
    (fun x => eval x H) (fun x => eval x (outerPerturbation d))
    (mvPolynomial_real_eval_continuous H).continuousOn
    (mvPolynomial_real_eval_continuous _).continuousOn hboundary B hB' U hUpos z hz
    (hsmall.trans_le (hlo _ hzpos hzroot))
  have hloc : IsLocalMax (fun x => eval x (outerObjective H d U)) b := by
    apply Filter.Eventually.mono (hD.mem_nhds hbD)
    intro x hx
    simp only [eval_outerObjective]
    exact hbm x (subset_closure hx)
  refine ⟨b,hbD,fun i => ?_⟩
  simpa [outerCriticalRealRelations] using outer_max_critical H d (by omega) U hUpos.ne' b hloc i

#print axioms outer_critical_hits_cells_for_all_large_U
end Vienna14

