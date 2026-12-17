module
public import Vienna14.OuterSamplingTail
public import Vienna14.IntegerHeightRoot
public import Vienna14.LeastEvenDecisionDegree
public section
noncomputable section
namespace Vienna14
open MvPolynomial

/-- Explicit quantitative bound for every positive decision component.
The denominator-cleared leading height polynomial is supplied with its
exact specialization identity; no implicit root minimum is used. -/
theorem exact_manuscript_height_cell_margin (n k e : ℕ)
    (g : MvPolynomial (ErrorCoord n e) ℝ)
    (A0 : Polynomial ℤ) (hA0 : A0 ≠ 0)
    (den : ℝ)
    (hA : A0.map (Int.castRingHom ℝ) = Polynomial.C den *
      (outerHeightPolynomial (decisionCellPolynomial n k e g) (manuscriptOuterDegree n k e g)
        (decisionCellPolynomial_lt_manuscriptOuterDegree n k e g)).leadingCoeff) :
    let η := (1 + polynomialL1 (A0.map (Int.castRingHom ℝ)))⁻¹
    let B := (Fintype.card (ErrorCoord n e):ℝ)*((manuscriptOuterDegree n k e g:ℝ)+1)
    ∀ U > 8*B/η, ∀ a ∈ decisionPositiveSet n k e g,
      ∃ x : ErrorCoord n e → ℝ, JoinedIn (decisionPositiveSet n k e g) a x ∧
        η/2 < eval x (decisionCellPolynomial n k e g) ∧
        ∀ i, x i ^ (manuscriptOuterDegree n k e g - 1) =
          eval x (outerCriticalRealRelations (decisionCellPolynomial n k e g)
            (manuscriptOuterDegree n k e g) U i) := by
  intro η B U hU a ha
  let H := decisionCellPolynomial n k e g
  let d := manuscriptOuterDegree n k e g
  have hd : H.totalDegree < d - 1 := decisionCellPolynomial_lt_manuscriptOuterDegree n k e g
  have hη : 0 < η := by
    unfold η polynomialL1
    positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hUpos : 0 < U := (by positivity : 0 ≤ 8*B/η).trans_lt hU
  have hsmall : 2*(B/U) < η/2 := by
    have h := (div_lt_iff₀ hη).mp hU
    rw [← mul_div_assoc, div_lt_iff₀ hUpos]
    nlinarith only [h,hB]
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
  have hzroot' : (A0.map (Int.castRingHom ℝ)).eval (eval z H) = 0 := by
    rw [hA, Polynomial.eval_mul, Polynomial.eval_C]
    change den * (outerHeightPolynomial H d hd).leadingCoeff.eval (eval z H) = 0
    rw [hzroot,mul_zero]
  have hzbound : η ≤ eval z H := integer_height_root_bound A0 hA0 _ hzpos hzroot'
  have hB' (x : ErrorCoord n e → ℝ) (hx : x ∈ K) : |eval x (outerPerturbation d)| ≤ B :=
    outerPerturbation_bound _ _ (decisionCellClosure_unitCube n k e g a x hx)
  obtain ⟨b,hbK,hbD,hb,hbm⟩ := perturbed_maximum_inside K hK D
    (fun x => eval x H) (fun x => eval x (outerPerturbation d))
    (mvPolynomial_real_eval_continuous H).continuousOn
    (mvPolynomial_real_eval_continuous _).continuousOn hboundary B hB' U hUpos z hz
    (hsmall.trans_le (by linarith only [hzbound,hη]))
  have hloc : IsLocalMax (fun x => eval x (outerObjective H d U)) b := by
    apply Filter.Eventually.mono (hD.mem_nhds hbD)
    intro x hx
    simp only [eval_outerObjective]
    exact hbm x (subset_closure hx)
  refine ⟨b,hbD,by linarith only [hb,hsmall,hzbound],fun i => ?_⟩
  simpa [outerCriticalRealRelations] using outer_max_critical H d (by omega) U hUpos.ne' b hloc i

#print axioms exact_manuscript_height_cell_margin
end Vienna14

