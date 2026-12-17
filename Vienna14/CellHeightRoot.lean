module
public import Vienna14.OuterHeightPolynomial
public import Vienna14.SamplingHeight
@[expose] public section
noncomputable section
namespace Vienna14
open MvPolynomial
open scoped BigOperators
/-- Roots with arbitrarily large outer variable and convergent heights
force the leading outer coefficient to vanish at the limiting height. -/
theorem leading_height_root (A : Polynomial (Polynomial ℝ)) (hstar : ℝ)
    (hnear : ∀ ε > 0, ∀ B : ℝ, ∃ U ≥ B, ∃ z ∈ Set.Icc (hstar-ε) (hstar+ε),
      Polynomial.eval₂ (Polynomial.evalRingHom z) U A = 0) :
    A.leadingCoeff.eval hstar = 0 := by
  by_contra hne
  have hc : Continuous (A.leadingCoeff.eval) := A.leadingCoeff.continuous
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp
    (isOpen_ne_fun hc continuous_const) hstar hne
  let D := Set.Icc (hstar-ε/2) (hstar+ε/2)
  have hd z (hz : z ∈ D) : A.leadingCoeff.eval z ≠ 0 := by
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    change hstar-ε/2 ≤ z ∧ z ≤ hstar+ε/2 at hz
    constructor <;> linarith [hz.1,hz.2]
  have hD : D.Nonempty := ⟨hstar, by change _ ≤ hstar ∧ hstar ≤ _; constructor <;> linarith⟩
  obtain ⟨B,hB⟩ := compact_uniform_eventually_nonzero_polynomial D isCompact_Icc hD A.natDegree
    (fun z i => (A.coeff i).eval z) (fun i => (A.coeff i).continuous)
    (by simpa only [Polynomial.coeff_natDegree] using hd)
  obtain ⟨U,hU,z,hz,hroot⟩ := hnear (ε/2) (by positivity) B
  apply hB U hU z hz
  change (∑ i ∈ Finset.range (A.natDegree+1), (Polynomial.evalRingHom z) (A.coeff i) * U^i) = 0
  rw [← polynomial_eval₂_coefficients A (Polynomial.evalRingHom z) U]
  exact hroot

theorem compact_cell_height_root {κ : Type*} [Fintype κ] [DecidableEq κ]
    (H : MvPolynomial κ ℝ) (d : ℕ) (hd : H.totalDegree < d-1)
    (K D : Set (κ → ℝ)) (hK : IsCompact K) (hD : IsOpen D) (hDK : D ⊆ K)
    (hboundary : ∀ x ∈ K, x ∉ D → eval x H ≤ 0)
    (z : κ → ℝ) (hz : z ∈ K) (hpos : 0 < eval z H)
    (hmax : ∀ x ∈ K, eval x H ≤ eval z H) :
    (outerHeightPolynomial H d hd).leadingCoeff.eval (eval z H) = 0 := by
  classical
  let R := outerPerturbation (κ := κ) d
  have hRc : Continuous (fun x => eval x R) := mvPolynomial_real_eval_continuous _
  obtain ⟨w,hw,hW⟩ := hK.exists_isMaxOn ⟨z,hz⟩ hRc.abs.continuousOn
  let B₀ := |eval w R|
  have hB₀ : 0 ≤ B₀ := abs_nonneg _
  apply leading_height_root
  intro ε hε B
  let δ := min ε (eval z H / 2)
  have hδ : 0 < δ := lt_min hε (by linarith)
  let U := max B (2*B₀/δ + 1)
  have hUB : B ≤ U := le_max_left _ _
  have hUt : 2*B₀/δ + 1 ≤ U := le_max_right _ _
  have hU : 0 < U := (show 0 < 2*B₀/δ+1 by positivity).trans_le hUt
  have hsmall : 2*(B₀/U) < δ := by
    calc
      2*(B₀/U) = (2*B₀)/U := (mul_div_assoc _ _ _).symm
      _ < δ := (div_lt_iff₀ hU).2 (by
        have hM := mul_le_mul_of_nonneg_right hUt hδ.le
        rw [add_mul,div_mul_cancel₀ _ hδ.ne'] at hM
        linarith)
  have hzpos : 2*(B₀/U) < eval z H := hsmall.trans_le ((min_le_right _ _).trans (by linarith))
  obtain ⟨y,hyK,hyD,hy,hymax⟩ := perturbed_maximum_inside K hK D
    (fun x => eval x H) (fun x => eval x R) (mvPolynomial_real_eval_continuous H).continuousOn
    hRc.continuousOn hboundary B₀ (fun y hy => hW hy) U hU z hz hzpos
  have hyLocal : IsLocalMax (fun x => eval x (outerObjective H d U)) y := by
    apply Filter.Eventually.mono (hD.mem_nhds hyD)
    intro x hx
    simp only [eval_outerObjective]
    exact hymax x (hDK hx)
  refine ⟨U,hUB,eval y H,⟨?_, ?_⟩,
    outerHeightPolynomial_at_max H d hd U hU.ne' y hyLocal⟩
  · have he := hsmall.trans_le (min_le_left _ _)
    linarith
  · linarith [hmax y hyK]

end Vienna14
#print axioms Vienna14.compact_cell_height_root

