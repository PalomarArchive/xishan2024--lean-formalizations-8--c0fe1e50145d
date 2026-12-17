module
public import Vienna14.RationalPowerCoordinates
public import Vienna14.RoundedFirstFailure
public import Mathlib.Data.Finset.Sort
@[expose] public section
namespace Vienna14
open MvPolynomial Polynomial
noncomputable section

theorem outerCoordinatePolynomial_lift_for_actual_model_bound (n k e : ℕ) (U : ℕ) :
    let g := gramPolynomial n e
    let H := reindexedDecisionCellPolynomial n k e g
    let d := manuscriptOuterDegree n k e g
    let hd := reindexedDecisionCellPolynomial_lt_manuscriptOuterDegree n k e g
    ∀ hsep : ((outerWeightedCharpoly H d hd).map (Polynomial.evalRingHom (U:ℝ))).Separable,
    ∀ i, ∃ p : Polynomial ℚ, p.map (Rat.castHom ℝ) = outerCoordinatePolynomial H d hd (U:ℝ) hsep i := by
  intro g H d hd hsep i
  let Q := rationalReindexedCell n k e
  have hQ : MvPolynomial.map (Rat.castHom ℝ) Q = H := rationalReindexedCell_cast n k e
  have hQd : (MvPolynomial.map (Rat.castHom ℝ) Q).totalDegree < d-1 := by rw [hQ]; exact hd
  have hcongr (P R : MvPolynomial (Fin (Fintype.card (ErrorCoord n e))) ℝ) (h : P = R)
      (hp : P.totalDegree < d-1) (hr : R.totalDegree < d-1) :
      outerWeightedCharpoly P d hp = outerWeightedCharpoly R d hr := by subst R; rfl
  have hsepQ : ((outerWeightedCharpoly (MvPolynomial.map (Rat.castHom ℝ) Q) d hQd).map
      (Polynomial.evalRingHom (U:ℝ))).Separable := by rwa [hcongr _ _ hQ _ hd]
  obtain ⟨p,hp⟩ := outerCoordinatePolynomial_rational_lift Q d hQd U hsepQ i
  refine ⟨p,hp.trans ?_⟩
  have Hc (P R : MvPolynomial (Fin (Fintype.card (ErrorCoord n e))) ℝ) (h : P = R)
      (hp : P.totalDegree < d-1) (hr : R.totalDegree < d-1)
      (hsp : ((outerWeightedCharpoly P d hp).map (Polynomial.evalRingHom (U:ℝ))).Separable)
      (hsr : ((outerWeightedCharpoly R d hr).map (Polynomial.evalRingHom (U:ℝ))).Separable) :
      outerCoordinatePolynomial P d hp (U:ℝ) hsp i = outerCoordinatePolynomial R d hr (U:ℝ) hsr i := by
    subst R
    rfl
  exact Hc _ _ hQ _ _ _ _

/-- The actual least-degree/first-separable/height-preserving rounded
finite list for the manuscript problem. Abstract polynomial arithmetic
and the exact cyclic basis are noncomputable; the rational bracket
isolation, midpoint rounding, and Gram filter have executable components.
Select one verified bracket per real root, hence at most the degree. -/
theorem universal_code_iff_manuscript_rounded_ordered_list (n k e : ℕ) (hk : 0 < k) :
    ∃ (L : Finset (ErrorCoord n e → ℤ)) (Lordered : List (ErrorCoord n e → ℤ)),
      (∀ v, v ∈ Lordered ↔ v ∈ L) ∧
      Lordered.length ≤ (manuscriptOuterDegree n k e (gramPolynomial n e)-1)^
        Fintype.card (ErrorCoord n e) ∧
      L.card ≤ (manuscriptOuterDegree n k e (gramPolynomial n e)-1)^
        Fintype.card (ErrorCoord n e) ∧
      (∀ v ∈ L, LinearIndependent ℂ (coordinatesToErrors (fun i => (v i:ℝ)))) ∧
      ((∀ a, LinearIndependent ℂ (coordinatesToErrors a) → correctsCoordinates n k e a) ↔
      ∀ v ∈ L, integerModelRationalCoefficientTest n k e v) := by
  classical
  let g := gramPolynomial n e
  let H₀ := decisionCellPolynomial n k e g
  let M := Fintype.card (ErrorCoord n e)
  let H := reindexedDecisionCellPolynomial n k e g
  let d := manuscriptOuterDegree n k e g
  let hd := reindexedDecisionCellPolynomial_lt_manuscriptOuterDegree n k e g
  obtain ⟨A₀,den,q,hA₀,hden,hA,hq⟩ := manuscript_rational_inputs n k e
  let η := (1+polynomialL1 (A₀.map (Int.castRingHom ℝ)))⁻¹
  let maxR : ℝ := (M:ℝ)*((d:ℝ)+1)
  have hη : 0 < η := by unfold η polynomialL1; positivity
  let start := ⌈8*maxR/η⌉₊+1
  have hstart : 8*maxR/η < (start:ℝ) := by
    unfold start
    push_cast
    linarith [Nat.le_ceil (8*maxR/η)]
  obtain ⟨U,hscan,hStart,hU,hsep,_,_⟩ :=
    manuscript_first_outer_parameter_hits_every_decision_cell n k e g 1 (by norm_num)
      A₀ hA₀ den hA q hq start hstart
  choose p hp using outerCoordinatePolynomial_lift_for_actual_model_bound n k e U hsep
  let p' (i : ErrorCoord n e) := p (Fintype.equivFin (ErrorCoord n e) i)
  let χ : Polynomial ℝ := (q U).map (Rat.castHom ℝ)
  have hm : χ.Monic := by unfold χ; rw [hq U]; exact (outerWeightedCharpoly_monic H d hd).map _
  let K : ℝ := 1+(H₀.totalDegree:ℝ)*modelPolynomialL1 H₀
  let ell := ⌈8*K/η⌉₊
  have hK : 0 < K := by unfold K modelPolynomialL1; positivity
  have hell : 0 < (ell:ℝ) := (by positivity : 0 < 8*K/η).trans_le (Nat.le_ceil _)
  have hscale : (H₀.totalDegree:ℝ)*modelPolynomialL1 H₀/(ell:ℝ) ≤ η/8 := by
    have h := (div_le_iff₀ hη).mp (Nat.le_ceil (8*K/η))
    rw [div_le_iff₀ hell]
    unfold K at h
    linarith only [h]
  let A := 2+polynomialL1 χ
  let J := 1+∑ i, polynomialValueBound ((p' i).map (Rat.castHom ℝ)).derivative A
  have hApos : 0 ≤ A := by unfold A polynomialL1; positivity
  have hJ : 0 < J := by unfold J polynomialValueBound; positivity
  obtain ⟨ε,hε0,hε⟩ := exists_rat_btwn (show (0:ℝ) < min (4*(ell:ℝ)*J)⁻¹ 1 by positivity)
  have hεq : (0:ℚ) < ε := by exact_mod_cast hε0
  obtain ⟨U',hscan',_,_,hsep',hqsep',hcover'⟩ :=
    manuscript_first_outer_parameter_hits_every_decision_cell n k e g ε hεq
      A₀ hA₀ den hA q hq start hstart
  have hUU : U' = U := Option.some.inj (hscan'.symm.trans hscan)
  subst U'
  have hmQ : (q U).Monic := Polynomial.monic_map_iff.mp hm
  let pbracket (α : ℝ) : ℚ × ℚ :=
    if hα : χ.eval α = 0 then Classical.choose
      (executableRationalRootIsolation_covers (q U) hqsep' hmQ ε hεq α hα)
    else (0,0)
  let brackets := χ.roots.toFinset.image pbracket
  let L := roundedIndependentModels n e p' ell brackets (executableGramModel n e)
  have hχdegree : χ.natDegree = (d-1)^M := by
    unfold χ
    rw [hq U, (outerWeightedCharpoly_monic H d hd).natDegree_map,
      outerWeightedCharpoly_natDegree]
  let rootOrder := χ.roots.toFinset.sort (· ≤ ·)
  let Lordered := (rootOrder.map (fun α => roundedRationalBracketModel p' ell (pbracket α))).filter
    (fun v => decide (executableGramModel n e v ≠ 0))
  refine ⟨L,Lordered,?_,?_,?_,?_,?_⟩
  · intro v
    unfold Lordered L brackets rootOrder roundedIndependentModels
    simp only [List.mem_filter,List.mem_map,Finset.mem_filter,Finset.mem_image,Finset.mem_sort,decide_eq_true_eq]
    exact ⟨fun ⟨⟨u,hu,he⟩,hs⟩ => ⟨⟨pbracket u,⟨u,hu,rfl⟩,he⟩,hs⟩,
      fun ⟨⟨b,⟨u,hu,hb⟩,he⟩,hs⟩ => ⟨⟨u,hu,by rw [hb]; exact he⟩,hs⟩⟩
  · unfold Lordered rootOrder
    have hlen := List.length_filter_le (fun v => decide (executableGramModel n e v ≠ 0))
      ((χ.roots.toFinset.sort (· ≤ ·)).map (fun α => roundedRationalBracketModel p' ell (pbracket α)))
    rw [List.length_map,Finset.length_sort] at hlen
    exact hlen.trans ((Multiset.toFinset_card_le χ.roots).trans
      ((Polynomial.card_roots' χ).trans_eq hχdegree))
  · have hcards := (roundedIndependentModels_card n e p' ell brackets (executableGramModel n e)).trans
      (Finset.card_image_le.trans ((Multiset.toFinset_card_le (m := χ.roots)).trans (Polynomial.card_roots' χ)))
    exact hcards.trans_eq hχdegree
  · intro v hv
    have hne : executableGramModel n e v ≠ 0 := (Finset.mem_filter.mp hv).2
    apply (gramPolynomial_ne_zero_iff n e _).mp
    rw [← executableGramModel_eq]
    exact_mod_cast hne
  have hcovers (a : ErrorCoord n e → ℝ) (ha : a ∈ decisionPositiveSet n k e g) :
      ∃ b ∈ brackets, JoinedIn (decisionPositiveSet n k e g) a
        (fun i => (roundedRationalBracketModel p' ell b i:ℝ)/(ell:ℝ)) := by
    obtain ⟨α,hα,hjoin,hheight,_⟩ := hcover' a ha
    let b := pbracket α
    have hb₁ : α ∈ χ.roots.toFinset := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hm.ne_zero).mpr hα)
    have hb : b ∈ brackets := Finset.mem_image.mpr ⟨α,hb₁,rfl⟩
    have hs := Classical.choose_spec
      (executableRationalRootIsolation_covers (q U) hqsep' hmQ ε hεq α hα)
    have hb_eq : b = Classical.choose
      (executableRationalRootIsolation_covers (q U) hqsep' hmQ ε hεq α hα) := by
      unfold b pbracket
      rw [dite_eq_left hα]
    rw [← hb_eq] at hs
    obtain ⟨_,hmem,hwidth,_⟩ := hs
    have hp' (i : ErrorCoord n e) : (p' i).map (Rat.castHom ℝ) =
        outerCoordinatePolynomial H d hd (U:ℝ) hsep' (Fintype.equivFin (ErrorCoord n e) i) := hp _
    have heq :
        (fun i => ((p' i).map (Rat.castHom ℝ)).eval α) =
          fun i => (outerCoordinatePolynomial H d hd (U:ℝ) hsep'
            (Fintype.equivFin (ErrorCoord n e) i)).eval α := by
      funext i
      rw [hp' i]
    have hjoin' : JoinedIn (decisionPositiveSet n k e g) a
        (fun i => ((p' i).map (Rat.castHom ℝ)).eval α) := by rw [heq]; exact hjoin
    have hh : η/2 < MvPolynomial.eval (fun i => ((p' i).map (Rat.castHom ℝ)).eval α) H₀ := by
      rw [heq]
      exact hheight
    have hw : (b.2:ℝ)-(b.1:ℝ) ≤ (ε:ℝ) := by exact_mod_cast hwidth
    have hW := hw.trans (le_of_lt hε)
    have hs := rounded_rational_bracket_same_decision_cell n k e g p' ell
      (by exact_mod_cast hell) χ hm α η hη hα b hmem
      ⟨hW.trans (min_le_left _ _), hW.trans (min_le_right _ _)⟩ hscale
      hjoin'.target_mem hh
    exact ⟨b,hb,hjoin'.trans hs⟩
  exact (corrects_all_iff_rounded_models_executable_gram n k e hk p' ell
    (by exact_mod_cast hell) brackets hcovers).trans
      (by simp_rw [integerModelRationalCoefficientTest_iff_corrects n k e hk]; rfl)

theorem universal_code_iff_manuscript_rounded_bounded_list (n k e : ℕ) (hk : 0 < k) :
    ∃ L : Finset (ErrorCoord n e → ℤ),
      L.card ≤ (manuscriptOuterDegree n k e (gramPolynomial n e)-1)^
        Fintype.card (ErrorCoord n e) ∧
      (∀ v ∈ L, LinearIndependent ℂ (coordinatesToErrors (fun i => (v i:ℝ)))) ∧
      ((∀ a, LinearIndependent ℂ (coordinatesToErrors a) → correctsCoordinates n k e a) ↔
      ∀ v ∈ L, integerModelRationalCoefficientTest n k e v) := by
  obtain ⟨L,_,_,_,hcard,hind,hcorrect⟩ := universal_code_iff_manuscript_rounded_ordered_list n k e hk
  exact ⟨L,hcard,hind,hcorrect⟩

#print axioms universal_code_iff_manuscript_rounded_ordered_list
#print axioms universal_code_iff_manuscript_rounded_bounded_list
end
end Vienna14
