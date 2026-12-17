module
public import Vienna14.ManuscriptRoundedBound
public import Vienna14.OrderedRootScanSound
public import Vienna14.ExecutableCodeObjective
@[expose] public section
namespace Vienna14
open MvPolynomial Polynomial

def executableRoundedRepresentativeList (n e : ℕ) (p : ErrorCoord n e → ℚ[X])
    (ell : ℕ) (q : ℚ[X]) (hq : q.Separable) (ε : ℚ) : List (ErrorCoord n e → ℤ) :=
  ((executableOrderedRootIsolation q hq ε).map (roundedRationalBracketModel p ell)).filter
    (fun v => decide (executableGramModel n e v ≠ 0))

theorem executableRoundedRepresentativeList_spec (n k e : ℕ) (hk : 0 < k) :
    ∃ (q : ℚ[X]) (hq : q.Separable) (p : ErrorCoord n e → ℚ[X]) (ell : ℕ) (ε : ℚ),
      let L := executableRoundedRepresentativeList n e p ell q hq ε
      L.length ≤ (manuscriptOuterDegree n k e (gramPolynomial n e)-1)^
        Fintype.card (ErrorCoord n e) ∧
      (∀ v ∈ L, LinearIndependent ℂ (coordinatesToErrors (fun i => (v i:ℝ)))) ∧
      ((∀ a, LinearIndependent ℂ (coordinatesToErrors a) → correctsCoordinates n k e a) ↔
      L.all (executableIntegerModelTest n k e) = true) := by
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
  let orderedBrackets := executableOrderedRootIsolation (q U) hqsep' ε
  let brackets := orderedBrackets.toFinset
  let L := executableRoundedRepresentativeList n e p' ell (q U) hqsep' ε
  have hχdegree : (q U).natDegree = (d-1)^M := by
    rw [← hmQ.natDegree_map (Rat.castHom ℝ),hq U,
      (outerWeightedCharpoly_monic H d hd).natDegree_map,outerWeightedCharpoly_natDegree]
  have hmem (v : ErrorCoord n e → ℤ) :
      v ∈ L ↔ v ∈ roundedIndependentModels n e p' ell brackets (executableGramModel n e) := by
    simp only [L,executableRoundedRepresentativeList,roundedIndependentModels,brackets,orderedBrackets,
      List.mem_filter,List.mem_map,List.mem_toFinset,Finset.mem_filter,Finset.mem_image,decide_eq_true_eq]
  refine ⟨q U,hqsep',p',ell,ε,?_,?_,?_⟩
  · unfold executableRoundedRepresentativeList
    exact (List.length_filter_le _ _).trans (by
      rw [List.length_map,← hχdegree]
      exact executableOrderedRootIsolation_length _ hqsep' ε hεq)
  · intro v hv
    have hne : executableGramModel n e v ≠ 0 := (Finset.mem_filter.mp ((hmem v).mp hv)).2
    apply (gramPolynomial_ne_zero_iff n e _).mp
    rw [← executableGramModel_eq]
    exact_mod_cast hne
  have hcovers (a : ErrorCoord n e → ℝ) (ha : a ∈ decisionPositiveSet n k e g) :
      ∃ b ∈ brackets, JoinedIn (decisionPositiveSet n k e g) a
        (fun i => (roundedRationalBracketModel p' ell b i:ℝ)/(ell:ℝ)) := by
    obtain ⟨α,hα,hjoin,hheight,_⟩ := hcover' a ha
    obtain ⟨b,hb,hmem,hwidth,_⟩ :=
      executableOrderedRootIsolation_covers (q U) hqsep' hmQ ε hεq α hα
    have hb' : b ∈ brackets := List.mem_toFinset.mpr hb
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
    exact ⟨b,hb',hjoin'.trans hs⟩
  refine (corrects_all_iff_rounded_models_executable_gram n k e hk p' ell
    (by exact_mod_cast hell) brackets hcovers).trans ?_
  rw [List.all_eq_true]
  constructor
  · intro hs v hv
    exact (executableIntegerModelTest_iff n k e hk v).mpr (hs v ((hmem v).mp hv))
  · intro hs v hv
    exact (executableIntegerModelTest_iff n k e hk v).mp (hs v ((hmem v).mpr hv))

#print axioms executableRoundedRepresentativeList_spec
end Vienna14
