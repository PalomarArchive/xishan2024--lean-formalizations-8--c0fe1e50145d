module
public import Vienna14.ExecutableOuterHeightData
public import Vienna14.ExecutableOuterNumbers
public import Vienna14.ExecutableRoundedRepresentativeList
public import Vienna14.OuterHeightRename
public import Vienna14.ExecutableReindexedCoverage
@[expose] public section
namespace Vienna14
open Polynomial MvPolynomial

def assemblerSparseDegree {M : ℕ} (H : RatMvTable (Fin M)) : ℕ :=
  H.support.sup fun u => ∑ i, u i

def assemblerSparseNorm {M : ℕ} (H : RatMvTable (Fin M)) : ℚ :=
  ∑ u ∈ H.support, |(H.coeff u).coeff 0|

theorem assemblerSparseDegree_eq {M : ℕ} {H : RatMvTable (Fin M)}
    {P : MvPolynomial (Fin M) ℚ} (hH : H.Agrees (MvPolynomial.map Polynomial.C P)) :
    assemblerSparseDegree H = P.totalDegree := by
  unfold assemblerSparseDegree MvPolynomial.totalDegree
  rw [hH.1,MvPolynomial.support_map_of_injective _ Polynomial.C_injective]
  congr 1
  ext u
  rw [Finsupp.sum_fintype _ _ (by simp)]

theorem assemblerSparseNorm_cast {M : ℕ} {H : RatMvTable (Fin M)}
    {P : MvPolynomial (Fin M) ℚ} (hH : H.Agrees (MvPolynomial.map Polynomial.C P)) :
    (assemblerSparseNorm H : ℝ) = modelPolynomialL1 (MvPolynomial.map (Rat.castHom ℝ) P) := by
  unfold assemblerSparseNorm modelPolynomialL1
  have he : H.support = P.support := hH.1.trans
    (MvPolynomial.support_map_of_injective _ Polynomial.C_injective)
  simp only [he,MvPolynomial.support_map_of_injective _ (Rat.castHom ℝ).injective]
  push_cast
  apply Finset.sum_congr rfl
  intro u hu
  rw [hH.2 u (he.symm ▸ hu), MvPolynomial.coeff_map, MvPolynomial.coeff_map,Polynomial.coeff_C,ite_eq_left rfl]
  rfl

theorem assemblerModelPolynomialL1_renameEquiv {ι κ : Type*} (E : ι ≃ κ)
    (P : MvPolynomial ι ℝ) :
    modelPolynomialL1 (MvPolynomial.rename E P) = modelPolynomialL1 P := by
  classical
  unfold modelPolynomialL1
  rw [MvPolynomial.support_rename_of_injective E.injective,Finset.sum_image]
  · exact Finset.sum_congr rfl (fun i _ => congrArg abs (MvPolynomial.coeff_rename_mapDomain _ E.injective _ _))
  · intro a _ b _ hab
    exact (Finsupp.mapDomain_injective E.injective) hab

theorem executableCriticalRelation_bounded {M : ℕ} {H : RatMvTable (Fin M)}
    {P : MvPolynomial (Fin M) ℚ} (hH : H.Agrees (MvPolynomial.map Polynomial.C P))
    (d U : ℕ) (hd : P.totalDegree < d-1) : ∀ i, (executableCriticalRelation H d U i).Bounded (d-1) := by
  intro i
  apply RatMvTable.bounded_of_agrees (executableCriticalRelation_agrees hH d U i)
  apply (totalDegree_add _ _).trans_lt
  rw [max_lt_iff,totalDegree_one]
  refine ⟨by omega,(totalDegree_mul _ _).trans_lt ?_⟩
  rw [totalDegree_C,zero_add]
  exact ((totalDegree_pderiv_le_ring _ i).trans (totalDegree_map_le_generic _ _)).trans_lt hd

/-- Computable outer sampler from H. E only maps finite coordinate labels
back to the structured error indices. Every remaining premise is a proof
that is erased during execution. -/
def executableRoundedListFromH {M : ℕ} (n e : ℕ) (E : ErrorCoord n e ≃ Fin M)
    (H : RatMvTable (Fin M)) (hs : 0 < assemblerSparseDegree H + 2 - 1)
    (hg : ∀ i, (executableSymbolicOuterRelation H (assemblerSparseDegree H+2) i).Bounded
      (assemblerSparseDegree H+2-1))
    (hp : ∀ U i, (executableCriticalRelation H (assemblerSparseDegree H+2) U i).Bounded
      (assemblerSparseDegree H+2-1))
    (hsep : let d := assemblerSparseDegree H+2
      let T := executableOuterHeightData H d hg
      let q := executableOuterSpecialization H d hg
      ∀ U, firstOuterParameter (M := M) d (manuscriptStartExecutable M d T.1) q = some U →
        (q U).Separable) : List (ErrorCoord n e → ℤ) :=
  let d := assemblerSparseDegree H+2
  let T := executableOuterHeightData H d hg
  let q := executableOuterSpecialization H d hg
  match h : firstOuterParameter (M := M) d (manuscriptStartExecutable M d T.1) q with
  | none => []
  | some U =>
    let p := executableOuterCoordinatePolynomial H d U hs (hp U)
    let ell := manuscriptRoundScaleExecutable (assemblerSparseDegree H) (assemblerSparseNorm H) T.1
    let ε := manuscriptBracketWidthExecutable (q U) p ell
    executableRoundedRepresentativeList n e (fun i => p (E i)) ell (q U) (hsep U h) ε


theorem executableRoundedListFromActualH_spec (n k e : ℕ) (hk : 0 < k)
    (E : ErrorCoord n e ≃ Fin (Fintype.card (ErrorCoord n e)))
    (Htab : RatMvTable (Fin (Fintype.card (ErrorCoord n e))))
    (hH : Htab.Agrees (MvPolynomial.map Polynomial.C (rename E (rationalDecisionCell n k e)))) :
    let d := assemblerSparseDegree Htab + 2
    ∃ (hs : 0 < d-1)
      (hg : ∀ i, (executableSymbolicOuterRelation Htab d i).Bounded (d-1))
      (hp : ∀ U i, (executableCriticalRelation Htab d U i).Bounded (d-1))
      (hsep : let T := executableOuterHeightData Htab d hg
        let q := executableOuterSpecialization Htab d hg
        ∀ U, firstOuterParameter (M := Fintype.card (ErrorCoord n e)) d
          (manuscriptStartExecutable (Fintype.card (ErrorCoord n e)) d T.1) q = some U →
          (q U).Separable),
      let L := executableRoundedListFromH n e E Htab hs hg hp hsep
      L.length ≤ (manuscriptOuterDegree n k e (gramPolynomial n e)-1)^
        Fintype.card (ErrorCoord n e) ∧
      (∀ v ∈ L, LinearIndependent ℂ (coordinatesToErrors (fun i => (v i:ℝ)))) ∧
      ((∀ a, LinearIndependent ℂ (coordinatesToErrors a) → correctsCoordinates n k e a) ↔
      L.all (executableIntegerModelTest n k e) = true) := by
  classical
  intro d
  let g := gramPolynomial n e
  let H₀ := decisionCellPolynomial n k e g
  let M := Fintype.card (ErrorCoord n e)
  let H := rename E H₀
  let P := rename E (rationalDecisionCell n k e)
  have hPc : MvPolynomial.map (Rat.castHom ℝ) P = H := by
    unfold P H H₀ g
    rw [map_rename,rationalDecisionCell_cast]
  have hHrename : H = rename E H₀ := rfl
  have hHd : H.totalDegree < manuscriptOuterDegree n k e g-1 :=
    (totalDegree_rename_le E _).trans_lt (decisionCellPolynomial_lt_manuscriptOuterDegree n k e g)
  have hD : assemblerSparseDegree Htab = H₀.totalDegree := by
    rw [assemblerSparseDegree_eq hH,← totalDegree_rat_cast P,hPc,hHrename]
    exact totalDegree_renameEquiv E H₀
  have hd : d = manuscriptOuterDegree n k e g := congrArg (·+2) hD
  have hPO : P.totalDegree < d-1 := by rw [← assemblerSparseDegree_eq hH]; dsimp [d]; omega
  have hPR : (MvPolynomial.map (Rat.castHom ℝ) P).totalDegree < d-1 := by
    rw [totalDegree_rat_cast]; exact hPO
  have hs : 0 < d-1 := by dsimp [d]; omega
  let hg := executableSymbolicOuterRelation_bounded hH d hPO
  let hp (U : ℕ) := executableCriticalRelation_bounded hH d U hPO
  let T := executableOuterHeightData Htab d hg
  let q := executableOuterSpecialization Htab d hg
  let A₀ := T.1
  let den := T.2
  obtain ⟨hA₀,hden,hAraw⟩ := executableOuterHeightData_spec hH d hPO hg hPR
  have hA : A₀.map (Int.castRingHom ℝ) = Polynomial.C (den:ℝ) *
      (outerHeightPolynomial H₀ (manuscriptOuterDegree n k e g)
        (decisionCellPolynomial_lt_manuscriptOuterDegree n k e g)).leadingCoeff := by
    have he (R S : MvPolynomial (Fin M) ℝ) (hRS : R=S)
        (a b : ℕ) (hab : a=b) (ha : R.totalDegree < a-1) (hb : S.totalDegree < b-1) :
        outerHeightPolynomial R a ha = outerHeightPolynomial S b hb := by subst S; subst b; rfl
    have hh : (MvPolynomial.map (Rat.castHom ℝ) P) = rename E H₀ := hPc.trans hHrename
    have hr : (rename E H₀).totalDegree < manuscriptOuterDegree n k e g-1 := by
      exact (totalDegree_rename_le _ _).trans_lt (decisionCellPolynomial_lt_manuscriptOuterDegree n k e g)
    rw [he _ _ hh _ _ hd _ hr, outerHeightPolynomial_rename E H₀ _
      (decisionCellPolynomial_lt_manuscriptOuterDegree n k e g) hr] at hAraw
    exact hAraw
  have hq : ∀ u, (q u).map (Rat.castHom ℝ) =
        (outerWeightedCharpoly H (manuscriptOuterDegree n k e g)
          hHd).map
          (Polynomial.evalRingHom (u:ℝ)) := by
    intro u
    have he := executableOuterSpecialization_cast hH d hPO hg hPR u
    rw [he]
    congr 1
    have aux (R S : MvPolynomial (Fin M) ℝ) (hRS : R=S)
        (a b : ℕ) (hab : a=b) (ha : R.totalDegree < a-1) (hb : S.totalDegree < b-1) :
        outerWeightedCharpoly R a ha = outerWeightedCharpoly S b hb := by subst S; subst b; rfl
    exact aux _ _ hPc _ _ hd _ _
  let η := (1+polynomialL1 (A₀.map (Int.castRingHom ℝ)))⁻¹
  let maxR : ℝ := (M:ℝ)*((d:ℝ)+1)
  have hη : 0 < η := by unfold η polynomialL1; positivity
  let start := manuscriptStartExecutable M d A₀
  have hstart : 8*maxR/η < (start:ℝ) := by
    unfold start
    rw [manuscriptStartExecutable_eq]
    push_cast
    linarith [Nat.le_ceil (8*maxR/η)]
  have hstart' : 8*((M:ℝ)*((manuscriptOuterDegree n k e g:ℝ)+1))/η < (start:ℝ) := by
    rw [← hd]
    exact hstart
  obtain ⟨U,hscan,hStart,hU,hsep,hqsep,_⟩ :=
    manuscript_first_outer_parameter_hits_every_reindexed_cell n k e E g 1 (by norm_num)
      A₀ hA₀ den hA q hq start hstart'
  rw [← hd] at hscan
  have hsepP : ∀ u, firstOuterParameter (M := M) d start q = some u → (q u).Separable := by
    intro u hu
    rw [← Option.some.inj (hscan.symm.trans hu)]
    exact hqsep
  let p := executableOuterCoordinatePolynomial Htab d U hs (hp U)
  have hpCast (i : Fin M) : (p i).map (Rat.castHom ℝ) =
      outerCoordinatePolynomial H (manuscriptOuterDegree n k e g)
        hHd (U:ℝ) hsep i := by
    have hsP : ((outerWeightedCharpoly (MvPolynomial.map (Rat.castHom ℝ) P) d hPR).map
        (Polynomial.evalRingHom (U:ℝ))).Separable := by
      rw [← executableOuterSpecialization_cast hH d hPO hg hPR U]
      exact hqsep.map
    rw [executableOuterCoordinatePolynomial_cast P Htab hH d U hPR hs (hp U) hsP]
    have aux (R S : MvPolynomial (Fin M) ℝ) (hRS : R=S) (a b : ℕ) (hab : a=b)
        (ha : R.totalDegree < a-1) (hb : S.totalDegree < b-1)
        (hsa : ((outerWeightedCharpoly R a ha).map (Polynomial.evalRingHom (U:ℝ))).Separable)
        (hsb : ((outerWeightedCharpoly S b hb).map (Polynomial.evalRingHom (U:ℝ))).Separable) :
        outerCoordinatePolynomial R a ha (U:ℝ) hsa i =
          outerCoordinatePolynomial S b hb (U:ℝ) hsb i := by subst S; subst b; rfl
    exact aux _ _ hPc _ _ hd _ _ _ _
  let p' (i : ErrorCoord n e) := p (E i)
  let χ : Polynomial ℝ := (q U).map (Rat.castHom ℝ)
  have hm : χ.Monic := by unfold χ; rw [hq U]; exact (outerWeightedCharpoly_monic H _ _).map _
  have hnorm : (assemblerSparseNorm Htab : ℝ) = modelPolynomialL1 H₀ := by
    rw [assemblerSparseNorm_cast hH,hPc,hHrename,assemblerModelPolynomialL1_renameEquiv]
  let ell := manuscriptRoundScaleExecutable (assemblerSparseDegree Htab) (assemblerSparseNorm Htab) A₀
  let K : ℝ := 1+(H₀.totalDegree:ℝ)*modelPolynomialL1 H₀
  have heqEll : ell = ⌈8*K/η⌉₊ := by
    unfold ell
    rw [manuscriptRoundScaleExecutable_eq,hD,hnorm]
  have hK : 0 < K := by unfold K modelPolynomialL1; positivity
  have hell : 0 < (ell:ℝ) := by
    rw [heqEll]
    exact (by positivity : 0 < 8*K/η).trans_le (Nat.le_ceil _)
  have hscale : (H₀.totalDegree:ℝ)*modelPolynomialL1 H₀/(ell:ℝ) ≤ η/8 := by
    rw [heqEll]
    have h := (div_le_iff₀ hη).mp (Nat.le_ceil (8*K/η))
    rw [div_le_iff₀ (heqEll ▸ hell)]
    unfold K at h
    linarith only [h]
  let A := 2+polynomialL1 χ
  let J := 1+∑ i, polynomialValueBound ((p' i).map (Rat.castHom ℝ)).derivative A
  have hApos : 0 ≤ A := by unfold A polynomialL1; positivity
  have hJ : 0 < J := by unfold J polynomialValueBound; positivity
  let ε := manuscriptBracketWidthExecutable (q U) p ell
  have hJcast : (manuscriptCoordinateBoundExecutable (q U) p : ℝ) = J := by
    rw [manuscriptCoordinateBoundExecutable_cast]
    unfold J A p' χ
    congr 1
    exact (Equiv.sum_comp E (fun i => polynomialValueBound ((p i).map (Rat.castHom ℝ)).derivative
      (2+polynomialL1 ((q U).map (Rat.castHom ℝ))))).symm
  have hεcast : (ε:ℝ) = min (4*(ell:ℝ)*J)⁻¹ 1 / 2 := by
    unfold ε manuscriptBracketWidthExecutable
    push_cast
    rw [hJcast]
  have hηε : 0 < min (4*(ell:ℝ)*J)⁻¹ 1 := by positivity
  have hεq : (0:ℚ) < ε := by
    have h : 0 < (ε:ℝ) := by rw [hεcast]; positivity
    exact_mod_cast h
  have hε : (ε:ℝ) < min (4*(ell:ℝ)*J)⁻¹ 1 := by rw [hεcast]; linarith
  obtain ⟨U',hscan',_,_,hsep',hqsep',hcover'⟩ :=
    manuscript_first_outer_parameter_hits_every_reindexed_cell n k e E g ε hεq
      A₀ hA₀ den hA q hq start hstart'
  rw [← hd] at hscan'
  have hUU : U' = U := Option.some.inj (hscan'.symm.trans hscan)
  subst U'
  have hmQ : (q U).Monic := Polynomial.monic_map_iff.mp hm
  let orderedBrackets := executableOrderedRootIsolation (q U) hqsep' ε
  let brackets := orderedBrackets.toFinset
  let L := executableRoundedRepresentativeList n e p' ell (q U) hqsep' ε
  have hL : executableRoundedListFromH n e E Htab hs hg hp hsepP = L := by
    unfold executableRoundedListFromH
    dsimp only
    split
    · rename_i h
      cases hscan.symm.trans h
    · rename_i u hu
      have he := Option.some.inj (hscan.symm.trans hu)
      subst u
      rfl
  have hχdegree : (q U).natDegree = (manuscriptOuterDegree n k e g-1)^M := by
    rw [← hmQ.natDegree_map (Rat.castHom ℝ),hq U,
      (outerWeightedCharpoly_monic H _ _).natDegree_map,outerWeightedCharpoly_natDegree]
  have hmem (v : ErrorCoord n e → ℤ) :
      v ∈ L ↔ v ∈ roundedIndependentModels n e p' ell brackets (executableGramModel n e) := by
    simp only [L,executableRoundedRepresentativeList,roundedIndependentModels,brackets,orderedBrackets,
      List.mem_filter,List.mem_map,List.mem_toFinset,Finset.mem_filter,Finset.mem_image,decide_eq_true_eq]
  refine ⟨hs,hg,hp,hsepP,?_⟩
  rw [hL]
  refine ⟨?_,?_,?_⟩
  · unfold L executableRoundedRepresentativeList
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
    obtain ⟨b,hb,hmem',hwidth,_⟩ :=
      executableOrderedRootIsolation_covers (q U) hqsep' hmQ ε hεq α hα
    have hb' : b ∈ brackets := List.mem_toFinset.mpr hb
    have hp' (i : ErrorCoord n e) : (p' i).map (Rat.castHom ℝ) =
        outerCoordinatePolynomial H (manuscriptOuterDegree n k e g)
          hHd (U:ℝ) hsep'
          (E i) := by
      unfold p'
      exact hpCast (E i)
    have heq :
        (fun i => ((p' i).map (Rat.castHom ℝ)).eval α) =
          fun i => (outerCoordinatePolynomial H (manuscriptOuterDegree n k e g)
            hHd (U:ℝ) hsep'
            (E i)).eval α := by
      funext i
      rw [hp' i]
    have hjoin' : JoinedIn (decisionPositiveSet n k e g) a
        (fun i => ((p' i).map (Rat.castHom ℝ)).eval α) := by rw [heq]; exact hjoin
    have hh : η/2 < MvPolynomial.eval (fun i => ((p' i).map (Rat.castHom ℝ)).eval α) H₀ := by
      rw [heq]
      exact hheight
    have hw : (b.2:ℝ)-(b.1:ℝ) ≤ (ε:ℝ) := by exact_mod_cast hwidth
    have hW := hw.trans (le_of_lt hε)
    have hs' := rounded_rational_bracket_same_decision_cell n k e g p' ell
      (by exact_mod_cast hell) χ hm α η hη hα b hmem'
      ⟨hW.trans (min_le_left _ _), hW.trans (min_le_right _ _)⟩ hscale
      hjoin'.target_mem hh
    exact ⟨b,hb',hjoin'.trans hs'⟩
  refine (corrects_all_iff_rounded_models_executable_gram n k e hk p' ell
    (by exact_mod_cast hell) brackets hcovers).trans ?_
  rw [List.all_eq_true]
  constructor
  · intro hs v hv
    exact (executableIntegerModelTest_iff n k e hk v).mpr (hs v ((hmem v).mp hv))
  · intro hs v hv
    exact (executableIntegerModelTest_iff n k e hk v).mp (hs v ((hmem v).mpr hv))

#print axioms executableRoundedListFromActualH_spec
end Vienna14
