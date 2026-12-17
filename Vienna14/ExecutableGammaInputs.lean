module
public import Vienna14.ExecutableGammaMatrix
@[expose] public section
namespace Vienna14
open Polynomial MvPolynomial
open scoped BigOperators

theorem gammaNestHom_C {κ ι R : Type*} [CommRing R] (c : R) :
    gammaNestHom κ ι R (MvPolynomial.C c) = MvPolynomial.C (MvPolynomial.C c) := by
  change sumRingEquiv R ι κ (rename Sum.swap (MvPolynomial.C c)) = _
  simp

theorem gammaNestHom_frame {κ ι R : Type*} [CommRing R] (i : ι) :
    gammaNestHom κ ι R (MvPolynomial.X (.inr i)) = MvPolynomial.X i := by
  change sumRingEquiv R ι κ (rename Sum.swap (MvPolynomial.X (.inr i))) = _
  simp

theorem gammaNestHom_error {κ ι R : Type*} [CommRing R] (i : κ) :
    gammaNestHom κ ι R (MvPolynomial.X (.inl i)) = MvPolynomial.C (MvPolynomial.X i) := by
  change sumRingEquiv R ι κ (rename Sum.swap (MvPolynomial.X (.inl i))) = _
  simp

theorem gammaNestHom_deriv {κ ι R : Type*} [CommRing R]
    (p : MvPolynomial (κ ⊕ ι) R) (i : ι) :
    gammaNestHom κ ι R (pderiv (.inr i) p) = pderiv i (gammaNestHom κ ι R p) := by
  change sumRingEquiv R ι κ (rename Sum.swap (pderiv (.inr i) p)) =
    pderiv i (sumRingEquiv R ι κ (rename Sum.swap p))
  rw [pderiv_sumRingEquiv]
  congr 1
  exact (pderiv_rename (Equiv.sumComm κ ι).injective (.inr i) p).symm

theorem gammaNestHom_map {κ ι R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p : MvPolynomial (κ ⊕ ι) R) :
    gammaNestHom κ ι S (MvPolynomial.map f p) =
      MvPolynomial.map (MvPolynomial.map f) (gammaNestHom κ ι R p) := by
  let F := (gammaNestHom κ ι S).comp (MvPolynomial.map f)
  let G := (MvPolynomial.map (MvPolynomial.map f)).comp (gammaNestHom κ ι R)
  suffices h : F = G from congrArg (fun r : MvPolynomial (κ ⊕ ι) R →+*
    MvPolynomial ι (MvPolynomial κ S) => r p) h
  apply MvPolynomial.ringHom_ext
  · intro c; simp [F,G,gammaNestHom_C]
  · intro i; cases i <;> simp [F,G,gammaNestHom_error,gammaNestHom_frame]

theorem gammaSplit_bounded {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    {t : RatMvTable (κ ⊕ ι)} {p : MvPolynomial (κ ⊕ ι) ℚ[X]} (h : t.Agrees p)
    {q : ℕ} (hq : (gammaNestHom κ ι ℚ[X] p).totalDegree < q) :
    (gammaSplit t).Bounded q := by
  intro a ha
  obtain ⟨u,hu,he⟩ := Finset.mem_image.mp ha
  have hne := MvPolynomial.mem_support_iff.mp (h.1 ▸ hu)
  have hc : a ∈ (gammaNestHom κ ι ℚ[X] p).support := by
    apply MvPolynomial.mem_support_iff.mpr
    intro hz
    have heq := gammaNestHom_coeff p a (gammaProjectError u)
    rw [hz, ← he,gammaMerge_proj] at heq
    apply hne
    simpa using heq.symm
  have hw := (le_totalDegree hc).trans_lt hq
  rw [Finsupp.sum_fintype _ _ (by simp)] at hw
  exact hw

noncomputable def gammaNestedSource (n k e : ℕ) :
    MvPolynomial (FrameCoord n k) (MvPolynomial (ErrorCoord n e) ℚ[X]) :=
  MvPolynomial.map (MvPolynomial.map Polynomial.C) (rationalDecisionNested n k e)

theorem executableGammaObjective_nest (n k e : ℕ) :
    gammaNestHom (ErrorCoord n e) (FrameCoord n k) ℚ[X]
      (executableGammaObjectiveMap n k e (codeDecisionPolynomial n k e)) = gammaNestedSource n k e := by
  rw [executableGammaObjectiveMap, gammaNestHom_map]
  simp [gammaNestedSource, rationalDecisionNested,
    decisionNestedInt, gammaNestHom, MvPolynomial.map_map]
  have hh : (MvPolynomial.map (Polynomial.C.comp (Int.castRingHom ℚ)) :
      MvPolynomial (ErrorCoord n e) ℤ →+* MvPolynomial (ErrorCoord n e) ℚ[X]) =
      (MvPolynomial.map Polynomial.C).comp (MvPolynomial.map (Int.castRingHom ℚ)) :=
    RingHom.ext (fun x => (MvPolynomial.map_map (Int.castRingHom ℚ) Polynomial.C x).symm)
  rw [hh]

def gammaRelationFlat (n k e : ℕ) (i : FrameCoord n k) :
    RatMvTable (DecisionCoord n k e) :=
  ratMvMul (ratMvConst (ratPolyMul (ratPolyConst (-1/6)) ratPolyVariable))
    (ratMvDerivative (executableGammaObjective n k e) (.inr i))

theorem gammaRelationFlat_agrees (n k e : ℕ) (i : FrameCoord n k) :
    (gammaRelationFlat n k e i).Agrees
    (symbolicRelations (executableGammaObjectiveMap n k e (codeDecisionPolynomial n k e))
      (Polynomial.C (-1/6) * Polynomial.X) (Sum.inr i)) := by
  unfold gammaRelationFlat symbolicRelations
  rw [← ratPolyVariable_eq,← ratPolyConst_eq (-1/6:ℚ),← ratPolyMul_eq]
  exact ratMvMul_agrees (ratMvConst_agrees _) (ratMvDerivative_agrees (executableGammaObjective_agrees n k e) _)

noncomputable def gammaTransposedT (κ : Type*) : MvPolynomial κ ℚ[X] :=
  MvPolynomial.C Polynomial.X

noncomputable def gammaTransposedT6 (κ : Type*) : MvPolynomial κ ℚ[X] :=
  MvPolynomial.C (Polynomial.C (-1/6) * Polynomial.X)

noncomputable def gammaTransposedC0 (κ : Type*) (k : ℕ) : MvPolynomial κ ℚ[X] :=
  MvPolynomial.C (Polynomial.C ((k:ℚ)+1))

theorem gammaRelationFlat_nest (n k e : ℕ) (i : FrameCoord n k) :
    gammaNestHom (ErrorCoord n e) (FrameCoord n k) ℚ[X]
      (symbolicRelations (executableGammaObjectiveMap n k e (codeDecisionPolynomial n k e))
        (Polynomial.C (-1/6) * Polynomial.X) (.inr i)) =
    symbolicRelations (gammaNestedSource n k e) (gammaTransposedT6 (ErrorCoord n e)) i := by
  simp [symbolicRelations,gammaNestHom_C,gammaNestHom_deriv,executableGammaObjective_nest,gammaTransposedT6]

def gammaReductionRelation (n k e : ℕ) (i : FrameCoord n k) :
    GammaFrameTable (FrameCoord n k) (RatMvTable (ErrorCoord n e)) :=
  gammaSplit (gammaRelationFlat n k e i)

theorem gammaReductionRelation_agrees (n k e : ℕ) (i : FrameCoord n k) :
    (gammaReductionRelation n k e i).Agrees gammaTableValue
      (symbolicRelations (gammaNestedSource n k e) (gammaTransposedT6 (ErrorCoord n e)) i) := by
  unfold gammaReductionRelation
  rw [← gammaRelationFlat_nest]
  exact gammaSplit_agrees (gammaRelationFlat_agrees n k e i)

theorem gammaNestedSource_degree (n k e : ℕ) :
    (gammaNestedSource n k e).totalDegree ≤ 4 :=
  (totalDegree_map_le_generic _ _).trans (rationalDecisionNested_degree n k e)

theorem gammaReductionRelation_bounded (n k e : ℕ) (i : FrameCoord n k) :
    (gammaReductionRelation n k e i).Bounded 5 :=
  gammaSplit_bounded (gammaRelationFlat_agrees n k e i)
    (by rw [gammaRelationFlat_nest]; exact symbolicRelations_degree _ (gammaNestedSource_degree n k e) _ _)

def gammaPenaltyPowers {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (v : Fin m → ι) : RatMvTable ι :=
  ratMvFinSum fun j => ratMvPow (ratMvX (v j)) 6

theorem gammaPenaltyPowers_agrees {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (v : Fin m → ι) :
    (gammaPenaltyPowers v).Agrees (∑ j : Fin m, (MvPolynomial.X (v j) : MvPolynomial ι ℚ[X])^6) :=
  ratMvFinSum_agrees fun j => ratMvPow_agrees (ratMvX_agrees (v j)) 6

def gammaPenaltyFlat (n k e : ℕ) : RatMvTable (DecisionCoord n k e) :=
  ratMvSub (ratMvSub (ratMvConst (ratPolyConst ((k:ℚ)+1)))
    (ratMvMul (ratMvConst ratPolyVariable) (executableGammaObjective n k e)))
    (gammaPenaltyPowers (fun i => .inr ((executableFrameIndex n k).symm i)))

theorem gammaPenaltyFlat_agrees (n k e : ℕ) :
    (gammaPenaltyFlat n k e).Agrees
    (MvPolynomial.C (Polynomial.C ((k:ℚ)+1)) - MvPolynomial.C Polynomial.X *
      executableGammaObjectiveMap n k e (codeDecisionPolynomial n k e) -
      ∑ i : FrameCoord n k, (MvPolynomial.X (.inr i) : MvPolynomial (DecisionCoord n k e) ℚ[X])^6) := by
  unfold gammaPenaltyFlat
  apply ratMvSub_agrees
  · apply ratMvSub_agrees
    · simpa using (ratMvConst_agrees (ι := DecisionCoord n k e) (ratPolyConst ((k:ℚ)+1)))
    · rw [← ratPolyVariable_eq]
      exact ratMvMul_agrees (ratMvConst_agrees _) (executableGammaObjective_agrees n k e)
  · have h := gammaPenaltyPowers_agrees (ι := DecisionCoord n k e)
      (fun i => .inr ((executableFrameIndex n k).symm i))
    have hs := Equiv.sum_comp (executableFrameIndex n k).symm
      (fun i => (MvPolynomial.X (.inr i) : MvPolynomial (DecisionCoord n k e) ℚ[X])^6)
    exact (hs ▸ h)

def gammaPenaltyTable (n k e : ℕ) : GammaFrameTable (FrameCoord n k) (RatMvTable (ErrorCoord n e)) :=
  gammaSplit (gammaPenaltyFlat n k e)

theorem gammaPenaltyTable_agrees (n k e : ℕ) :
    (gammaPenaltyTable n k e).Agrees gammaTableValue
      (symbolicObjective (gammaNestedSource n k e) (gammaTransposedT (ErrorCoord n e))
        (gammaTransposedC0 (ErrorCoord n e) k)) := by
  have h := gammaSplit_agrees (κ := ErrorCoord n e) (ι := FrameCoord n k) (gammaPenaltyFlat_agrees n k e)
  simpa [gammaPenaltyTable, symbolicObjective, gammaTransposedT,gammaTransposedC0,
    gammaNestHom_C,gammaNestHom_frame,executableGammaObjective_nest] using h

#print axioms gammaReductionRelation_bounded
#print axioms gammaPenaltyTable_agrees
end Vienna14
