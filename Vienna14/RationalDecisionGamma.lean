module
public import Vienna14.FiniteRationalTests
public import Vienna14.ReductionSpecialization
@[expose] public section
namespace Vienna14
open MvPolynomial
noncomputable section

theorem symbolicCriticalDet_map {ι R S : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [CommRing S] (f : R →+* S) (P : MvPolynomial ι R)
    (hP : P.totalDegree ≤ 4) (T T6 C0 : R) :
    f (symbolicCriticalDet P hP T T6 C0) =
      symbolicCriticalDet (MvPolynomial.map f P) ((totalDegree_map_le_generic f P).trans hP)
        (f T) (f T6) (f C0) := by
  unfold symbolicCriticalDet
  rw [RingHom.map_det]
  let rel := symbolicRelations P T6
  let mrel := symbolicRelations (MvPolynomial.map f P) (f T6)
  have hr : ∀ i, MvPolynomial.map f (rel i) = mrel i := by
    intro i
    simp only [rel,mrel,symbolicRelations,map_mul,MvPolynomial.map_C,pderiv_map]
  have hd := fun i => (totalDegree_map_le_generic f _).trans_lt (symbolicRelations_degree P hP T6 i)
  have ho : MvPolynomial.map f (symbolicObjective P T C0) =
      symbolicObjective (MvPolynomial.map f P) (f T) (f C0) := by
    simp only [symbolicObjective,map_sub,map_mul,MvPolynomial.map_C,map_sum,map_pow,MvPolynomial.map_X]
  change ((reductionMatrix 5 rel (symbolicRelations_degree P hP T6)
    (symbolicObjective P T C0)).map f).det = _
  rw [reductionMatrix_map _ _ _ _ hd,ho]
  congr 1
  have hh (r s : ι → MvPolynomial ι S) (hs : r = s)
      (hd₁ : ∀ i, (r i).totalDegree < 5) (hd₂ : ∀ i, (s i).totalDegree < 5) :
      reductionMatrix 5 r hd₁ (symbolicObjective (MvPolynomial.map f P) (f T) (f C0)) =
      reductionMatrix 5 s hd₂ (symbolicObjective (MvPolynomial.map f P) (f T) (f C0)) := by
    subst s
    rfl
  exact hh _ _ (funext hr) _ _

def rationalDecisionNested (n k e : ℕ) : MvPolynomial (FrameCoord n k) (MvPolynomial (ErrorCoord n e) ℚ) :=
  MvPolynomial.map (MvPolynomial.map (Int.castRingHom ℚ)) (decisionNestedInt n k e)

theorem rationalDecisionNested_degree (n k e : ℕ) : (rationalDecisionNested n k e).totalDegree ≤ 4 :=
  (totalDegree_map_le_generic _ _).trans (decisionPolynomial_bidegree (n := n) (k := k) (e := e)).2

theorem rationalDecisionNested_cast (n k e : ℕ) :
    MvPolynomial.map (MvPolynomial.map (Rat.castHom ℝ)) (rationalDecisionNested n k e) =
      decisionNested n k e := by
  simp only [rationalDecisionNested,decisionNested,MvPolynomial.map_map]
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, MvPolynomial.map_C]
    rw [MvPolynomial.map_map]
    congr 1
  · intro i
    simp

def rationalDecisionGamma (n k e : ℕ) : Polynomial (MvPolynomial (ErrorCoord n e) ℚ) :=
  symbolicCriticalDet (MvPolynomial.map Polynomial.C (rationalDecisionNested n k e))
    ((totalDegree_map_le_generic Polynomial.C _).trans (rationalDecisionNested_degree n k e))
    Polynomial.X (Polynomial.C (MvPolynomial.C (-(1/6:ℚ))) * Polynomial.X)
    (Polynomial.C (MvPolynomial.C ((k:ℚ)+1)))

theorem rationalDecisionGamma_cast (n k e : ℕ) :
    (rationalDecisionGamma n k e).map (MvPolynomial.map (Rat.castHom ℝ)) =
      decisionGamma n k e := by
  let f := Rat.castHom ℝ
  let F : MvPolynomial (ErrorCoord n e) ℚ →+* MvPolynomial (ErrorCoord n e) ℝ := MvPolynomial.map f
  let FF := Polynomial.mapRingHom F
  change FF (rationalDecisionGamma n k e) = _
  unfold rationalDecisionGamma decisionGamma penaltyDetPolynomial
  rw [symbolicCriticalDet_map]
  have hC : FF.comp (Polynomial.C : MvPolynomial (ErrorCoord n e) ℚ →+* _) =
      Polynomial.C.comp F := by
    apply RingHom.ext
    intro r
    exact Polynomial.map_C _
  have he :
      MvPolynomial.map FF (MvPolynomial.map Polynomial.C (rationalDecisionNested n k e)) =
      MvPolynomial.map Polynomial.C (decisionNested n k e) := by
    rw [MvPolynomial.map_map,hC,← MvPolynomial.map_map,rationalDecisionNested_cast]
  have hT : FF Polynomial.X = Polynomial.X := Polynomial.map_X _
  have hT6 : FF (Polynomial.C (MvPolynomial.C (-(1/6:ℚ))) * Polynomial.X) =
      Polynomial.C (MvPolynomial.C (-(1/6:ℝ))) * Polynomial.X := by
    change (Polynomial.C (MvPolynomial.C (-(1/6:ℚ))) * Polynomial.X).map F = _
    rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X]
    simp [F,f, MvPolynomial.map_C]
  have hK : FF (Polynomial.C (MvPolynomial.C ((k:ℚ)+1))) =
      Polynomial.C (MvPolynomial.C ((k:ℝ)+1)) := by
    change (Polynomial.C (MvPolynomial.C ((k:ℚ)+1))).map F = _
    rw [Polynomial.map_C]
    simp [F,f,MvPolynomial.map_C]
  rw [hT,hT6,hK]
  have H (A B : MvPolynomial (FrameCoord n k) (Polynomial (MvPolynomial (ErrorCoord n e) ℝ)))
      (hA : A.totalDegree ≤ 4) (hB : B.totalDegree ≤ 4) (E : A = B) :
      symbolicCriticalDet A hA Polynomial.X (Polynomial.C (MvPolynomial.C (-(1/6:ℝ))) * Polynomial.X)
        (Polynomial.C (MvPolynomial.C ((k:ℝ)+1))) =
      symbolicCriticalDet B hB Polynomial.X (Polynomial.C (MvPolynomial.C (-(1/6:ℝ))) * Polynomial.X)
        (Polynomial.C (MvPolynomial.C ((k:ℝ)+1))) := by
    subst B
    rfl
  exact H _ _ _ _ he

theorem rationalDecisionGamma_leading_cast (n k e : ℕ) :
    MvPolynomial.map (Rat.castHom ℝ) (rationalDecisionGamma n k e).leadingCoeff =
      (decisionGamma n k e).leadingCoeff := by
  rw [← rationalDecisionGamma_cast,Polynomial.leadingCoeff_map_of_injective]
  exact MvPolynomial.map_injective _ (Rat.castHom ℝ).injective

#print axioms rationalDecisionGamma_leading_cast
end
end Vienna14
