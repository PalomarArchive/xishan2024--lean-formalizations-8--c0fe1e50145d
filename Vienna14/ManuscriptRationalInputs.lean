module
public import Vienna14.ExactRationalSpecialization
public import Vienna14.RationalDecisionGamma
public import Vienna14.RationalGramPolynomial
import all Vienna14.WeightedSamplingCover
import all Vienna14.DecisionCells
@[expose] public section
namespace Vienna14
open Polynomial MvPolynomial
noncomputable section

def rationalDecisionCell (n k e : ℕ) : MvPolynomial (ErrorCoord n e) ℚ :=
  (1 - ∑ i, MvPolynomial.X i^2) *
    (rationalGramPolynomial n e * (rationalDecisionGamma n k e).leadingCoeff)^2

theorem rationalDecisionCell_cast (n k e : ℕ) :
    MvPolynomial.map (Rat.castHom ℝ) (rationalDecisionCell n k e) =
      decisionCellPolynomial n k e (gramPolynomial n e) := by
  unfold rationalDecisionCell decisionCellPolynomial
  simp only [map_mul,map_sub,map_one,map_sum,map_pow,MvPolynomial.map_X,
    rationalDecisionGamma_leading_cast,rationalGramPolynomial_cast]

def rationalReindexedCell (n k e : ℕ) : MvPolynomial (Fin (Fintype.card (ErrorCoord n e))) ℚ :=
  rename (Fintype.equivFin (ErrorCoord n e)) (rationalDecisionCell n k e)

theorem rationalReindexedCell_cast (n k e : ℕ) :
    MvPolynomial.map (Rat.castHom ℝ) (rationalReindexedCell n k e) =
      reindexedDecisionCellPolynomial n k e (gramPolynomial n e) := by
  unfold rationalReindexedCell reindexedDecisionCellPolynomial
  rw [map_rename,rationalDecisionCell_cast]

theorem totalDegree_rat_cast {κ : Type*} (P : MvPolynomial κ ℚ) :
    (MvPolynomial.map (Rat.castHom ℝ) P).totalDegree = P.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree,MvPolynomial.totalDegree,
    MvPolynomial.support_map_of_injective _ (Rat.castHom ℝ).injective]

/-- The exact original rational Gram and penalty models give both symbolic
outer inputs, so no supplied root-height integer polynomial or
cast-compatible rational characteristic family is required. The
formalization of their abstract polynomial algebra is not an executable
coefficient-table implementation. -/
theorem manuscript_rational_inputs (n k e : ℕ) :
    let g := gramPolynomial n e
    let H := reindexedDecisionCellPolynomial n k e g
    let d := manuscriptOuterDegree n k e g
    let hd := reindexedDecisionCellPolynomial_lt_manuscriptOuterDegree n k e g
    ∃ (A0 : Polynomial ℤ) (den : ℕ) (q : ℕ → Polynomial ℚ),
      A0 ≠ 0 ∧ 0 < den ∧
      A0.map (Int.castRingHom ℝ) = Polynomial.C (den:ℝ) *
        (outerHeightPolynomial (decisionCellPolynomial n k e g) d
          (decisionCellPolynomial_lt_manuscriptOuterDegree n k e g)).leadingCoeff ∧
      ∀ u, (q u).map (Rat.castHom ℝ) =
        (outerWeightedCharpoly H d hd).map (Polynomial.evalRingHom (u:ℝ)) := by
  intro g H d hd
  let Q := rationalDecisionCell n k e
  let Q' := rationalReindexedCell n k e
  have hQ : MvPolynomial.map (Rat.castHom ℝ) Q = decisionCellPolynomial n k e g :=
    rationalDecisionCell_cast n k e
  have hQ' : MvPolynomial.map (Rat.castHom ℝ) Q' = H := rationalReindexedCell_cast n k e
  have hQd : Q.totalDegree < d-1 := by
    rw [← totalDegree_rat_cast Q,hQ]
    exact decisionCellPolynomial_lt_manuscriptOuterDegree n k e g
  have hQ'd : Q'.totalDegree < d-1 := by rwa [← totalDegree_rat_cast Q',hQ']
  have hR : (MvPolynomial.map (Rat.castHom ℝ) Q).totalDegree < d-1 := by rwa [totalDegree_rat_cast]
  have hR' : (MvPolynomial.map (Rat.castHom ℝ) Q').totalDegree < d-1 := by rwa [totalDegree_rat_cast]
  obtain ⟨A0,den,hA,hden,hmap⟩ := outerHeightIntegerData Q d hQd hR
  refine ⟨A0,den,ratSpecializeOuter Q' d hQ'd,hA,hden,?_,?_⟩
  · have he (P R : MvPolynomial (ErrorCoord n e) ℝ) (h : P = R)
        (hp : P.totalDegree < d-1) (hr : R.totalDegree < d-1) :
        outerHeightPolynomial P d hp = outerHeightPolynomial R d hr := by subst R; rfl
    rwa [he _ _ hQ _ _] at hmap
  · intro u
    have hu := ratSpecializeOuter_cast Q' d hQ'd hR' u
    have he (P R : MvPolynomial (Fin (Fintype.card (ErrorCoord n e))) ℝ) (h : P = R)
        (hp : P.totalDegree < d-1) (hr : R.totalDegree < d-1) :
        outerWeightedCharpoly P d hp = outerWeightedCharpoly R d hr := by subst R; rfl
    rwa [he _ _ hQ' _ _] at hu

#print axioms manuscript_rational_inputs
end
end Vienna14
