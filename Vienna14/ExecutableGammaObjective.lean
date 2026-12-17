module
public import Vienna14.ExecutableCodeObjective
public import Vienna14.RationalDecisionGamma
@[expose] public section
namespace Vienna14
open Polynomial MvPolynomial
open scoped BigOperators

/-- Sparse symbolic objective, with the error entries and frame coordinates
both kept as variables. No integer model specialization is used. -/
def executableGammaObjective (n k e : ℕ) : RatMvTable (DecisionCoord n k e) :=
  let X : RatParts (DecisionCoord n k e) n k :=
    (fun i j => ratMvX (.inr (i,j,false)), fun i j => ratMvX (.inr (i,j,true)))
  let A (t : Fin e) : RatParts (DecisionCoord n k e) n n :=
    (fun i j => ratMvX (.inl (t,i,j,false)), fun i j => ratMvX (.inl (t,i,j,true)))
  ratMvAdd (ratPartsFrobenius (ratPartsSubId (ratPartsMul (ratPartsAdj X) X)))
    (ratMvFinSum fun i => ratMvFinSum fun j => ratPartsFrobenius (ratPartsTraceResidual
      (ratPartsMul (ratPartsMul (ratPartsMul (ratPartsAdj X) (ratPartsAdj (A i))) (A j)) X)))

noncomputable def executableGammaObjectiveMap (n k e : ℕ) :
    IntPolynomial (DecisionCoord n k e) →+* MvPolynomial (DecisionCoord n k e) ℚ[X] :=
  MvPolynomial.map (Polynomial.C.comp (Int.castRingHom ℚ))

theorem executableGammaObjective_agrees (n k e : ℕ) :
    (executableGammaObjective n k e).Agrees
      (executableGammaObjectiveMap n k e (codeDecisionPolynomial n k e)) := by
  let φ := executableGammaObjectiveMap n k e
  change (executableGammaObjective n k e).Agrees (φ (codeDecisionPolynomial n k e))
  unfold executableGammaObjective codeDecisionPolynomial
  simp only [map_add,map_sum]
  have hX : RatParts.Agrees φ
      ((fun i j => ratMvX (.inr (i,j,false))), (fun i j => ratMvX (.inr (i,j,true)))) (polyFrameVars n k e) := by
    constructor <;> intro i j <;> simpa [φ, executableGammaObjectiveMap, polyFrameVars] using
      (ratMvX_agrees (ι := DecisionCoord n k e) (.inr (i,j,_)))
  have hA (t : Fin e) : RatParts.Agrees φ
      ((fun i j => ratMvX (.inl (t,i,j,false))), (fun i j => ratMvX (.inl (t,i,j,true)))) (polyErrorVars n k e t) := by
    constructor <;> intro i j <;> simpa [φ, executableGammaObjectiveMap, polyErrorVars] using
      (ratMvX_agrees (ι := DecisionCoord n k e) (.inl (t,i,j,_)))
  exact ratMvAdd_agrees
    (ratPartsFrobenius_agrees (ratPartsSubId_agrees (ratPartsMul_agrees (ratPartsAdj_agrees hX) hX)))
    (ratMvFinSum_agrees fun i => ratMvFinSum_agrees fun j =>
      ratPartsFrobenius_agrees (ratPartsTraceResidual_agrees (ratPartsMul_agrees
        (ratPartsMul_agrees (ratPartsMul_agrees (ratPartsAdj_agrees hX) (ratPartsAdj_agrees (hA i)))
          (hA j)) hX)))

#print axioms executableGammaObjective_agrees
end Vienna14
