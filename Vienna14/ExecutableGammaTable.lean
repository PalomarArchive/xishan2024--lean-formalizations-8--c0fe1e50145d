module
public import Vienna14.ExecutableGammaInputs
@[expose] public section
namespace Vienna14
open Polynomial MvPolynomial
open scoped BigOperators

def gammaBasisEquiv (n k : ℕ) : (FrameCoord n k → Fin 5) ≃ Fin (5^(2*n*k)) :=
  ((executableFrameIndex n k).arrowCongr (Equiv.refl (Fin 5))).trans finFunctionFinEquiv

/-- Exact output data: sparse error-exponent rows, each with an executable
finite rational polynomial in the penalty variable. Only dimensions are inputs. -/
def executableGammaTable (n k e : ℕ) : RatMvTable (ErrorCoord n e) :=
  letI := executableFrameOrder n k
  let E := gammaBasisEquiv n k
  executableGammaDet (5^(2*n*k)) (fun a b =>
    executableGammaMatrix 5 (gammaReductionRelation n k e) (gammaReductionRelation_bounded n k e)
      (gammaPenaltyTable n k e) (E.symm a) (E.symm b))

theorem executableGammaTable_value (n k e : ℕ) :
    gammaTableValue (executableGammaTable n k e) =
      symbolicCriticalDet (gammaNestedSource n k e) (gammaNestedSource_degree n k e)
        (gammaTransposedT (ErrorCoord n e)) (gammaTransposedT6 (ErrorCoord n e))
        (gammaTransposedC0 (ErrorCoord n e) k) := by
  let := executableFrameOrder n k
  unfold executableGammaTable symbolicCriticalDet
  dsimp only
  rw [executableGammaDet_value]
  let G := symbolicRelations (gammaNestedSource n k e) (gammaTransposedT6 (ErrorCoord n e))
  let P := symbolicObjective (gammaNestedSource n k e) (gammaTransposedT (ErrorCoord n e))
    (gammaTransposedC0 (ErrorCoord n e) k)
  let hG := symbolicRelations_degree _ (gammaNestedSource_degree n k e) (gammaTransposedT6 (ErrorCoord n e))
  let E := (gammaBasisEquiv n k).symm
  have hh (a b : Fin (5^(2*n*k))) :
      gammaTableValue (executableGammaMatrix 5 (gammaReductionRelation n k e)
        (gammaReductionRelation_bounded n k e) (gammaPenaltyTable n k e) (E a) (E b)) =
      reductionMatrix 5 G hG P (E a) (E b) :=
    executableGammaMatrix_value 5 (gammaReductionRelation n k e) (gammaReductionRelation_bounded n k e)
      G hG (gammaReductionRelation_agrees n k e) (gammaPenaltyTable n k e) P
        (gammaPenaltyTable_agrees n k e) (E a) (E b)
  have he :
      Matrix.of (fun a b => gammaTableValue (executableGammaMatrix 5 (gammaReductionRelation n k e)
        (gammaReductionRelation_bounded n k e) (gammaPenaltyTable n k e) (E a) (E b))) =
      (reductionMatrix 5 G hG P).submatrix E E := by
    apply Matrix.ext; intro a b
    exact hh a b
  change (Matrix.of (fun a b => gammaTableValue (executableGammaMatrix 5 (gammaReductionRelation n k e)
    (gammaReductionRelation_bounded n k e) (gammaPenaltyTable n k e) (E a) (E b)))).det =
      (reductionMatrix 5 G hG P).det
  rw [he,Matrix.det_submatrix_equiv_self]

/-- Swap the exterior coefficient polynomial and the penalty polynomial. -/
noncomputable def gammaOuterRepack (κ : Type*) :
    MvPolynomial κ ℚ[X] →+* Polynomial (MvPolynomial κ ℚ) :=
  MvPolynomial.eval₂Hom (Polynomial.mapRingHom MvPolynomial.C)
    (fun i => Polynomial.C (MvPolynomial.X i))

theorem gammaOuterRepack_map (κ : Type*) (p : MvPolynomial κ ℚ) :
    gammaOuterRepack κ (MvPolynomial.map Polynomial.C p) = Polynomial.C p := by
  let f := (gammaOuterRepack κ).comp (MvPolynomial.map Polynomial.C)
  have h : f = Polynomial.C := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [f,gammaOuterRepack]
    · intro i; simp [f,gammaOuterRepack]
  exact congrArg (fun g : MvPolynomial κ ℚ →+* Polynomial (MvPolynomial κ ℚ) => g p) h

theorem executableGammaTable_exact (n k e : ℕ) :
    gammaOuterRepack (ErrorCoord n e) (gammaTableValue (executableGammaTable n k e)) =
      rationalDecisionGamma n k e := by
  rw [executableGammaTable_value,symbolicCriticalDet_map]
  have hmap : (gammaOuterRepack (ErrorCoord n e)).comp
      (MvPolynomial.map Polynomial.C) = (Polynomial.C :
        MvPolynomial (ErrorCoord n e) ℚ →+* Polynomial (MvPolynomial (ErrorCoord n e) ℚ)) :=
    RingHom.ext (gammaOuterRepack_map _)
  have hp : MvPolynomial.map (gammaOuterRepack (ErrorCoord n e)) (gammaNestedSource n k e) =
      MvPolynomial.map Polynomial.C (rationalDecisionNested n k e) := by
    rw [gammaNestedSource,MvPolynomial.map_map,hmap]
  unfold gammaTransposedT gammaTransposedT6 gammaTransposedC0 rationalDecisionGamma
  simp only [gammaOuterRepack,MvPolynomial.eval₂Hom_C,Polynomial.coe_mapRingHom,
    Polynomial.map_X,Polynomial.map_mul,Polynomial.map_C,neg_div]
  -- The polynomial's degree proof is irrelevant once its arguments agree.
  let R := Polynomial (MvPolynomial (ErrorCoord n e) ℚ)
  have hh (p q : MvPolynomial (FrameCoord n k) R)
      (hp : p.totalDegree ≤ 4) (hq : q.totalDegree ≤ 4)
      (h : p = q) (T T6 C0 : R) :
      symbolicCriticalDet p hp T T6 C0 = symbolicCriticalDet q hq T T6 C0 := by
    subst q
    rfl
  exact hh _ _ _ _ hp _ _ _

#print axioms executableGammaTable_exact
end Vienna14
