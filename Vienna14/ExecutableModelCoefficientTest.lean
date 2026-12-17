module
public import Vienna14.ExecutableRatMvAlgebra
public import Vienna14.FiniteRationalTests
import all Vienna14.FiniteRationalTests
import all Vienna14.RationalInnerDecision
@[expose] public section
namespace Vienna14
open Polynomial MvPolynomial

def ratPolyVariable : ℚ[X] := rationalCoeffTrunc 2 (fun i => if i=1 then 1 else 0)

theorem ratPolyVariable_eq : ratPolyVariable = Polynomial.X := by
  ext i
  unfold ratPolyVariable
  rw [rationalCoeffTrunc_coeff,Polynomial.coeff_X]
  by_cases he : i=1
  · simp [he]
  · simp [he,Ne.symm he]

def executableFrameIndex (n k : ℕ) : FrameCoord n k ≃ Fin (2*n*k) :=
  let A : Fin k × Bool ≃ Fin (k*2) :=
    (Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv
  ((Equiv.prodCongr (Equiv.refl (Fin n)) A).trans finProdFinEquiv).trans (finCongr (by ring))

@[instance_reducible] def executableFrameOrder (n k : ℕ) : LinearOrder (FrameCoord n k) :=
  LinearOrder.lift' (executableFrameIndex n k) (executableFrameIndex n k).injective

def ratInnerRelationTable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : RatMvTable ι) (i : ι) : RatMvTable ι :=
  ratMvMul (ratMvConst (ratPolyMul (ratPolyConst (-1/6)) ratPolyVariable)) (ratMvDerivative P i)

theorem ratInnerRelationTable_agrees {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : RatMvTable ι} {p : MvPolynomial ι ℚ[X]} (hP : P.Agrees p) (i : ι) :
    (ratInnerRelationTable P i).Agrees
      (symbolicRelations p (Polynomial.C (-1/6) * Polynomial.X) i) := by
  unfold ratInnerRelationTable symbolicRelations
  rw [← ratPolyVariable_eq,← ratPolyConst_eq (-1/6:ℚ),← ratPolyMul_eq]
  exact ratMvMul_agrees (ratMvConst_agrees _) (ratMvDerivative_agrees hP i)

def ratInnerObjectiveTable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (E : ι ≃ Fin m)
    (P : RatMvTable ι) (C₀ : ℚ) : RatMvTable ι :=
  ratMvSub (ratMvSub (ratMvConst (ratPolyConst C₀))
    (ratMvMul (ratMvConst ratPolyVariable) P))
    (ratMvSum (List.ofFn (fun i : Fin m => ratMvPow (ratMvX (E.symm i)) 6)))

theorem ratInnerObjectiveTable_agrees {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (E : ι ≃ Fin m) {P : RatMvTable ι} {p : MvPolynomial ι ℚ[X]} (hP : P.Agrees p) (C₀ : ℚ) :
    (ratInnerObjectiveTable E P C₀).Agrees
      (symbolicObjective p Polynomial.X (Polynomial.C C₀)) := by
  unfold ratInnerObjectiveTable symbolicObjective
  apply ratMvSub_agrees
  · apply ratMvSub_agrees
    · simpa using (ratMvConst_agrees (ι := ι) (ratPolyConst C₀))
    · rw [← ratPolyVariable_eq]
      exact ratMvMul_agrees (ratMvConst_agrees _) hP
  · have h := ratMvSum_agrees (List.finRange m)
      (fun i => ratMvPow (ratMvX (E.symm i)) 6)
      (fun i => (MvPolynomial.X (E.symm i) : MvPolynomial ι ℚ[X])^6)
      (fun i _ => ratMvPow_agrees (ratMvX_agrees _) _)
    simp only [List.finRange,List.map_ofFn,Function.comp_apply,List.sum_ofFn] at h
    have hs := Equiv.sum_comp E.symm (fun i : ι => (MvPolynomial.X i : MvPolynomial ι ℚ[X])^6)
    rw [hs] at h
    exact h

/-- Execute the inner decision from the exact objective's coefficient
table. It constructs the two trace pairing matrices itself. -/
def executableInnerObjectiveTest {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}
    (E : ι ≃ Fin m) (P : RatMvTable ι) (C₀ : ℚ)
    (hg : ∀ i, (ratInnerRelationTable P i).Bounded 5) : Bool :=
  let W := ratInnerObjectiveTable E P C₀
  executableReductionTraceTest E 5 (ratInnerRelationTable P) hg (ratMvPow W 2) W

theorem executableInnerObjectiveTest_iff {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}
    (E : ι ≃ Fin m) (P : RatMvTable ι) (p : MvPolynomial ι ℚ)
    (hP : P.Agrees (MvPolynomial.map Polynomial.C p)) (hpd : p.totalDegree ≤ 4) (C₀ : ℚ)
    (hg : ∀ i, (ratInnerRelationTable P i).Bounded 5) :
    executableInnerObjectiveTest E P C₀ hg = true ↔
      0 < rationalLeadingCoefficientSignature (rationalInnerTraceMatrix p hpd C₀ 2) +
        rationalLeadingCoefficientSignature (rationalInnerTraceMatrix p hpd C₀ 1) := by
  unfold executableInnerObjectiveTest rationalInnerTraceMatrix
  let p' := MvPolynomial.map Polynomial.C p
  have hd : p'.totalDegree ≤ 4 := (totalDegree_map_le_generic _ _).trans hpd
  let G := symbolicRelations p' (Polynomial.C (-1/6) * Polynomial.X)
  let W := symbolicObjective p' Polynomial.X (Polynomial.C C₀)
  have hW := ratInnerObjectiveTable_agrees E hP C₀
  rw [pow_one]
  exact executableReductionTraceTest_iff E 5 _ hg G
    (symbolicRelations_degree p' hd _) (fun i => ratInnerRelationTable_agrees hP i)
    _ _ (W^2) W (ratMvPow_agrees hW 2) hW

theorem ratInnerRelationTable_bounded {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : RatMvTable ι} (p : MvPolynomial ι ℚ)
    (hP : P.Agrees (MvPolynomial.map Polynomial.C p)) (hd : p.totalDegree ≤ 4) :
    ∀ i, (ratInnerRelationTable P i).Bounded 5 := by
  intro i
  have hdeg : (MvPolynomial.map (Polynomial.C : ℚ →+* ℚ[X]) p).totalDegree ≤ 4 :=
    (totalDegree_map_le_generic _ p).trans hd
  exact RatMvTable.bounded_of_agrees (ratInnerRelationTable_agrees hP i)
    (symbolicRelations_degree (MvPolynomial.map Polynomial.C p) hdeg _ i)

def executableIntegerModelFromObjectiveTable (n k e : ℕ) (a : ErrorCoord n e → ℤ)
    (P : RatMvTable (FrameCoord n k))
    (hP : P.Agrees (MvPolynomial.map Polynomial.C (modelRationalInnerPolynomial n k e a))) : Bool := by
  letI O := executableFrameOrder n k
  apply executableInnerObjectiveTest (executableFrameIndex n k) P ((k:ℚ)+1)
  exact @ratInnerRelationTable_bounded (FrameCoord n k) _ O.toDecidableEq P
    (modelRationalInnerPolynomial n k e a) hP
    (modelRationalInnerPolynomial_degree n k e a)

set_option maxHeartbeats 300000 in
theorem executableIntegerModelFromObjectiveTable_iff (n k e : ℕ) (a : ErrorCoord n e → ℤ)
    (P : RatMvTable (FrameCoord n k))
    (hP : P.Agrees (MvPolynomial.map Polynomial.C (modelRationalInnerPolynomial n k e a))) :
    executableIntegerModelFromObjectiveTable n k e a P hP = true ↔
      integerModelRationalCoefficientTest n k e a := by
  let O := executableFrameOrder n k
  have h := @executableInnerObjectiveTest_iff (FrameCoord n k) _ O
    (2*n*k) (executableFrameIndex n k) P (modelRationalInnerPolynomial n k e a) hP
    (modelRationalInnerPolynomial_degree n k e a) ((k:ℚ)+1)
    (@ratInnerRelationTable_bounded (FrameCoord n k) _ O.toDecidableEq P
      (modelRationalInnerPolynomial n k e a) hP
      (modelRationalInnerPolynomial_degree n k e a))
  rw [executableIntegerModelFromObjectiveTable, integerModelRationalCoefficientTest]
  let F (D : DecidableEq (FrameCoord n k)) : Prop :=
    letI := D
    0 < rationalLeadingCoefficientSignature
      (rationalInnerTraceMatrix (modelRationalInnerPolynomial n k e a)
        (modelRationalInnerPolynomial_degree n k e a) ((k:ℚ)+1) 2) +
      rationalLeadingCoefficientSignature
        (rationalInnerTraceMatrix (modelRationalInnerPolynomial n k e a)
          (modelRationalInnerPolynomial_degree n k e a) ((k:ℚ)+1) 1)
  have hD : O.toDecidableEq = (inferInstanceAs (DecidableEq (FrameCoord n k))) :=
    Subsingleton.elim _ _
  exact h.trans (Iff.of_eq (congrArg F hD))

#print axioms executableIntegerModelFromObjectiveTable_iff
end Vienna14
