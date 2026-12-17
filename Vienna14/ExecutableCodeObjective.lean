module
public import Vienna14.ExecutableModelCoefficientTest
import all Vienna14.FiniteRationalTests
import all Vienna14.DecisionModelPath
import all Vienna14.DecisionPolynomial
@[expose] public section
namespace Vienna14
open Polynomial MvPolynomial
open scoped BigOperators

def ratMvFinSum {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (f : Fin d → RatMvTable ι) : RatMvTable ι := ratMvSum ((List.finRange d).map f)

theorem ratMvFinSum_agrees {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {f : Fin d → RatMvTable ι} {g : Fin d → MvPolynomial ι ℚ[X]}
    (h : ∀ i, (f i).Agrees (g i)) : (ratMvFinSum f).Agrees (∑ i, g i) := by
  simpa only [ratMvFinSum,List.finRange,List.map_ofFn,Function.comp_apply,Function.comp_id,List.sum_ofFn] using
    (ratMvSum_agrees (List.finRange d) f g (fun i _ => h i))

abbrev RatParts (ι : Type*) (n k : ℕ) :=
  (Fin n → Fin k → RatMvTable ι) × (Fin n → Fin k → RatMvTable ι)

def ratPartsMul {ι : Type*} [Fintype ι] [DecidableEq ι] {n k m : ℕ}
    (A : RatParts ι n k) (B : RatParts ι k m) : RatParts ι n m :=
  let F (a : Fin n → Fin k → RatMvTable ι) (b : Fin k → Fin m → RatMvTable ι)
      (i : Fin n) (j : Fin m) := ratMvFinSum fun l => ratMvMul (a i l) (b l j)
  (fun i j => ratMvSub (F A.1 B.1 i j) (F A.2 B.2 i j),
   fun i j => ratMvAdd (F A.1 B.2 i j) (F A.2 B.1 i j))

def ratPartsAdj {ι : Type*} [Fintype ι] [DecidableEq ι] {n k : ℕ}
    (A : RatParts ι n k) : RatParts ι k n :=
  (fun i j => A.1 j i, fun i j => ratMvNeg (A.2 j i))

def ratPartsSubId {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (A : RatParts ι k k) : RatParts ι k k :=
  (fun i j => if i=j then ratMvSub (A.1 i j) (ratMvConst (ratPolyConst 1)) else A.1 i j, A.2)

def ratPartsTraceResidual {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (A : RatParts ι k k) : RatParts ι k k :=
  let F (a : Fin k → Fin k → RatMvTable ι) (i j : Fin k) :=
    let t := ratMvMul (ratMvConst (ratPolyConst k)) (a i j)
    if i=j then ratMvSub t (ratMvFinSum fun l => a l l) else t
  (F A.1,F A.2)

def ratPartsFrobenius {ι : Type*} [Fintype ι] [DecidableEq ι] {n k : ℕ}
    (A : RatParts ι n k) : RatMvTable ι :=
  ratMvFinSum fun i => ratMvFinSum fun j => ratMvAdd (ratMvPow (A.1 i j) 2) (ratMvPow (A.2 i j) 2)

def ratCodeObjective (n k e : ℕ) (a : ErrorCoord n e → ℤ) : RatMvTable (FrameCoord n k) :=
  let X : RatParts (FrameCoord n k) n k :=
    (fun i j => ratMvX (i,j,false), fun i j => ratMvX (i,j,true))
  let A (t : Fin e) : RatParts (FrameCoord n k) n n :=
    (fun i j => ratMvConst (ratPolyConst (a (t,i,j,false) : ℚ)),
     fun i j => ratMvConst (ratPolyConst (a (t,i,j,true) : ℚ)))
  ratMvAdd (ratPartsFrobenius (ratPartsSubId (ratPartsMul (ratPartsAdj X) X)))
    (ratMvFinSum fun i => ratMvFinSum fun j => ratPartsFrobenius (ratPartsTraceResidual
      (ratPartsMul (ratPartsMul (ratPartsMul (ratPartsAdj X) (ratPartsAdj (A i))) (A j)) X)))

def RatParts.Agrees {ι σ : Type*} (φ : IntPolynomial σ →+* MvPolynomial ι ℚ[X])
    {n k : ℕ} (a : RatParts ι n k) (A : PolyParts σ (Fin n) (Fin k)) : Prop :=
  (∀ i j, (a.1 i j).Agrees (φ (A.1 i j))) ∧ (∀ i j, (a.2 i j).Agrees (φ (A.2 i j)))

section
variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] {n k m : ℕ}
variable {φ : IntPolynomial σ →+* MvPolynomial ι ℚ[X]}

theorem ratPartsMul_agrees {a : RatParts ι n k} {b : RatParts ι k m}
    {A : PolyParts σ (Fin n) (Fin k)} {B : PolyParts σ (Fin k) (Fin m)}
    (ha : a.Agrees φ A) (hb : b.Agrees φ B) :
    (ratPartsMul a b).Agrees φ (polyMulParts A B) := by
  constructor <;> intro i j <;>
    simp only [ratPartsMul, polyMulParts, Matrix.sub_apply, Matrix.add_apply,
      Matrix.mul_apply, map_add, map_sub, map_mul, map_sum]
  · exact ratMvSub_agrees
      (ratMvFinSum_agrees fun l => ratMvMul_agrees (ha.1 i l) (hb.1 l j))
      (ratMvFinSum_agrees fun l => ratMvMul_agrees (ha.2 i l) (hb.2 l j))
  · exact ratMvAdd_agrees
      (ratMvFinSum_agrees fun l => ratMvMul_agrees (ha.1 i l) (hb.2 l j))
      (ratMvFinSum_agrees fun l => ratMvMul_agrees (ha.2 i l) (hb.1 l j))

theorem ratPartsAdj_agrees {a : RatParts ι n k} {A : PolyParts σ (Fin n) (Fin k)}
    (ha : a.Agrees φ A) : (ratPartsAdj a).Agrees φ (polyAdjointParts A) := by
  constructor
  · exact fun i j => ha.1 j i
  · intro i j
    simpa only [ratPartsAdj,polyAdjointParts,Matrix.neg_apply,Matrix.transpose_apply,map_neg]
      using ratMvNeg_agrees (ha.2 j i)

theorem ratPartsSubId_agrees {a : RatParts ι k k} {A : PolyParts σ (Fin k) (Fin k)}
    (ha : a.Agrees φ A) : (ratPartsSubId a).Agrees φ (polySubtractIdentity A) := by
  refine ⟨fun i j => ?_,ha.2⟩
  simp only [ratPartsSubId,polySubtractIdentity,Matrix.sub_apply,Matrix.one_apply,map_sub]
  split_ifs with hh
  · exact ratMvSub_agrees (ha.1 i j) (by simpa using (ratMvConst_agrees (ι := ι) (ratPolyConst 1)))
  · simpa using ha.1 i j

theorem ratPartsTraceResidual_agrees {a : RatParts ι k k}
    {A : PolyParts σ (Fin k) (Fin k)}
    (ha : a.Agrees φ A) : (ratPartsTraceResidual a).Agrees φ (polyTraceResidual A) := by
  have aux (u : Fin k → Fin k → RatMvTable ι) (U : PolyMatrix σ (Fin k) (Fin k))
      (hu : ∀ i j, (u i j).Agrees (φ (U i j))) (i j : Fin k) :
      (if i=j then ratMvSub (ratMvMul (ratMvConst (ratPolyConst k)) (u i j))
          (ratMvFinSum fun l => u l l) else ratMvMul (ratMvConst (ratPolyConst k)) (u i j)).Agrees
        (φ (((k : IntPolynomial σ) • U - U.trace • 1) i j)) := by
    have ht : (ratMvMul (ratMvConst (ratPolyConst k)) (u i j)).Agrees ((k : MvPolynomial ι ℚ[X]) * φ (U i j)) :=
      ratMvMul_agrees (by simpa using (ratMvConst_agrees (ι := ι) (ratPolyConst k))) (hu i j)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, map_sub,map_mul,map_natCast]
    split_ifs
    · simpa only [mul_one,map_one,Matrix.trace,Matrix.diag,map_sum] using
        ratMvSub_agrees ht (ratMvFinSum_agrees fun l => hu l l)
    · simpa only [mul_zero,map_zero,sub_zero] using ht
  exact ⟨aux _ _ ha.1,aux _ _ ha.2⟩

theorem ratPartsFrobenius_agrees {a : RatParts ι n k} {A : PolyParts σ (Fin n) (Fin k)}
    (ha : a.Agrees φ A) : (ratPartsFrobenius a).Agrees (φ (polyFrobeniusSq A)) := by
  simp only [ratPartsFrobenius,polyFrobeniusSq,map_sum,map_add,map_pow]
  exact ratMvFinSum_agrees fun i => ratMvFinSum_agrees fun j =>
    ratMvAdd_agrees (ratMvPow_agrees (ha.1 i j) 2) (ratMvPow_agrees (ha.2 i j) 2)

end

noncomputable def ratCodeSpecialize (n k e : ℕ) (a : ErrorCoord n e → ℤ) :
    IntPolynomial (DecisionCoord n k e) →+* MvPolynomial (FrameCoord n k) ℚ[X] :=
  ((MvPolynomial.map Polynomial.C).comp
    (MvPolynomial.map ((MvPolynomial.eval (fun i => (a i : ℚ))).comp
      (MvPolynomial.map (Int.castRingHom ℚ))))).comp
    (((sumRingEquiv ℤ (FrameCoord n k) (ErrorCoord n e)).toRingHom).comp (rename Sum.swap).toRingHom)

theorem ratCodeObjective_agrees (n k e : ℕ) (a : ErrorCoord n e → ℤ) :
    (ratCodeObjective n k e a).Agrees
      (MvPolynomial.map Polynomial.C (modelRationalInnerPolynomial n k e a)) := by
  let φ := ratCodeSpecialize n k e a
  change (ratCodeObjective n k e a).Agrees (φ (codeDecisionPolynomial n k e))
  unfold ratCodeObjective codeDecisionPolynomial
  simp only [map_add,map_sum]
  have hX : RatParts.Agrees φ
      ((fun i j => ratMvX (i,j,false)), (fun i j => ratMvX (i,j,true))) (polyFrameVars n k e) := by
    constructor <;> intro i j <;> simpa [φ, ratCodeSpecialize,polyFrameVars] using
      (ratMvX_agrees (i,j,_))
  have hA (t : Fin e) : RatParts.Agrees φ
      ((fun i j => ratMvConst (ratPolyConst (a (t,i,j,false) : ℚ))),
       (fun i j => ratMvConst (ratPolyConst (a (t,i,j,true) : ℚ)))) (polyErrorVars n k e t) := by
    constructor <;> intro i j <;> simpa [φ, ratCodeSpecialize,polyErrorVars] using
      (ratMvConst_agrees (ι := FrameCoord n k) (ratPolyConst (a (t,i,j,_) : ℚ)))
  exact ratMvAdd_agrees
    (ratPartsFrobenius_agrees (ratPartsSubId_agrees (ratPartsMul_agrees (ratPartsAdj_agrees hX) hX)))
    (ratMvFinSum_agrees fun i => ratMvFinSum_agrees fun j =>
      ratPartsFrobenius_agrees (ratPartsTraceResidual_agrees (ratPartsMul_agrees
        (ratPartsMul_agrees (ratPartsMul_agrees (ratPartsAdj_agrees hX) (ratPartsAdj_agrees (hA i)))
          (hA j)) hX)))

def executableIntegerModelTest (n k e : ℕ) (a : ErrorCoord n e → ℤ) : Bool :=
  executableIntegerModelFromObjectiveTable n k e a (ratCodeObjective n k e a)
    (ratCodeObjective_agrees n k e a)

theorem executableIntegerModelTest_iff (n k e : ℕ) (hk : 0 < k)
    (a : ErrorCoord n e → ℤ) :
    executableIntegerModelTest n k e a = true ↔
      correctsCoordinates n k e (fun i => (a i : ℝ)) :=
  (executableIntegerModelFromObjectiveTable_iff _ _ _ _ _ _).trans
    (integerModelRationalCoefficientTest_iff_corrects n k e hk a)

#print axioms ratCodeObjective_agrees
#print axioms executableIntegerModelTest_iff
end Vienna14
