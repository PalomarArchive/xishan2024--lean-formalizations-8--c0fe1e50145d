module
public import Vienna14.ExecutableGammaCoefficient
public import Vienna14.ManuscriptRationalInputs
@[expose] public section
namespace Vienna14
open Polynomial MvPolynomial
open scoped BigOperators

abbrev GammaPair (ι : Type*) := RatMvTable ι × RatMvTable ι

def gammaPairMul {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : GammaPair ι) : GammaPair ι :=
  (ratMvSub (ratMvMul x.1 y.1) (ratMvMul x.2 y.2),
    ratMvAdd (ratMvMul x.1 y.2) (ratMvMul x.2 y.1))

def GammaPair.Agrees {ι : Type*} (x : GammaPair ι)
    (y : MvPolynomial ι ℚ × MvPolynomial ι ℚ) : Prop :=
  x.1.Agrees (MvPolynomial.map Polynomial.C y.1) ∧
    x.2.Agrees (MvPolynomial.map Polynomial.C y.2)

theorem gammaPairMul_agrees {ι : Type*} [Fintype ι] [DecidableEq ι] {x y : GammaPair ι}
    {a b : MvPolynomial ι ℚ × MvPolynomial ι ℚ}
    (hx : x.Agrees a) (hy : y.Agrees b) :
    (gammaPairMul x y).Agrees (pairMul a b) := by
  refine ⟨?_,?_⟩
  · simpa [gammaPairMul,pairMul,map_sub,map_mul] using
      ratMvSub_agrees (ratMvMul_agrees hx.1 hy.1) (ratMvMul_agrees hx.2 hy.2)
  · simpa [gammaPairMul,pairMul,map_add,map_mul] using
      ratMvAdd_agrees (ratMvMul_agrees hx.1 hy.2) (ratMvMul_agrees hx.2 hy.1)

def gammaPairConst {ι : Type*} [DecidableEq ι] (c : ℚ) : GammaPair ι :=
  (ratMvConst (ratPolyConst c), ratMvConst ratPolyZero)

theorem gammaPairConst_agrees {ι : Type*} [DecidableEq ι] (c : ℚ) :
    (gammaPairConst (ι := ι) c).Agrees (MvPolynomial.C c,0) := by
  refine ⟨?_,?_⟩
  · simpa [gammaPairConst] using (ratMvConst_agrees (ι := ι) (ratPolyConst c))
  · simpa [gammaPairConst] using (ratMvConst_agrees (ι := ι) ratPolyZero)

def gammaPairFinSum {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (x : Fin d → GammaPair ι) : GammaPair ι :=
  (ratMvFinSum (fun j => (x j).1),ratMvFinSum (fun j => (x j).2))

theorem gammaPairFinSum_agrees {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {x : Fin d → GammaPair ι} {y : Fin d → MvPolynomial ι ℚ × MvPolynomial ι ℚ}
    (h : ∀ j, (x j).Agrees (y j)) :
    (gammaPairFinSum x).Agrees (∑ j, (y j).1, ∑ j, (y j).2) := by
  refine ⟨?_,?_⟩
  · simpa only [gammaPairFinSum,map_sum] using ratMvFinSum_agrees (fun j => (h j).1)
  · simpa only [gammaPairFinSum,map_sum] using ratMvFinSum_agrees (fun j => (h j).2)

def gammaPairDet {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (d : ℕ) → (Fin d → Fin d → GammaPair ι) → GammaPair ι
  | 0, _ => gammaPairConst 1
  | d+1, A =>
    gammaPairFinSum fun j =>
      gammaPairMul (gammaPairMul (gammaPairConst ((-1:ℚ)^j.val)) (A 0 j))
        (gammaPairDet d (fun r c => A r.succ (j.succAbove c)))

theorem gammaPairDet_agrees {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ℕ) (A : Fin d → Fin d → GammaPair ι)
    (B : Fin d → Fin d → MvPolynomial ι ℚ × MvPolynomial ι ℚ)
    (h : ∀ i j, (A i j).Agrees (B i j)) : (gammaPairDet d A).Agrees (pairDet d B) := by
  induction d with
  | zero => simpa [gammaPairDet,pairDet] using (gammaPairConst_agrees (ι := ι) 1)
  | succ d ih =>
    unfold gammaPairDet pairDet
    apply gammaPairFinSum_agrees
    intro j
    apply gammaPairMul_agrees
    · apply gammaPairMul_agrees _ (h 0 j)
      simpa using (gammaPairConst_agrees (ι := ι) ((-1:ℚ)^j.val))
    · exact ih _ _ (fun r c => h r.succ (j.succAbove c))

def gammaGramEntry (n e : ℕ) (r s : Fin e) : GammaPair (ErrorCoord n e) :=
  gammaPairFinSum fun i : Fin n => gammaPairFinSum fun j : Fin n =>
    gammaPairMul
      (ratMvX (r,i,j,false), ratMvNeg (ratMvX (r,i,j,true)))
      (ratMvX (s,i,j,false), ratMvX (s,i,j,true))

theorem gammaGramEntry_agrees (n e : ℕ) (r s : Fin e) :
    (gammaGramEntry n e r s).Agrees (rationalGramPairEntry (n := n) r s) := by
  unfold gammaGramEntry rationalGramPairEntry
  simp only [Fintype.sum_prod_type]
  let z (i j : Fin n) : MvPolynomial (ErrorCoord n e) ℚ × MvPolynomial (ErrorCoord n e) ℚ :=
    pairMul (MvPolynomial.X (r,i,j,false), -MvPolynomial.X (r,i,j,true))
      (MvPolynomial.X (s,i,j,false), MvPolynomial.X (s,i,j,true))
  refine gammaPairFinSum_agrees (y := fun i => (∑ j, (z i j).1, ∑ j, (z i j).2)) ?_
  intro i
  refine gammaPairFinSum_agrees (y := z i) ?_
  intro j
  unfold z
  apply gammaPairMul_agrees
  · refine ⟨?_,?_⟩
    · simpa only [MvPolynomial.map_X] using ratMvX_agrees (ι := ErrorCoord n e) (r,i,j,false)
    · simpa only [map_neg,MvPolynomial.map_X] using
        ratMvNeg_agrees (ratMvX_agrees (ι := ErrorCoord n e) (r,i,j,true))
  · refine ⟨?_,?_⟩
    · simpa only [MvPolynomial.map_X] using ratMvX_agrees (ι := ErrorCoord n e) (s,i,j,false)
    · simpa only [MvPolynomial.map_X] using ratMvX_agrees (ι := ErrorCoord n e) (s,i,j,true)

def executableGammaGram (n e : ℕ) : RatMvTable (ErrorCoord n e) :=
  (gammaPairDet e (gammaGramEntry n e)).1

theorem executableGammaGram_agrees (n e : ℕ) :
    (executableGammaGram n e).Agrees (MvPolynomial.map Polynomial.C (rationalGramPolynomial n e)) :=
  (gammaPairDet_agrees e _ _ (gammaGramEntry_agrees n e)).1

def gammaNormSqTable (n e : ℕ) : RatMvTable (ErrorCoord n e) :=
  ratMvFinSum fun t : Fin e => ratMvFinSum fun i : Fin n => ratMvFinSum fun j : Fin n =>
    ratMvFinSum fun b : Fin 2 => ratMvPow (ratMvX (t,i,j,finTwoEquiv b)) 2

theorem gammaNormSqTable_agrees (n e : ℕ) :
    (gammaNormSqTable n e).Agrees
      (MvPolynomial.map Polynomial.C (∑ z : ErrorCoord n e, MvPolynomial.X z ^ 2)) := by
  simp only [map_sum,map_pow,MvPolynomial.map_X]
  unfold gammaNormSqTable
  simp only [Fintype.sum_prod_type]
  apply ratMvFinSum_agrees
  intro t
  apply ratMvFinSum_agrees
  intro i
  apply ratMvFinSum_agrees
  intro j
  rw [← Equiv.sum_comp finTwoEquiv]
  exact ratMvFinSum_agrees (fun b => ratMvPow_agrees (ratMvX_agrees (t,i,j,finTwoEquiv b)) 2)

/-- Exact sparse rational table of the manuscript's cell polynomial H. -/
def executableGammaCell (n k e : ℕ) : RatMvTable (ErrorCoord n e) :=
  ratMvMul (ratMvSub (ratMvConst (ratPolyConst 1)) (gammaNormSqTable n e))
    (ratMvPow (ratMvMul (executableGammaGram n e) (executableGammaLeading n k e)) 2)

theorem executableGammaCell_agrees (n k e : ℕ) :
    (executableGammaCell n k e).Agrees (MvPolynomial.map Polynomial.C (rationalDecisionCell n k e)) := by
  unfold executableGammaCell rationalDecisionCell
  simp only [map_mul,map_sub,map_one,map_pow]
  apply ratMvMul_agrees
  · apply ratMvSub_agrees
    · simpa using (ratMvConst_agrees (ι := ErrorCoord n e) (ratPolyConst 1))
    · exact gammaNormSqTable_agrees n e
  · exact ratMvPow_agrees
      (ratMvMul_agrees (executableGammaGram_agrees n e) (executableGammaLeading_agrees n k e)) 2

theorem executableGammaCell_manuscript_cast (n k e : ℕ) :
    MvPolynomial.map ((Rat.castHom ℝ).comp (Polynomial.evalRingHom 0))
      (gammaTableValue (executableGammaCell n k e)) =
      decisionCellPolynomial n k e (gramPolynomial n e) := by
  rw [gammaTableValue_agrees (executableGammaCell_agrees n k e), ← rationalDecisionCell_cast,MvPolynomial.map_map]
  congr 1
  have h : (((Rat.castHom ℝ).comp (Polynomial.evalRingHom 0)).comp Polynomial.C) = Rat.castHom ℝ :=
    RingHom.ext (fun x => by simp)
  rw [h]

#print axioms executableGammaGram_agrees
#print axioms executableGammaCell_agrees
#print axioms executableGammaCell_manuscript_cast
end Vienna14
