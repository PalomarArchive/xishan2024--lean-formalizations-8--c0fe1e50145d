module
public import Vienna14.ExecutableReduction
public import Vienna14.ExecutableInnerSigns
public import Mathlib.Algebra.BigOperators.Fin
import all Vienna14.RationalInnerDecision
@[expose] public section
namespace Vienna14
open Polynomial MvPolynomial Matrix

def executableExponentSubAll {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι →₀ ℕ) : ι →₀ ℕ :=
  executableExponent (fun j => a j-b j)

theorem executableExponentSubAll_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι →₀ ℕ) : executableExponentSubAll a b = a-b := by ext j; rfl

def ratMvShiftTable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : RatMvTable ι) (a : ι →₀ ℕ) : RatMvTable ι :=
  ⟨W.support.image (fun u => executableExponentAdd u a),
    fun u => W.coeff (executableExponentSubAll u a)⟩

theorem ratMvShiftTable_agrees {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : RatMvTable ι} {P : MvPolynomial ι ℚ[X]} (hW : W.Agrees P) (a : ι →₀ ℕ) :
    (ratMvShiftTable W a).Agrees (P * MvPolynomial.monomial a 1) := by
  constructor
  · ext u
    change u ∈ W.support.image (fun u => executableExponentAdd u a) ↔
      u ∈ (P * MvPolynomial.monomial a 1).support
    simp_rw [executableExponentAdd_eq]
    rw [hW.1,MvPolynomial.mem_support_iff,MvPolynomial.coeff_mul_monomial']
    constructor
    · intro h
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
      rw [ite_eq_left (le_add_left le_rfl),add_tsub_cancel_right,mul_one]
      exact MvPolynomial.mem_support_iff.mp hv
    · intro h
      split at h
      · rename_i ha
        rw [mul_one] at h
        exact Finset.mem_image.mpr ⟨u-a,MvPolynomial.mem_support_iff.mpr h,tsub_add_cancel_of_le ha⟩
      · exact (h rfl).elim
  · intro u hu
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hu
    rw [executableExponentAdd_eq] at he
    subst u
    change W.coeff (executableExponentSubAll (v+a) a) =
      (P * MvPolynomial.monomial a 1).coeff (v+a)
    rw [executableExponentSubAll_eq,add_tsub_cancel_right,MvPolynomial.coeff_mul_monomial,mul_one]
    exact hW.2 _ hv

/-- Compute the trace pairing from reduction coordinates after the
required bounded monomial shift. -/
def executableReductionTraceMatrix {ι : Type*} [Fintype ι] [LinearOrder ι]
    (q : ℕ) (g : ι → RatMvTable ι) (hg : ∀ i, (g i).Bounded q)
    (W : RatMvTable ι) (a b : ι → Fin q) : ℚ[X] :=
  let u := executableExponentAdd (executableBoundedMonomial q a) (executableBoundedMonomial q b)
  ratPolyFinsetSum Finset.univ (fun j => executableReductionMatrix q g hg (ratMvShiftTable W u) j j)

theorem executableReductionTraceMatrix_eq {ι : Type*} [Fintype ι] [LinearOrder ι]
    (q : ℕ) (g : ι → RatMvTable ι) (hg : ∀ i, (g i).Bounded q)
    (G : ι → MvPolynomial ι ℚ[X]) (hG : ∀ i, (G i).totalDegree < q)
    (hgg : ∀ i, (g i).Agrees (G i))
    (W : RatMvTable ι) (P : MvPolynomial ι ℚ[X]) (hW : W.Agrees P)
    (a b : ι → Fin q) :
    executableReductionTraceMatrix q g hg W a b = reductionTraceMatrix q G hG P a b := by
  unfold executableReductionTraceMatrix reductionTraceMatrix
  rw [ratPolyFinsetSum_eq]
  simp only [executableExponentAdd_eq,executableBoundedMonomial_eq,Matrix.trace,Matrix.diag]
  apply Finset.sum_congr rfl
  intro j _
  exact executableReductionMatrix_eq q g hg G hG hgg _ _ (ratMvShiftTable_agrees hW _) j j

def executableMonomialIndex {ι : Type*} {m : ℕ} (E : ι ≃ Fin m) (q : ℕ) :
    (ι → Fin q) ≃ Fin (q^m) :=
  let A : (ι → Fin q) ≃ (Fin m → Fin q) :=
    ⟨fun f => f ∘ E.symm,fun f => f ∘ E, by intro f; funext i; simp,by intro f; funext i; simp⟩
  A.trans ((finPiFinEquiv (n := fun _ : Fin m => q)).trans (finCongr (by simp)))

theorem rationalLeadingCoefficientSignature_reindex {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℚ[X]) (E : ι ≃ κ) :
    rationalLeadingCoefficientSignature (Matrix.reindex E E A) =
      rationalLeadingCoefficientSignature A := by
  unfold rationalLeadingCoefficientSignature rationalLeadingCharpolyVariations
  have hneg : -(Matrix.reindex E E A) = Matrix.reindex E E (-A) := by
    apply Matrix.ext
    intro i j; rfl
  rw [hneg,Matrix.charpoly_reindex,Matrix.charpoly_reindex,Fintype.card_congr E]

def executableReductionTraceTest {ι : Type*} [Fintype ι] [LinearOrder ι]
    {m : ℕ} (E : ι ≃ Fin m) (q : ℕ) (g : ι → RatMvTable ι) (hg : ∀ i, (g i).Bounded q)
    (W₂ W₁ : RatMvTable ι) : Bool :=
  let B := executableMonomialIndex E q
  let T := fun W i j => executableReductionTraceMatrix q g hg W (B.symm i) (B.symm j)
  executableTracePositive (q^m) (T W₂) (T W₁)

theorem executableReductionTraceTest_iff {ι : Type*} [Fintype ι] [LinearOrder ι]
    {m : ℕ} (E : ι ≃ Fin m) (q : ℕ) (g : ι → RatMvTable ι) (hg : ∀ i, (g i).Bounded q)
    (G : ι → MvPolynomial ι ℚ[X]) (hG : ∀ i, (G i).totalDegree < q)
    (hgg : ∀ i, (g i).Agrees (G i))
    (W₂ W₁ : RatMvTable ι) (P₂ P₁ : MvPolynomial ι ℚ[X]) (h₂ : W₂.Agrees P₂) (h₁ : W₁.Agrees P₁) :
    executableReductionTraceTest E q g hg W₂ W₁ = true ↔
      0 < rationalLeadingCoefficientSignature (reductionTraceMatrix q G hG P₂) +
        rationalLeadingCoefficientSignature (reductionTraceMatrix q G hG P₁) := by
  let B := executableMonomialIndex E q
  have he (W : RatMvTable ι) (P : MvPolynomial ι ℚ[X]) (h : W.Agrees P) :
      Matrix.of (fun i j => executableReductionTraceMatrix q g hg W (B.symm i) (B.symm j)) =
        Matrix.reindex B B (reductionTraceMatrix q G hG P) := by
    apply Matrix.ext
    intro i j
    exact executableReductionTraceMatrix_eq q g hg G hG hgg W P h _ _
  change executableTracePositive (q^m)
    (Matrix.of (fun i j => executableReductionTraceMatrix q g hg W₂ (B.symm i) (B.symm j)))
    (Matrix.of (fun i j => executableReductionTraceMatrix q g hg W₁ (B.symm i) (B.symm j))) = true ↔ _
  rw [executableTracePositive_iff,he _ _ h₂,he _ _ h₁,
    rationalLeadingCoefficientSignature_reindex, rationalLeadingCoefficientSignature_reindex]

#print axioms executableReductionTraceTest_iff
end Vienna14
