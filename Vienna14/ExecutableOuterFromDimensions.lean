module
public import Vienna14.ExecutableOuterAssembler
public import Vienna14.ExecutableErrorRelabel
public import Vienna14.ExecutableGammaGram
@[expose] public section
namespace Vienna14
open MvPolynomial Polynomial

def executableActualH (n k e : ℕ) : RatMvTable (Fin (Fintype.card (ErrorCoord n e))) :=
  executableRelabelTable (executableErrorIndex n e) (executableGammaCell n k e)

theorem executableActualH_agrees (n k e : ℕ) :
    (executableActualH n k e).Agrees
      (MvPolynomial.map Polynomial.C
        (rename (executableErrorIndex n e) (rationalDecisionCell n k e))) :=
  executableRelabelTable_actualH n k e (executableGammaCell_agrees n k e)

theorem executableActualDegree_lt (n k e : ℕ) :
    (rename (executableErrorIndex n e) (rationalDecisionCell n k e)).totalDegree <
      assemblerSparseDegree (executableActualH n k e)+2-1 := by
  rw [assemblerSparseDegree_eq (executableActualH_agrees n k e)]
  omega

/-- Callback-free list computation: every input coefficient is calculated
from n, k, e. The positivity proof is erased by the compiler. -/
def executableActualRoundedList (n k e : ℕ) (hk : 0 < k) : List (ErrorCoord n e → ℤ) := by
  let E := executableErrorIndex n e
  let H := executableActualH n k e
  let d := assemblerSparseDegree H+2
  have H₁ : 0 < d-1 := by dsimp [d]; omega
  let hg := executableSymbolicOuterRelation_bounded (executableActualH_agrees n k e) d
    (executableActualDegree_lt n k e)
  let hp (U : ℕ) := executableCriticalRelation_bounded (executableActualH_agrees n k e) d U
    (executableActualDegree_lt n k e)
  have hsep : let T := executableOuterHeightData H d hg
    let q := executableOuterSpecialization H d hg
    ∀ U, firstOuterParameter (M := Fintype.card (ErrorCoord n e)) d
      (manuscriptStartExecutable (Fintype.card (ErrorCoord n e)) d T.1) q = some U →
      (q U).Separable := by
    obtain ⟨_,_,_,hs,_⟩ := executableRoundedListFromActualH_spec n k e hk E H
      (executableActualH_agrees n k e)
    exact hs
  exact executableRoundedListFromH n e E H H₁ hg hp hsep

theorem executableActualRoundedList_spec (n k e : ℕ) (hk : 0 < k) :
    let L := executableActualRoundedList n k e hk
    L.length ≤ (manuscriptOuterDegree n k e (gramPolynomial n e)-1)^
      Fintype.card (ErrorCoord n e) ∧
    (∀ v ∈ L, LinearIndependent ℂ (coordinatesToErrors (fun i => (v i:ℝ)))) ∧
    ((∀ a, LinearIndependent ℂ (coordinatesToErrors a) → correctsCoordinates n k e a) ↔
      L.all (executableIntegerModelTest n k e) = true) := by
  obtain ⟨_,_,_,_,h⟩ := executableRoundedListFromActualH_spec n k e hk (executableErrorIndex n e)
    (executableActualH n k e) (executableActualH_agrees n k e)
  exact h

#print axioms executableActualRoundedList_spec
end Vienna14
