module
public import Vienna14.ExecutableGramModels
public import Vienna14.FiniteRationalTests
@[expose] public section
namespace Vienna14

/-- Scan the ordered rounded list. The input evaluator is Boolean and the
postcondition identifies it with the exact rational coefficient test. -/
def firstFailingRoundedModel {n e : ℕ} (L : List (ErrorCoord n e → ℤ))
    (ok : (ErrorCoord n e → ℤ) → Bool) : Option (ErrorCoord n e → ℤ) :=
  L.find? (fun v => !ok v)

theorem firstFailingRoundedModel_some {n k e : ℕ} (hk : 0 < k)
    (L : List (ErrorCoord n e → ℤ)) (ok : (ErrorCoord n e → ℤ) → Bool)
    (hok : ∀ v, ok v = true ↔ integerModelRationalCoefficientTest n k e v)
    (v : ErrorCoord n e → ℤ) :
    firstFailingRoundedModel L ok = some v ↔
      ¬ correctsCoordinates n k e (fun i => (v i:ℝ)) ∧
        ∃ j, ∃ (hj : j < L.length), L[j] = v ∧
          ∀ i : ℕ, ∀ hi : i < j,
            correctsCoordinates n k e (fun t => ((L[i]'(hi.trans hj)) t : ℝ)) := by
  unfold firstFailingRoundedModel
  rw [List.find?_eq_some_iff_getElem]
  have ht (a : ErrorCoord n e → ℤ) :
      ok a = true ↔ correctsCoordinates n k e (fun i => (a i:ℝ)) :=
    (hok a).trans (integerModelRationalCoefficientTest_iff_corrects n k e hk a)
  constructor
  · rintro ⟨hv,j,hj,he,hprev⟩
    refine ⟨?_,j,hj,he,fun i hi => (ht _).mp (by simpa only [Bool.not_not] using hprev i hi)⟩
    intro h
    rw [(ht _).mpr h] at hv
    contradiction
  · rintro ⟨hv,j,hj,he,hprev⟩
    refine ⟨?_,j,hj,he,fun i hi => by simpa only [Bool.not_not] using (ht _).mpr (hprev i hi)⟩
    cases heq : ok v
    · rfl
    · exact (hv ((ht _).mp heq)).elim

theorem rounded_first_failure_none_iff_universal {n k e : ℕ} (hk : 0 < k)
    (p : ErrorCoord n e → Polynomial ℚ) (ell : ℕ) (hell : 0 < ell)
    (brackets : Finset (ℚ × ℚ)) (L : List (ErrorCoord n e → ℤ))
    (hL : ∀ v, v ∈ L ↔ v ∈ roundedIndependentModels n e p ell brackets (executableGramModel n e))
    (ok : (ErrorCoord n e → ℤ) → Bool)
    (hok : ∀ v, ok v = true ↔ integerModelRationalCoefficientTest n k e v)
    (hcovers : ∀ a ∈ decisionPositiveSet n k e (gramPolynomial n e),
      ∃ b ∈ brackets, JoinedIn (decisionPositiveSet n k e (gramPolynomial n e)) a
        (fun i => (roundedRationalBracketModel p ell b i : ℝ)/(ell:ℝ))) :
    firstFailingRoundedModel L ok = none ↔
      (∀ a, LinearIndependent ℂ (coordinatesToErrors a) → correctsCoordinates n k e a) := by
  rw [corrects_all_iff_rounded_models_executable_gram n k e hk p ell hell brackets hcovers]
  unfold firstFailingRoundedModel
  rw [List.find?_eq_none]
  have ht (a : ErrorCoord n e → ℤ) :
      ok a = true ↔ correctsCoordinates n k e (fun i => (a i:ℝ)) :=
    (hok a).trans (integerModelRationalCoefficientTest_iff_corrects n k e hk a)
  constructor <;> intro h v hv
  · have he := h v ((hL _).mpr hv)
    apply (ht _).mp
    cases hcase : ok v
    · exact (he (by simp [hcase])).elim
    · rfl
  · have he := (ht _).mpr (h v ((hL _).mp hv))
    simp [he]

#print axioms firstFailingRoundedModel_some
#print axioms rounded_first_failure_none_iff_universal
end Vienna14
