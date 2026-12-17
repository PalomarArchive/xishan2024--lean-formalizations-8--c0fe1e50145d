module
public import Vienna14.CompressionTheorem
public import Vienna14.FiniteRationalTests
public import Vienna14.ManyErrorExact
public import Vienna14.TwoErrorExactExamples
public import Vienna35.ExactCriterion
public import Vienna35.ElevenAME

@[expose] public section
open Vienna14 Vienna35 Vienna35.Eleven
open Matrix
open scoped BigOperators Matrix
namespace Palomar

theorem scalar_compression {n k m : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (H : Fin m → Square n) (hH : ∀ j, (H j)ᴴ = H j)
    (hbound : let h := (m+1)*k-n; let b := min h k; b*(2*h-b) ≤ m) :
    ∃ X : Frame n k, Isometry X ∧ ∀ j, IsScalar (compress X (H j)) := by
  exact Vienna14.common_scalar_compression hk hkn H hH hbound

theorem finite_rank_criterion (n k e : ℕ) (hk : 0 < k) :
    ∃ L : Set (ErrorCoord n e → ℤ), L.Finite ∧
      ((∀ a, LinearIndependent ℂ (coordinatesToErrors a) → correctsCoordinates n k e a) ↔
        ∀ a ∈ L, LinearIndependent ℂ (coordinatesToErrors (fun i => (a i : ℝ))) →
          integerModelRationalCoefficientTest n k e a) := by
  exact Vienna14.corrects_all_iff_finite_rational_coefficient_tests n k e hk

theorem exact_many_errors {n e : ℕ} (hn0 : 0 < n) (hn : n ≤ e) (he : e ≤ n*n) :
    ExactGuaranteedCode n e 1 := by
  exact Vienna14.exactGuaranteedCode_manyErrors hn0 hn he

theorem exact_two_errors_13 : ExactGuaranteedCode 13 2 3 := by
  exact Vienna14.exactGuaranteedCode_2_13

theorem exact_two_errors_18 : ExactGuaranteedCode 18 2 4 := by
  exact Vienna14.exactGuaranteedCode_2_18

theorem ame_integer_criterion {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) :
    (∃ v : Config n d → ℂ, AME v) ↔
      let r := cutoffOrder (d^n) (heightBound n d)
      ((d^(n/2) : ℕ) : ℤ)^r * AMEnumerationInt n d r ≥
      (((2*r).factorial : ℕ) : ℤ) * (((n.choose (n/2) : ℕ) : ℤ) * (((d^(n/2) : ℕ) : ℤ)-1))^r := by
  exact Vienna35.AME_iff_integer_criterion hn hd

theorem ame_11_12 : AME ameVector := by
  exact Vienna35.Eleven.ame11_12

end Palomar
