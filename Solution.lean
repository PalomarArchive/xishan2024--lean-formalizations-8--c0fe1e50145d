module
public import Vienna14.ExecutableVienna14Outcome
public import Vienna35.ThirteenComplete
public import Vienna35.FifteenAME
public import Vienna35.GeneralOddComplete
public import Vienna14.Vienna14Main
public import Vienna14.ExecutableCodeObjective
public import Vienna14.ExecutableRoundedDecision
public import Vienna14.ExecutableOuterCoordinate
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

theorem ame_13_range {d : ℕ} (hd : 139 ≤ d) :
    ∃ v : Config 13 d → ℂ, AME v := by
  exact Vienna35.ame13_manuscript_range d hd

theorem ame_15_range {d : ℕ} (hd : 26671 ≤ d) :
    ∃ v : Config 15 d → ℂ, AME v := by
  exact Vienna35.ame15_range hd

theorem ame_odd_range {k d : ℕ} (hk : 0 < k) (hd : 1 + oddManuscriptM k * oddManuscriptJstar k ≤ d) :
    ∃ v : Config (2*k+1) d → ℂ, AME v := by
  exact Vienna35.ame_odd_manuscript_range hk hd

theorem exact_worst_case {n e : ℕ} (hn : 0 < n) (he : e ≤ n*n) :
    let k := blockCeil n (e*e+1)
    let δ := (e*e+1)*k-n
    let b := min k δ
    if e < n then
      if k ≤ 2 ∨ b*(2*δ-b) ≤ e*e then
        ExactDimensionalGuarantee n e k
      else
        ∃ L : Finset (ErrorCoord n e → ℤ),
          L.card ≤ (3+4*e+8*(4*(2*n*k)+7)*5^(2*n*k))^(2*e*n^2) ∧
          ExactDimensionalGuarantee n e (k-1 + ∏ v ∈ L, binaryCodeFactor n k e v) ∧
          ∀ v ∈ L, binaryCodeFactor n k e v = 0 →
            LinearIndependent ℂ (coordinatesToErrors (fun i => (v i:ℝ))) ∧
            ∀ j (X : Frame n j), Isometry X →
              Corrects X (Submodule.span ℂ (Set.range (coordinatesToErrors (fun i => (v i:ℝ))))) →
              j ≤ k-1
    else ExactDimensionalGuarantee n e 1 := by
  exact Vienna14.vienna14_exact_worst_case hn he

end Palomar
