module
public import Vienna14.InnerExactDecision
public import Vienna14.FiniteIntegerGrid
public section
noncomputable section
namespace Vienna14
open MvPolynomial

@[expose] def modelInnerPolynomial (n k e : ℕ) (a : ErrorCoord n e → ℝ) :
    MvPolynomial (FrameCoord n k) ℝ := map (eval a) (decisionNested n k e)

theorem modelInnerPolynomial_degree (n k e : ℕ) (a : ErrorCoord n e → ℝ) :
    (modelInnerPolynomial n k e a).totalDegree ≤ 4 :=
  (totalDegree_map_le_generic _ _).trans (decisionNested_degree n k e)

theorem modelInnerPolynomial_eval (n k e : ℕ) (a : ErrorCoord n e → ℝ) (x : FrameCoord n k → ℝ) :
    eval x (modelInnerPolynomial n k e a) = modelPolynomialValue (decisionNested n k e) a x := by
  rw [modelInnerPolynomial, eval_map]
  rfl

def modelCoefficientTest (n k e : ℕ) (a : ErrorCoord n e → ℝ) : Prop :=
  0 < leadingCoefficientSignature
      (innerSymbolicTraceMatrix (modelInnerPolynomial n k e a)
        (modelInnerPolynomial_degree n k e a) ((k : ℝ) + 1) 2) +
      leadingCoefficientSignature
      (innerSymbolicTraceMatrix (modelInnerPolynomial n k e a)
        (modelInnerPolynomial_degree n k e a) ((k : ℝ) + 1) 1)

theorem modelCoefficientTest_iff_correctsCoordinates (n k e : ℕ) (hk : 0 < k)
    (a : ErrorCoord n e → ℝ) : modelCoefficientTest n k e a ↔ correctsCoordinates n k e a := by
  let P := modelInnerPolynomial n k e a
  have he (x : FrameCoord n k → ℝ) : eval x P =
      objective (coordinatesToFrame x) (coordinatesToErrors a) := by
    rw [modelInnerPolynomial_eval,decisionNested_eval,decisionBase_eq_objective]
  have hp : Continuous (fun x : FrameCoord n k → ℝ => eval x P) :=
    mvPolynomial_real_eval_continuous P
  have hn (x : FrameCoord n k → ℝ) : 0 ≤ eval x P := by rw [he]; exact objective_nonneg _ _
  have hr : (∃ x, eval x P = 0) ↔ correctsCoordinates n k e a := by
    have h : (∃ x, eval x P = 0) ↔ (∃ x, modelPolynomialValue (decisionNested n k e) a x = 0) :=
      exists_congr (fun x => congrArg (· = 0) (modelInnerPolynomial_eval n k e a x) |>.to_iff)
    exact h.trans (decisionNested_root_iff n k e hk a)
  have hw : (∃ x, eval x P = 0) → ∃ x, eval x P = 0 ∧ sixthPenalty x ≤ (k : ℝ) := by
    intro h
    obtain ⟨X,hX,hC⟩ := hr.mp h
    refine ⟨frameCoordinates X,?_,isometry_sixth_penalty_le_rank X hX⟩
    rw [he, coordinatesToFrame_frameCoordinates, objective_zero_iff hk]
    exact ⟨hX,hC⟩
  have ht := exact_inner_leading_sign_test P (modelInnerPolynomial_degree n k e a)
    hp hn (k : ℝ) ((k:ℝ)+1) (lt_add_one _) (by positivity) hw
  exact ht.symm.trans hr

/-- All independent error models can be checked by finitely many coefficient
tests on integral model coordinates. -/
theorem corrects_all_iff_finite_coefficient_tests (n k e : ℕ) (hk : 0 < k) :
    ∃ L : Set (ErrorCoord n e → ℤ), L.Finite ∧
      ((∀ a, LinearIndependent ℂ (coordinatesToErrors a) → correctsCoordinates n k e a) ↔
        ∀ a ∈ L, LinearIndependent ℂ (coordinatesToErrors (fun i => (a i : ℝ))) →
          modelCoefficientTest n k e (fun i => (a i : ℝ))) := by
  obtain ⟨L,hL,h⟩ := corrects_all_iff_finite_integer_models n k e hk
  exact ⟨L,hL,h.trans (by simp_rw [modelCoefficientTest_iff_correctsCoordinates n k e hk])⟩

#print axioms corrects_all_iff_finite_coefficient_tests
end Vienna14

