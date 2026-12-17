module
public import Vienna14.FiniteCoefficientTests
public import Vienna14.RationalInnerDecision
public section
noncomputable section
namespace Vienna14
open MvPolynomial

def modelRationalInnerPolynomial (n k e : ℕ) (a : ErrorCoord n e → ℤ) :
    MvPolynomial (FrameCoord n k) ℚ :=
  map ((eval (fun i => (a i : ℚ))).comp (map (Int.castRingHom ℚ))) (decisionNestedInt n k e)

theorem modelRationalInnerPolynomial_cast (n k e : ℕ) (a : ErrorCoord n e → ℤ) :
    map (Rat.castHom ℝ) (modelRationalInnerPolynomial n k e a) =
      modelInnerPolynomial n k e (fun i => (a i : ℝ)) := by
  have h :
      (Rat.castHom ℝ).comp ((eval (fun i => (a i : ℚ))).comp (map (Int.castRingHom ℚ))) =
        (eval (fun i => (a i : ℝ))).comp (map (Int.castRingHom ℝ)) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp
    · intro i
      simp
  simp only [modelRationalInnerPolynomial,modelInnerPolynomial,decisionNested,map_map,h]

theorem modelRationalInnerPolynomial_degree (n k e : ℕ) (a : ErrorCoord n e → ℤ) :
    (modelRationalInnerPolynomial n k e a).totalDegree ≤ 4 :=
  (totalDegree_map_le_generic _ _).trans (decisionPolynomial_bidegree (n := n) (k := k) (e := e)).2

abbrev integerModelRationalCoefficientTest (n k e : ℕ) (a : ErrorCoord n e → ℤ) : Prop :=
  0 < rationalLeadingCoefficientSignature
      (rationalInnerTraceMatrix (modelRationalInnerPolynomial n k e a)
        (modelRationalInnerPolynomial_degree n k e a) ((k : ℚ) + 1) 2) +
      rationalLeadingCoefficientSignature
      (rationalInnerTraceMatrix (modelRationalInnerPolynomial n k e a)
        (modelRationalInnerPolynomial_degree n k e a) ((k : ℚ) + 1) 1)

theorem integerModelRationalCoefficientTest_iff_corrects (n k e : ℕ) (hk : 0 < k)
    (a : ErrorCoord n e → ℤ) :
    integerModelRationalCoefficientTest n k e a ↔
      correctsCoordinates n k e (fun i => (a i : ℝ)) := by
  let a' : ErrorCoord n e → ℝ := fun i => a i
  let P := modelRationalInnerPolynomial n k e a
  have heq : map (Rat.castHom ℝ) P = modelInnerPolynomial n k e a' :=
    modelRationalInnerPolynomial_cast n k e a
  have he (x : FrameCoord n k → ℝ) : eval x (map (Rat.castHom ℝ) P) =
      objective (coordinatesToFrame x) (coordinatesToErrors a') := by
    rw [heq,modelInnerPolynomial_eval,decisionNested_eval,decisionBase_eq_objective]
  have hp : Continuous (fun x : FrameCoord n k → ℝ => eval x (map (Rat.castHom ℝ) P)) :=
    mvPolynomial_real_eval_continuous _
  have hn (x : FrameCoord n k → ℝ) : 0 ≤ eval x (map (Rat.castHom ℝ) P) := by
    rw [he]
    exact objective_nonneg _ _
  have hr : (∃ x, eval x (map (Rat.castHom ℝ) P) = 0) ↔ correctsCoordinates n k e a' := by
    simp_rw [heq,modelInnerPolynomial_eval n k e a']
    exact decisionNested_root_iff n k e hk a'
  have hw : (∃ x, eval x (map (Rat.castHom ℝ) P) = 0) →
      ∃ x, eval x (map (Rat.castHom ℝ) P) = 0 ∧ sixthPenalty x ≤ (k : ℝ) := by
    intro h
    obtain ⟨X,hX,hC⟩ := hr.mp h
    refine ⟨frameCoordinates X,?_,isometry_sixth_penalty_le_rank X hX⟩
    rw [he, coordinatesToFrame_frameCoordinates, objective_zero_iff hk]
    exact ⟨hX,hC⟩
  have hx : (((k:ℚ)+1:ℚ):ℝ) = (k:ℝ)+1 := by push_cast; rfl
  have ht := exact_inner_rational_leading_sign_test P (modelRationalInnerPolynomial_degree n k e a)
    hp hn (k : ℝ) ((k:ℚ)+1) (by rw [hx]; exact lt_add_one _) (by rw [hx]; positivity) hw
  exact ht.symm.trans hr

theorem corrects_all_iff_finite_rational_coefficient_tests (n k e : ℕ) (hk : 0 < k) :
    ∃ L : Set (ErrorCoord n e → ℤ), L.Finite ∧
      ((∀ a, LinearIndependent ℂ (coordinatesToErrors a) → correctsCoordinates n k e a) ↔
        ∀ a ∈ L, LinearIndependent ℂ (coordinatesToErrors (fun i => (a i : ℝ))) →
          integerModelRationalCoefficientTest n k e a) := by
  obtain ⟨L,hL,h⟩ := corrects_all_iff_finite_integer_models n k e hk
  exact ⟨L,hL,h.trans (by simp_rw [integerModelRationalCoefficientTest_iff_corrects n k e hk])⟩

#print axioms corrects_all_iff_finite_rational_coefficient_tests
end Vienna14

