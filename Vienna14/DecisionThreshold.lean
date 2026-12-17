module
public import Vienna14.DecisionPenalty
public import Vienna14.DecisionPolynomial
public import Vienna14.DescentRank

@[expose] public section
namespace Vienna14
open Matrix
open scoped Matrix BigOperators

abbrev FrameCoord (n k : ℕ) := Fin n × Fin k × Bool

def coordinatesToFrame {n k : ℕ} (x : FrameCoord n k → ℝ) : Frame n k :=
  fun i j => ⟨x (i,j,false), x (i,j,true)⟩

def frameCoordinates {n k : ℕ} (X : Frame n k) : FrameCoord n k → ℝ :=
  fun z => if z.2.2 then (X z.1 z.2.1).im else (X z.1 z.2.1).re

theorem coordinatesToFrame_frameCoordinates {n k : ℕ} (X : Frame n k) :
    coordinatesToFrame (frameCoordinates X) = X := by
  ext i j
  rfl

theorem coordinatesToFrame_continuous {n k : ℕ} :
    Continuous (coordinatesToFrame : (FrameCoord n k → ℝ) → Frame n k) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have he (x : FrameCoord n k → ℝ) : coordinatesToFrame x i j =
      (x (i,j,false) : ℂ) + (x (i,j,true) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [coordinatesToFrame, Complex.mul_re, Complex.mul_im]
  simp_rw [he]
  exact (Complex.continuous_ofReal.comp (continuous_apply _)).add
    ((Complex.continuous_ofReal.comp (continuous_apply _)).mul continuous_const)

private theorem real_sixth_le_sq (x : ℝ) (h : x^2 ≤ 1) : x^6 ≤ x^2 := by
  have hh : (x^2)^2 ≤ 1 := pow_le_one₀ (sq_nonneg x) h
  calc
    x^6 = x^2 * (x^2)^2 := by ring
    _ ≤ x^2 * 1 := mul_le_mul_of_nonneg_left hh (sq_nonneg x)
    _ = x^2 := mul_one _

theorem isometry_sixth_penalty_le_rank {n k : ℕ} (X : Frame n k) (hX : Isometry X) :
    sixthPenalty (frameCoordinates X) ≤ (k : ℝ) := by
  have htrace := congrArg Complex.re (trace_conjTranspose_self_eq_normSq X)
  change (Xᴴ * X).trace.re = (↑(∑ i : Fin k, ∑ j : Fin n, Complex.normSq (X j i)) : ℂ).re at htrace
  rw [show Xᴴ * X = 1 from hX, Matrix.trace_one, Fintype.card_fin,
    Complex.natCast_re, Complex.ofReal_re] at htrace
  rw [htrace, Finset.sum_comm]
  simp only [sixthPenalty, Fintype.sum_prod_type, Fintype.sum_bool, frameCoordinates,
    ite_true, Bool.false_eq_true, ite_false]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have hsq := isometry_entry_normSq_le_one X hX i j
  rw [Complex.normSq_apply] at hsq ⊢
  have hr : (X i j).re^2 ≤ 1 := by nlinarith [sq_nonneg (X i j).im]
  have hi : (X i j).im^2 ≤ 1 := by nlinarith [sq_nonneg (X i j).re]
  linarith [real_sixth_le_sq _ hr, real_sixth_le_sq _ hi]

noncomputable def decisionBase {n k e : ℕ} (A : Fin e → Square n) (x : FrameCoord n k → ℝ) : ℝ :=
  evalIntPolynomial (decisionAssignment (coordinatesToFrame x) A) (codeDecisionPolynomial n k e)

theorem decisionBase_eq_objective {n k e : ℕ} (A : Fin e → Square n)
    (x : FrameCoord n k → ℝ) : decisionBase A x = objective (coordinatesToFrame x) A :=
  codeDecisionPolynomial_eval _ _

theorem objective_continuous {n k e : ℕ} (A : Fin e → Square n) :
    Continuous (fun X : Frame n k => objective X A) := by
  have hi : Continuous (isometryResidual : Frame n k → Square k) :=
    (continuous_id.matrix_conjTranspose.matrix_mul continuous_id).sub continuous_const
  have hp (B C : Square n) : Continuous (fun X : Frame n k => compressedPair X B C) :=
    ((continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul
      continuous_const).matrix_mul continuous_id
  have hr (B C : Square n) : Continuous (fun X : Frame n k => pairResidual X B C) := by
    unfold pairResidual
    exact ((continuous_const : Continuous (fun _ : Frame n k => (k : ℂ))).smul (hp B C)).sub
      ((complex_trace_continuous.comp (hp B C)).smul
        (continuous_const : Continuous (fun _ : Frame n k => (1 : Square k))))
  unfold objective
  exact (frobeniusSq_continuous.comp hi).add (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => frobeniusSq_continuous.comp (hr (A i) (A j)))

/-- For the actual symbolic base polynomial, a code bounds the perturbed
minimum by k for all t≥0, and no code eventually forces it above k+1. -/
theorem decisionPenalty_dichotomy {n k e : ℕ} (A : Fin e → Square n) (hk : 0 < k) :
    (∃ X : Frame n k, Isometry X ∧ Corrects X (Submodule.span ℂ (Set.range A))) ↔
      ∀ t ≥ 0, ∃ x : FrameCoord n k → ℝ, penalizedObjective (decisionBase A) t x ≤ (k : ℝ) := by
  constructor
  · rintro ⟨X,hX,hC⟩ t _
    refine ⟨frameCoordinates X, ?_⟩
    have hz : decisionBase A (frameCoordinates X) = 0 := by
      rw [decisionBase_eq_objective, coordinatesToFrame_frameCoordinates,
        objective_zero_iff hk]
      exact ⟨hX,hC⟩
    simpa only [penalizedObjective, hz, mul_zero, zero_add] using isometry_sixth_penalty_le_rank X hX
  · intro h
    by_contra! hno
    have hp : Continuous (decisionBase A : (FrameCoord n k → ℝ) → ℝ) := by
      simp_rw [show decisionBase A = fun x => objective (coordinatesToFrame x) A
        from funext (decisionBase_eq_objective A)]
      exact (objective_continuous A).comp coordinatesToFrame_continuous
    obtain ⟨T,hT⟩ := penalizedObjective_eventually_gt_of_no_zero (decisionBase A) hp
      (fun x => decisionBase_eq_objective A x ▸ objective_nonneg _ A)
      (fun x hx => hno (coordinatesToFrame x)
        ((codeDecisionPolynomial_zero_iff hk _ A).mp hx).1
        ((codeDecisionPolynomial_zero_iff hk _ A).mp hx).2)
      ((k : ℝ)+1) (by positivity)
    obtain ⟨x,hx⟩ := h (max T 0) (le_max_right _ _)
    exact (not_lt_of_ge hx) ((lt_add_one _).trans (hT _ (le_max_left _ _) x))

end Vienna14
#print axioms Vienna14.isometry_sixth_penalty_le_rank
#print axioms Vienna14.decisionPenalty_dichotomy

