module
public import Vienna14.DecisionThreshold
public import Vienna14.DecisionDegrees
public import Vienna14.PenaltyPathInvariant

@[expose] public section
noncomputable section
namespace Vienna14
open MvPolynomial

abbrev ErrorCoord (n e : ℕ) := Fin e × Fin n × Fin n × Bool

def coordinatesToErrors {n e : ℕ} (a : ErrorCoord n e → ℝ) : Fin e → Square n :=
  fun r i j => ⟨a (r,i,j,false),a (r,i,j,true)⟩

def decisionNestedInt (n k e : ℕ) : MvPolynomial (FrameCoord n k) (MvPolynomial (ErrorCoord n e) ℤ) :=
  (sumRingEquiv ℤ (FrameCoord n k) (ErrorCoord n e))
    (rename Sum.swap (codeDecisionPolynomial n k e))

def decisionNested (n k e : ℕ) : MvPolynomial (FrameCoord n k) (MvPolynomial (ErrorCoord n e) ℝ) :=
  map (map (Int.castRingHom ℝ)) (decisionNestedInt n k e)

theorem decisionNested_degree (n k e : ℕ) : (decisionNested n k e).totalDegree ≤ 4 :=
  (totalDegree_map_le_generic _ _).trans (decisionPolynomial_bidegree (n := n) (k := k) (e := e)).2

theorem decisionNested_eval (n k e : ℕ) (a : ErrorCoord n e → ℝ) (x : FrameCoord n k → ℝ) :
    modelPolynomialValue (decisionNested n k e) a x = decisionBase (coordinatesToErrors a) x := by
  classical
  let y := decisionAssignment (coordinatesToFrame x) (coordinatesToErrors a)
  let f : IntPolynomial (DecisionCoord n k e) →+* ℝ :=
    (eval₂Hom (eval a) x : MvPolynomial (FrameCoord n k) (MvPolynomial (ErrorCoord n e) ℝ) →+* ℝ).comp
      ((map (map (Int.castRingHom ℝ))).comp
        ((sumRingEquiv ℤ (FrameCoord n k) (ErrorCoord n e)).toRingHom.comp
          (rename (Sum.swap : DecisionCoord n k e → FrameCoord n k ⊕ ErrorCoord n e)).toRingHom))
  have he : f = evalIntPolynomial y := by
    apply ringHom_ext
    · intro r
      simp [f,evalIntPolynomial]
    · intro u
      rcases u with u|u
      · obtain ⟨r,i,j,b⟩ := u
        cases b <;> simp [f, y, evalIntPolynomial, eval₂Hom_X',sumRingEquiv_X_inr,
          decisionAssignment,coordinatesToErrors]
      · obtain ⟨i,j,b⟩ := u
        cases b <;> simp [f, y, evalIntPolynomial, eval₂Hom_X', sumRingEquiv_X_inl,
          decisionAssignment,coordinatesToFrame]
  change f _ = evalIntPolynomial y _
  rw [he]

def decisionGamma (n k e : ℕ) : Polynomial (MvPolynomial (ErrorCoord n e) ℝ) :=
  penaltyDetPolynomial (decisionNested n k e) (decisionNested_degree n k e) ((k:ℝ)+1)

def correctsCoordinates (n k e : ℕ) (a : ErrorCoord n e → ℝ) : Prop :=
  ∃ X : Frame n k, Isometry X ∧
    Corrects X (Submodule.span ℂ (Set.range (coordinatesToErrors a)))

theorem decisionNested_root_iff (n k e : ℕ) (hk : 0 < k) (a : ErrorCoord n e → ℝ) :
    (∃ x, modelPolynomialValue (decisionNested n k e) a x = 0) ↔
      correctsCoordinates n k e a := by
  constructor
  · rintro ⟨x,hx⟩
    rw [decisionNested_eval,decisionBase_eq_objective,objective_zero_iff hk] at hx
    exact ⟨coordinatesToFrame x,hx⟩
  · rintro ⟨X,hX,hC⟩
    refine ⟨frameCoordinates X,?_⟩
    rw [decisionNested_eval,decisionBase_eq_objective,coordinatesToFrame_frameCoordinates,
      objective_zero_iff hk]
    exact ⟨hX,hC⟩

theorem decisionGamma_ne_zero (n k e : ℕ) : decisionGamma n k e ≠ 0 :=
  penaltyDetPolynomial_ne_zero _ _ _ (by positivity)

attribute [local irreducible] decisionNested modelPolynomialValue penaltyDetPolynomial

theorem correctsCoordinates_path_invariant (n k e : ℕ) (hk : 0 < k)
    (a : ℝ → ErrorCoord n e → ℝ) (ha : Continuous a)
    (hlead : ∀ s ∈ Set.Icc (0 : ℝ) 1, eval (a s) (decisionGamma n k e).leadingCoeff ≠ 0) :
    correctsCoordinates n k e (a 0) ↔ correctsCoordinates n k e (a 1) := by
  rw [← decisionNested_root_iff n k e hk, ← decisionNested_root_iff n k e hk]
  apply penaltyDetPolynomial_path_invariant (decisionNested n k e) (decisionNested_degree n k e)
    ((k:ℝ)+1) (by positivity) a ha ?_ ?_ hlead
  · intro s x
    rw [decisionNested_eval, decisionBase_eq_objective]
    exact objective_nonneg _ _
  · intro s hs hx
    obtain ⟨X,hX,hC⟩ := (decisionNested_root_iff n k e hk _).mp hx
    refine ⟨frameCoordinates X, ?_, (isometry_sixth_penalty_le_rank X hX).trans (by linarith)⟩
    rw [decisionNested_eval,decisionBase_eq_objective,coordinatesToFrame_frameCoordinates,
      objective_zero_iff hk]
    exact ⟨hX,hC⟩

end Vienna14
#print axioms Vienna14.decisionNested_eval
#print axioms Vienna14.correctsCoordinates_path_invariant

