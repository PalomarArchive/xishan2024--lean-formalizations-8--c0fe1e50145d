module

public import Vienna14.Span

@[expose] public section

namespace Vienna14
open scoped BigOperators
open Matrix

noncomputable def frobeniusSq {k : ℕ} (H : Square k) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (H i j)

theorem frobeniusSq_nonneg {k : ℕ} (H : Square k) : 0 ≤ frobeniusSq H := by
  unfold frobeniusSq
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _

theorem frobeniusSq_eq_zero_iff {k : ℕ} (H : Square k) :
    frobeniusSq H = 0 ↔ H = 0 := by
  constructor
  · intro h
    unfold frobeniusSq at h
    ext i j
    have hi := Finset.sum_eq_zero_iff_of_nonneg
      (f := fun i : Fin k => ∑ j, Complex.normSq (H i j))
      (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _) |>.mp h i (Finset.mem_univ _)
    have hj := Finset.sum_eq_zero_iff_of_nonneg
      (f := fun j : Fin k => Complex.normSq (H i j))
      (fun j _ => Complex.normSq_nonneg _) |>.mp hi j (Finset.mem_univ _)
    exact Complex.normSq_eq_zero.mp hj
  · rintro rfl
    simp [frobeniusSq]

/-- Sum of squared matrix residuals, before expanding into real coordinates. -/
noncomputable def objective {n k e : ℕ} (X : Frame n k) (A : Fin e → Square n) : ℝ :=
  frobeniusSq (isometryResidual X) + ∑ i, ∑ j, frobeniusSq (pairResidual X (A i) (A j))

theorem objective_nonneg {n k e : ℕ} (X : Frame n k) (A : Fin e → Square n) :
    0 ≤ objective X A :=
  add_nonneg (frobeniusSq_nonneg _) <|
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => frobeniusSq_nonneg _

theorem objective_zero_iff {n k e : ℕ} (hk : 0 < k) (X : Frame n k) (A : Fin e → Square n) :
    objective X A = 0 ↔
      Isometry X ∧ Corrects X (Submodule.span ℂ (Set.range A)) := by
  rw [frame_iff_residualSystem hk X A]
  constructor
  · intro h
    unfold objective at h
    have hs : 0 ≤ ∑ i, ∑ j, frobeniusSq (pairResidual X (A i) (A j)) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => frobeniusSq_nonneg _
    have hX : frobeniusSq (isometryResidual X) = 0 := by
      linarith [frobeniusSq_nonneg (isometryResidual X)]
    refine ⟨(frobeniusSq_eq_zero_iff _).mp hX, fun i j => ?_⟩
    rw [hX, zero_add] at h
    have hi := Finset.sum_eq_zero_iff_of_nonneg
      (f := fun i : Fin e => ∑ j, frobeniusSq (pairResidual X (A i) (A j)))
      (fun _ _ => Finset.sum_nonneg fun _ _ => frobeniusSq_nonneg _) |>.mp h i (Finset.mem_univ _)
    have hj := Finset.sum_eq_zero_iff_of_nonneg
      (f := fun j : Fin e => frobeniusSq (pairResidual X (A i) (A j)))
      (fun _ _ => frobeniusSq_nonneg _) |>.mp hi j (Finset.mem_univ _)
    exact (frobeniusSq_eq_zero_iff _).mp hj
  · rintro ⟨hx, h⟩
    simp [objective, hx, h, frobeniusSq]

end Vienna14

#print axioms Vienna14.objective_zero_iff
