module

public import Vienna14.Model
public import Mathlib.Tactic

@[expose] public section

namespace Vienna14
open Matrix
open scoped BigOperators Matrix

theorem IsScalar.zero (k : ℕ) : IsScalar (0 : Square k) :=
  ⟨0, (zero_smul _ _).symm⟩

theorem IsScalar.add {k : ℕ} {H K : Square k} (h : IsScalar H) (j : IsScalar K) :
    IsScalar (H + K) := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := j
  exact ⟨a + b, (add_smul _ _ _).symm⟩

theorem IsScalar.smul {k : ℕ} (a : ℂ) {H : Square k} (h : IsScalar H) :
    IsScalar (a • H) := by
  obtain ⟨b, rfl⟩ := h
  exact ⟨a * b, smul_smul _ _ _⟩

/-- Testing all pairs in a spanning family is equivalent to testing the whole error space. -/
theorem corrects_span_iff {n k : ℕ} (X : Frame n k) (s : Set (Square n)) :
    Corrects X (Submodule.span ℂ s) ↔
      ∀ A ∈ s, ∀ B ∈ s, IsScalar (compressedPair X A B) := by
  constructor
  · intro h A hA B hB
    exact h A (Submodule.subset_span hA) B (Submodule.subset_span hB)
  · intro h A hA B hB
    refine Submodule.span_induction₂
      (p := fun A B _ _ => IsScalar (compressedPair X A B))
      (fun A B hA hB => h A hA B hB) ?_ ?_ ?_ ?_ ?_ ?_ hA hB
    · intro B hB
      simpa only [compressedPair, Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul]
        using IsScalar.zero k
    · intro A hA
      simpa only [compressedPair, Matrix.mul_zero, Matrix.zero_mul] using IsScalar.zero k
    · intro A B C hA hB hC hAC hBC
      unfold compressedPair at *
      simpa only [Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul] using hAC.add hBC
    · intro A B C hA hB hC hAB hAC
      unfold compressedPair at *
      simpa only [Matrix.mul_add, Matrix.add_mul] using hAB.add hAC
    · intro a A B hA hB hAB
      unfold compressedPair at *
      simpa only [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul] using hAB.smul (star a)
    · intro a A B hA hB hAB
      unfold compressedPair at *
      simpa only [Matrix.mul_smul, Matrix.smul_mul] using hAB.smul a

/-- The first residual in the manuscript, written in complex matrix coordinates. -/
def isometryResidual {n k : ℕ} (X : Frame n k) : Square k := Xᴴ * X - 1

/-- The trace-free pair residual, with division by k avoided. -/
def pairResidual {n k : ℕ} (X : Frame n k) (A B : Square n) : Square k :=
  (k : ℂ) • compressedPair X A B - Matrix.trace (compressedPair X A B) • 1

theorem frame_iff_residualSystem {n k e : ℕ} (hk : 0 < k) (X : Frame n k)
    (A : Fin e → Square n) :
    (Isometry X ∧ Corrects X (Submodule.span ℂ (Set.range A))) ↔
      isometryResidual X = 0 ∧ ∀ i j, pairResidual X (A i) (A j) = 0 := by
  rw [corrects_span_iff]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨sub_eq_zero.mpr hx, fun i j =>
      (scalar_iff_trace_residual_zero hk _).mp (h _ ⟨i, rfl⟩ _ ⟨j, rfl⟩)⟩
  · rintro ⟨hx, h⟩
    refine ⟨sub_eq_zero.mp hx, ?_⟩
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact (scalar_iff_trace_residual_zero hk _).mpr (h i j)

end Vienna14

#print axioms Vienna14.corrects_span_iff
#print axioms Vienna14.frame_iff_residualSystem
