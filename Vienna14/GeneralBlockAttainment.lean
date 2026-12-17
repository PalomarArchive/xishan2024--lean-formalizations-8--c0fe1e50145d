module
public import Vienna14.GeneralBlockPartition
public import Vienna14.TwoErrorExactExamples
@[expose] public section
namespace Vienna14
open Matrix
open scoped BigOperators Matrix

theorem blockCeil_zero_positions (n e : ℕ) :
    ∃ f : Fin (blockCeil n (e*e+1)) ↪ Fin n, ∀ j, cyclicGeneralBlock n e (f j) = none := by
  let d := e*e+1
  let k := blockCeil n d
  have hd : 0 < d := by dsimp [d]; omega
  have hk : d*k ≤ n+d-1 := by
    simpa [k,blockCeil,Nat.mul_comm] using Nat.div_mul_le_self (n+d-1) d
  have h (j : Fin k) : d*j.val < n := by
    have hmul := Nat.mul_le_mul_left d (Nat.succ_le_of_lt j.isLt)
    rw [Nat.mul_succ] at hmul
    omega
  let f : Fin k ↪ Fin n := ⟨fun j => ⟨d*j.val,h j⟩,by
    intro j l he
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hd (congrArg Fin.val he))⟩
  refine ⟨f,fun j => (blockLabelIndex e).injective (Fin.ext ?_)⟩
  rw [show (blockLabelIndex e none).val = 0 by simp [blockLabelIndex]]
  simp only [cyclicGeneralBlock,Equiv.apply_symm_apply]
  change (d*j.val) % d = 0
  exact Nat.mul_mod_right d j.val

noncomputable def coordinateEmbeddingFrame {n k : ℕ} (f : Fin k ↪ Fin n) : Frame n k :=
  fun i j => if i = f j then 1 else 0

theorem coordinateEmbeddingFrame_isometry {n k : ℕ} (f : Fin k ↪ Fin n) :
    Isometry (coordinateEmbeddingFrame f) := by
  apply Matrix.ext
  intro a b
  change ∑ j : Fin n, star (coordinateEmbeddingFrame f j a) * coordinateEmbeddingFrame f j b =
    (1 : Square k) a b
  rw [Finset.sum_eq_single (f a)]
  · by_cases he : a = b
    · subst b; simp [coordinateEmbeddingFrame]
    · simp [coordinateEmbeddingFrame,he,show f a ≠ f b from fun h => he (f.injective h)]
  · intro j _ hne
    simp [coordinateEmbeddingFrame,hne]
  · simp

theorem zeroBlockFrame_corrects {n k e : ℕ} (g : Fin n → BlockLabel e) (f : Fin k ↪ Fin n)
    (h : ∀ j, g (f j) = none) :
    Corrects (coordinateEmbeddingFrame f) (Submodule.span ℂ (Set.range (generalBlockA g))) := by
  classical
  rw [corrects_span_iff]
  rintro A ⟨a,rfl⟩ B ⟨b,rfl⟩
  have hb : generalBlockA g b * coordinateEmbeddingFrame f = 0 := by
    apply Matrix.ext
    intro i j
    by_cases he : i = f j
    · simp [generalBlockA,Matrix.diagonal_mul,coordinateEmbeddingFrame,he,h,blockLabelValue]
    · simp [generalBlockA,Matrix.diagonal_mul,coordinateEmbeddingFrame,he]
  rw [compressedPair,Matrix.mul_assoc,Matrix.mul_assoc,hb,Matrix.mul_zero,Matrix.mul_zero]
  exact IsScalar.zero _

theorem generalBlock_witness_attains {n e : ℕ} (hne : e < n) :
    ∃ A : Fin e → Square n, LinearIndependent ℂ A ∧
      (∃ X : Frame n (blockCeil n (e*e+1)), Isometry X ∧
        Corrects X (Submodule.span ℂ (Set.range A))) ∧
      ∀ (k : ℕ) (X : Frame n k), Isometry X →
        Corrects X (Submodule.span ℂ (Set.range A)) → k ≤ blockCeil n (e*e+1) := by
  let g := cyclicGeneralBlock n e
  obtain ⟨f,hf⟩ := blockCeil_zero_positions n e
  refine ⟨generalBlockA g,generalBlockA_linearIndependent g (cyclicGeneralBlock_contains_basis hne),
    ⟨coordinateEmbeddingFrame f,coordinateEmbeddingFrame_isometry f,zeroBlockFrame_corrects g f hf⟩,?_⟩
  intro k X hX hC
  refine block_upper_rank (generalBlockProj g) (generalBlockProj_sum g) (generalBlockProj_mem g) ?_ hX hC
  intro b
  exact (generalBlockProj_rank g b).trans_le (cyclicGeneralBlock_fiber_le n e b)

#print axioms generalBlock_witness_attains
end Vienna14
