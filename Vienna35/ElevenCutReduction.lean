module
public import Vienna35.GraphCharacterCut
public import Mathlib.Data.Matrix.Mul

@[expose] public section
namespace Vienna35.Eleven
noncomputable section
open scoped BigOperators Classical
open Matrix

/-- The graph cross-reduction is zero if the label difference has a nonzero
pairing with a right null vector of the graph cut matrix. -/
theorem graph_cross_zero_of_kernel {F A B : Type*} [Field F] [Fintype F] [Fintype A] [Fintype B]
    (P : FieldPhase F) (c : ℂ) (pa pa' : (A → F) → F) (pb : (B → F) → F)
    (G : Matrix A B F) (z z' w : B → F)
    (hw : G *ᵥ w = 0) (hn : dotProduct (z-z') w ≠ 0) (a a' : A → F) :
    crossReduction (splitGraphVector P c pa pb (fun x => Gᵀ *ᵥ x) z)
      (splitGraphVector P c pa' pb (fun x => Gᵀ *ᵥ x) z') a a' = 0 := by
  rw [splitGraph_crossReduction]
  have hp : ∀ x : A → F, dotProduct (Gᵀ *ᵥ x) w = 0 := by
    intro x
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hw]
    simp
  split
  · rename_i h
    exfalso
    apply hn
    change Gᵀ *ᵥ a - Gᵀ *ᵥ a' + (z-z') = 0 at h
    have ht := congrArg (fun y : B → F => dotProduct y w) h
    simpa [add_dotProduct, sub_dotProduct, hp] using ht
  · ring

/-- A single graph branch has scalar-identity reduction at a full-rank cut. -/
theorem graph_diagonal_of_injective {F A B : Type*} [Field F] [Fintype F] [Fintype A] [Fintype B]
    (P : FieldPhase F) (c : ℂ) (pa : (A → F) → F) (pb : (B → F) → F)
    (G : Matrix A B F) (z : B → F) (hG : Function.Injective Gᵀ.mulVec)
    (a a' : A → F) :
    crossReduction (splitGraphVector P c pa pb (fun x => Gᵀ *ᵥ x) z)
      (splitGraphVector P c pa pb (fun x => Gᵀ *ᵥ x) z) a a' =
        if a = a' then c * star c * (Fintype.card (B → F) : ℂ) else 0 := by
  rw [splitGraph_crossReduction]
  by_cases ha : a = a'
  · subst a'
    simp [P.zero, show (fun _ : B => (0:F)) = 0 from rfl]
  · have hne : (fun i => (Gᵀ *ᵥ a) i - (Gᵀ *ᵥ a') i + (z i - z i)) ≠ 0 := by
      intro h
      apply ha
      apply hG
      funext i
      exact sub_eq_zero.mp (by simpa using congrFun h i)
    rw [if_neg hne, if_neg ha, mul_zero]

/-- A computational-basis branch of the ternary code. -/
def basisBranch {A B : Type*} (x : A × B) (y : A × B) : ℂ :=
  if x = y then 1 else 0

theorem basisBranch_cross {A B : Type*} [Fintype B]
    (x y : A × B) (a a' : A) :
    crossReduction (basisBranch x) (basisBranch y) a a' =
      if x.1 = a ∧ y.1 = a' ∧ x.2 = y.2 then 1 else 0 := by
  simp only [crossReduction, basisBranch, Prod.ext_iff, apply_ite, star_one, star_zero]
  by_cases h₁ : x.1 = a <;> by_cases h₂ : y.1 = a' <;>
    by_cases h₃ : x.2 = y.2
  all_goals simp [h₁, h₂, h₃, ite_mul, mul_ite, eq_comm]

end
end Vienna35.Eleven
