module
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Field.Defs

@[expose] public section
namespace Vienna35.Eleven

open Matrix

section
variable {K A B : Type*} [Field K] [Fintype A] [Fintype B]

theorem injective_of_left_inverse [DecidableEq B]
    {M : Matrix A B K} {L : Matrix B A K} (h : L * M = 1) :
    Function.Injective M.mulVec := by
  intro x y he
  have hc : (L * M) *ᵥ x = (L * M) *ᵥ y := by
    simpa only [← Matrix.mulVec_mulVec] using congrArg L.mulVec he
  simpa only [h, Matrix.one_mulVec] using hc

theorem surjective_of_right_inverse [DecidableEq A]
    {M : Matrix A B K} {R : Matrix B A K} (h : M * R = 1) :
    Function.Surjective M.mulVec := by
  intro x
  exact ⟨R *ᵥ x, by rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]⟩

def augmentByCoordinate [DecidableEq B] (M : Matrix A B K) (p : B) :
    Matrix (A ⊕ Unit) B K :=
  Matrix.of fun i j => i.elim (fun a => M a j) (fun _ => if j = p then 1 else 0)

/-- Certify a one-dimensional kernel by adjoining a single coordinate row.
The checker needs only a normalized null vector and an explicit left inverse. -/
theorem kernel_line_of_augmented_inverse [DecidableEq B]
    {M : Matrix A B K} {L : Matrix B (A ⊕ Unit) K}
    {p : B} {w x : B → K}
    (hL : L * augmentByCoordinate M p = 1)
    (hw : M *ᵥ w = 0) (hp : w p = 1) (hx : M *ᵥ x = 0) :
    x = x p • w := by
  let N := augmentByCoordinate M p
  apply injective_of_left_inverse (M := N) (L := L) hL
  funext i
  cases i with
  | inl a =>
    change (M *ᵥ x) a = (M *ᵥ (x p • w)) a
    rw [Matrix.mulVec_smul, hx, hw]
    simp
  | inr u =>
    simp [Matrix.mulVec, dotProduct, N, augmentByCoordinate, Finset.sum_ite_eq', hp]

end
end Vienna35.Eleven
