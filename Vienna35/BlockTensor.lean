module
public import Vienna35.TensorMoment

@[expose] public section
namespace Vienna35
open scoped BigOperators Classical

variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]

theorem tensorMatrix_mul (M N : I → Matrix X X ℂ) :
    tensorMatrix M * tensorMatrix N = tensorMatrix (fun i => M i * N i) := by
  ext x y
  simp only [Matrix.mul_apply, tensorMatrix, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : I) (j : X) => M i (x i) j * N i j (y i))).symm

omit [Fintype X] [DecidableEq I] in
theorem tensorMatrix_one :
    tensorMatrix (fun _ : I => (1 : Matrix X X ℂ)) = 1 := by
  ext x y
  simp only [tensorMatrix, Matrix.one_apply]
  by_cases h : x = y
  · subst y
    simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! h'
      exact h (funext h')
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

theorem orderedProduct_tensor (n : ℕ) (F : Fin n → I → Matrix X X ℂ) :
    orderedProduct n (fun j => tensorMatrix (F j)) =
      tensorMatrix (fun i => orderedProduct n (fun j => F j i)) := by
  induction n with
  | zero => exact (tensorMatrix_one (X := X) (I := I)).symm
  | succ n ih =>
    rw [orderedProduct, ih, tensorMatrix_mul]
    rfl

/-- A matrix placed in a single tensor factor and identities elsewhere. -/
noncomputable def onFactor (j : I) (M : Matrix X X ℂ) :
    I → Matrix X X ℂ :=
  fun i => if j = i then M else 1

theorem orderedProduct_same {Y : Type*} [Monoid Y] (n : ℕ) :
    orderedProduct n (fun _ => (1 : Y)) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [orderedProduct, ih]

private theorem orderedProduct_onFactor (n : ℕ) (M : Fin n → Matrix X X ℂ)
    (i : Fin n) :
    orderedProduct n (fun j => onFactor j (M j) i) = M i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa [orderedProduct, onFactor, Fin.succ_ne_zero] using
        congrArg (M 0 * ·) (orderedProduct_same (Y := Matrix X X ℂ) n)
    · simpa [orderedProduct, onFactor, Ne.symm (Fin.succ_ne_zero k)]
        using ih (fun j => M j.succ) k

/-- Ordered multiplication of one-factor matrices recovers their actual tensor product. -/
theorem orderedProduct_factor_matrices (n : ℕ) (M : Fin n → Matrix X X ℂ) :
    orderedProduct n (fun j => tensorMatrix (onFactor j (M j))) =
      tensorMatrix M := by
  rw [orderedProduct_tensor]
  congr 1
  funext i
  exact orderedProduct_onFactor n M i

#print axioms Vienna35.orderedProduct_factor_matrices
end Vienna35
