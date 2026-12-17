module
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace Vienna35

open scoped BigOperators

variable {ι A : Type*} (p : Equiv.Perm ι)

abbrev Cycles := Quotient (Equiv.Perm.SameCycle.setoid p)

abbrev FixedWords := {w : ι → A // ∀ i, w (p i) = w i}

theorem fixedWord_zpow (w : FixedWords (A := A) p) (n : ℤ) (i : ι) :
    w.val ((p ^ n) i) = w.val i := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show (n : ℤ) + 1 = 1 + n by omega, zpow_add, zpow_one]
    change w.val (p ((p ^ n) i)) = w.val i
    exact (w.property _).trans ih
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = (-1) + -(n : ℤ) by omega, zpow_add, show (-1 : ℤ) = -(1 : ℤ) by decide, zpow_neg p 1, zpow_one]
    change w.val (p.symm ((p ^ (-(n : ℤ))) i)) = w.val i
    exact (by simpa using (w.property (p.symm ((p ^ (-(n : ℤ))) i))).symm :
      w.val (p.symm ((p ^ (-(n : ℤ))) i)) = w.val ((p ^ (-(n : ℤ))) i)).trans ih

def fixedWordsEquiv : FixedWords (A := A) p ≃ (Cycles p → A) where
  toFun w := Quotient.lift w.val (by
    intro i j h
    obtain ⟨n, hn⟩ := h
    rw [← hn]
    exact (fixedWord_zpow p w n i).symm)
  invFun g := ⟨fun i => g (Quotient.mk _ i), by
    intro i
    apply congrArg g
    apply Quotient.sound
    exact ⟨-1, by simp⟩⟩
  left_inv w := Subtype.ext rfl
  right_inv g := by
    funext q
    refine Quotient.inductionOn q ?_
    intro i
    rfl

noncomputable def permMatrix [Fintype ι] [Fintype A] :
    Matrix (ι → A) (ι → A) ℤ := by
  classical
  exact fun w v => if ∀ i, v (p i) = w i then 1 else 0

open scoped Classical in
noncomputable def cycleCount [Fintype ι] : ℕ := Fintype.card (Cycles p)

open scoped Classical in
theorem trace_permMatrix [Fintype ι] [Fintype A] :
    (permMatrix (A := A) p).trace = (Fintype.card A : ℤ) ^ cycleCount p := by
  classical
  calc
    _ = (Fintype.card (FixedWords (A := A) p) : ℤ) := by
      rw [Fintype.card_subtype]
      simp [Matrix.trace, Matrix.diag, permMatrix]
    _ = _ := by
      rw [Fintype.card_congr (fixedWordsEquiv (A := A) p), Fintype.card_pi]
      simp [cycleCount]

variable {S : Type*}

/-- Simultaneous, possibly distinct replica permutations on the sites. -/
noncomputable def sitePermMatrix [Fintype S] [Fintype ι] [Fintype A]
    (ps : S → Equiv.Perm ι) : Matrix (S → ι → A) (S → ι → A) ℤ := by
  classical
  exact fun w v => if ∀ s i, w s (ps s i) = v s i then 1 else 0

open scoped Classical in
theorem trace_sitePermMatrix [Fintype S] [Fintype ι] [Fintype A]
    (ps : S → Equiv.Perm ι) :
    (sitePermMatrix (A := A) ps).trace =
      ∏ s, (Fintype.card A : ℤ) ^ cycleCount (ps s) := by
  classical
  let E : {w : S → ι → A // ∀ s i, w s (ps s i) = w s i} ≃
      (∀ s, FixedWords (A := A) (ps s)) :=
    { toFun := fun w s => ⟨w.val s, w.property s⟩
      invFun := fun w => ⟨fun s => (w s).val, fun s => (w s).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = (Fintype.card {w : S → ι → A // ∀ s i, w s (ps s i) = w s i} : ℤ) := by
      rw [Fintype.card_subtype]
      simp [Matrix.trace, Matrix.diag, sitePermMatrix]
    _ = _ := by
      rw [Fintype.card_congr E, Fintype.card_pi]
      push_cast
      congr 1
      funext s
      rw [Fintype.card_congr (fixedWordsEquiv (A := A) (ps s))]
      rw [Fintype.card_pi]
      simp [cycleCount]

open scoped Classical in
theorem sitePermMatrix_mul [Fintype S] [Fintype ι] [Fintype A]
    (ps qs : S → Equiv.Perm ι) :
    sitePermMatrix (A := A) ps * sitePermMatrix qs =
      sitePermMatrix (fun s => ps s * qs s) := by
  classical
  ext w v
  rw [Matrix.mul_apply]
  let u : S → ι → A := fun s i => w s (ps s i)
  have hu (a : S → ι → A) : (∀ s i, w s (ps s i) = a s i) ↔ a = u := by
    constructor
    · intro h; funext s i; exact (h s i).symm
    · rintro rfl; exact fun _ _ => rfl
  simp only [sitePermMatrix, hu, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

#print axioms Vienna35.sitePermMatrix_mul
#print axioms Vienna35.trace_sitePermMatrix
#print axioms Vienna35.trace_permMatrix
end Vienna35

