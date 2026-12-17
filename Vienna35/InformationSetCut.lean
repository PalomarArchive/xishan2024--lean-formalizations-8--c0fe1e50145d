module
public import Vienna35.OddCouplingCore

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical

/-- Equal-amplitude code vector; injectivity of the information cut gives a unique term. -/
def codeVector {T X : Type*} [Fintype T] (e : T → X) (w : ℂ) (x : X) : ℂ :=
  ∑ t, if e t = x then w else 0

theorem codeVector_pair_of_equiv {T A B : Type*} [Fintype T]
    (a : T ≃ A) (b : T ≃ B) (w : ℂ) (x : A × B) :
    codeVector (fun t => (a t,b t)) w x =
      if b (a.symm x.1) = x.2 then w else 0 := by
  have he (t : T) : ((a t,b t) = x) ↔ t = a.symm x.1 ∧ b (a.symm x.1) = x.2 := by
    rcases x with ⟨i,j⟩
    constructor
    · intro h
      have ha := a.injective (by simpa using congrArg Prod.fst h : a t = a (a.symm i))
      exact ⟨ha, by simpa [← ha] using congrArg Prod.snd h⟩
    · rintro ⟨rfl,h⟩
      simp [h]
  classical
  simp_rw [codeVector, he, ite_and]
  simp

theorem informationSetCut_reduction {T A B : Type*} [Fintype T] [Fintype B]
    (a : T ≃ A) (b : T ≃ B) (w : ℂ) (i j : A) :
    crossReduction (codeVector (fun t => (a t,b t)) w) (codeVector (fun t => (a t,b t)) w) i j =
      if i = j then w * star w else 0 := by
  simp only [crossReduction, codeVector_pair_of_equiv]
  by_cases h : i = j
  · subst j
    simp [apply_ite, ite_mul, mul_ite, eq_comm]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hi : b (a.symm i) = x
    · have hj : b (a.symm j) ≠ x := by
        intro hj
        exact h (a.symm.injective (b.injective (hi.trans hj.symm)))
      simp [hi, hj]
    · simp [hi]

#print axioms Vienna35.informationSetCut_reduction
end
end Vienna35
