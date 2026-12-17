module
public import Vienna35.PerturbedMinimum
public import Vienna35.Witness

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators

def realCoord (D : ℕ) (j : Fin D) : Fin (D+D) :=
  finSumFinEquiv (Sum.inl j)

def imagCoord (D : ℕ) (j : Fin D) : Fin (D+D) :=
  finSumFinEquiv (Sum.inr j)

def coordState (D : ℕ) (x : Fin (D+D) → ℝ) : Fin D → ℂ :=
  amplitude (realCoord D) (imagCoord D) x

theorem coordState_sum {D : ℕ} (x : Fin (D+D) → ℝ) :
    (∑ j, Complex.normSq (coordState D x j)) = ∑ j, x j ^ 2 := by
  rw [← Equiv.sum_comp finSumFinEquiv]
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [coordState, realCoord, imagCoord, amplitude, Complex.normSq_apply, pow_two]

def stateCoord (D : ℕ) (v : Fin D → ℂ) : Fin (D+D) → ℝ :=
   Sum.elim (fun j => (v j).re) (fun j => (v j).im) ∘ finSumFinEquiv.symm

theorem coordState_stateCoord {D : ℕ} (v : Fin D → ℂ) :
    coordState D (stateCoord D v) = v := by
  funext j
  apply Complex.ext <;> simp only [coordState,stateCoord, realCoord, imagCoord, amplitude, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]

theorem stateCoord_coordState {D : ℕ} (x : Fin (D+D) → ℝ) :
    stateCoord D (coordState D x) = x := by
  ext j
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases j <;> simp only [coordState,stateCoord, realCoord, imagCoord, amplitude, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]

#print axioms Vienna35.coordState_sum
end
end Vienna35
