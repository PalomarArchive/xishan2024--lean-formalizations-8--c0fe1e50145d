module
public import Vienna35.ElevenCutReduction

@[expose] public section
namespace Vienna35.Eleven
noncomputable section
open scoped BigOperators Classical

theorem balanced_fibers {E A : Type*} [AddGroup E] [AddGroup A] [Fintype E] [Fintype A]
    (f : E →+ A) (hs : Function.Surjective f) (x : A) :
    (∑ i : E, if f i = x then (1:ℂ) else 0) * Fintype.card A = Fintype.card E := by
  let N (a : A) := ∑ i : E, if f i = a then (1:ℂ) else 0
  have he (a b : A) : N a = N b := by
    obtain ⟨d, hd⟩ := hs (-b+a)
    unfold N
    rw [← Equiv.sum_comp (Equiv.addRight d)]
    apply Finset.sum_congr rfl
    intro i _
    change (if f (i+d) = a then (1:ℂ) else 0) = _
    rw [map_add, hd]
    have hiff : f i + (-b+a) = a ↔ f i = b := by
      constructor
      · intro hh
        have hz : (f i + -b) + a = 0 + a := by simpa [add_assoc] using hh
        have hh0 := add_right_cancel hz
        exact (add_neg_eq_zero.mp hh0)
      · intro hh
        simp [hh, ← add_assoc]
    simp [hiff]
  have hh : (∑ a : A, N a) = Fintype.card E := by
    unfold N
    rw [Finset.sum_comm]
    simp
  rw [show (∑ i : E, if f i = x then (1:ℂ) else 0) = N x from rfl, mul_comm]
  rw [← hh]
  simp [he _ x]

/-- Ternary computational-basis branches have diagonal reductions once all
distinct pairs with an equal traced ternary string are eliminated by the
graph block. The accessible string is exactly uniform when it is surjective. -/
theorem balanced_graph_superposition {T A B C D : Type*}
    [AddGroup T] [AddGroup A] [Fintype T] [Fintype A] [Fintype B] [Fintype D]
    (f : T →+ A) (hs : Function.Surjective f) (g : T → B)
    (V : T → C × D → ℂ) (q w : ℂ)
    (hV : ∀ t c c', crossReduction (V t) (V t) c c' = if c=c' then q else 0)
    (hX : ∀ t s, t ≠ s → g t = g s → ∀ c c', crossReduction (V t) (V s) c c' = 0)
    (hW : w * star w * Fintype.card T = 1) (a a' : A × C) :
    crossReduction
        (coupledVector (fun _ => w) (fun t => basisBranch (f t,g t)) V)
        (coupledVector (fun _ => w) (fun t => basisBranch (f t,g t)) V) a a' =
      if a = a' then (Fintype.card A : ℂ)⁻¹ * q else 0 := by
  rw [crossReduction_coupledVector]
  have hx (t s : T) (hne : s ≠ t) :
      w * star w * crossReduction (basisBranch (f t,g t)) (basisBranch (f s,g s)) a.1 a'.1 *
        crossReduction (V t) (V s) a.2 a'.2 = 0 := by
    by_cases h : g t = g s
    · rw [hX t s hne.symm h, mul_zero]
    · rw [basisBranch_cross]
      simp [h]
  have hdiag (t : T) :
      (∑ s : T, w * star w * crossReduction (basisBranch (f t,g t)) (basisBranch (f s,g s)) a.1 a'.1 *
        crossReduction (V t) (V s) a.2 a'.2) =
      w * star w * crossReduction (basisBranch (f t,g t)) (basisBranch (f t,g t)) a.1 a'.1 *
        crossReduction (V t) (V t) a.2 a'.2 := by
    rw [Finset.sum_eq_single t]
    · exact fun s _ hs => hx t s hs
    · simp
  simp_rw [hdiag, basisBranch_cross, hV]
  by_cases he : a = a'
  · subst a'
    simp only [and_self, and_true, ite_true]
    have hA : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hv := balanced_fibers f hs a.1
    have hz : (∑ i : T, if f i = a.1 then (1:ℂ) else 0) =
        (Fintype.card T : ℂ) * (Fintype.card A : ℂ)⁻¹ := by
      exact (eq_mul_inv_iff_mul_eq₀ hA).2 hv
    rw [hz, ← mul_assoc, hW, one_mul]
  · rw [ite_eq_right_iff.mpr (fun h => (he h).elim)]
    apply Finset.sum_eq_zero
    intro t _
    by_cases h : a.2 = a'.2
    · have hf : ¬ (f t = a.1 ∧ f t = a'.1) := by
        rintro ⟨h1,h2⟩
        exact he (Prod.ext (h1.symm.trans h2) h)
      simp [hf, h]
    · simp [h]

end
end Vienna35.Eleven
