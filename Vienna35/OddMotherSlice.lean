module
public import Vienna35.OddCouplingCore

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical

def motherSlice {C D L : Type*} (q : ℝ) (φ : (C × L) × D → ℂ)
    (j : L) (x : C × D) : ℂ := (Real.sqrt q : ℂ) * φ ((x.1,j),x.2)

theorem motherSlice_crossReduction {C D L : Type*} [Fintype D]
    (q : ℝ) (hq : 0 < q) (p : ℝ) (φ : (C × L) × D → ℂ)
    (hφ : ∀ a a', crossReduction φ φ a a' =
      if a = a' then ((p * q : ℝ) : ℂ)⁻¹ else 0)
    (j k : L) (c c' : C) :
    crossReduction (motherSlice q φ j) (motherSlice q φ k) c c' =
      if j = k then (if c = c' then (p : ℂ)⁻¹ else 0) else 0 := by
  have hs : ((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) = (q : ℂ) := by
    exact_mod_cast (Real.mul_self_sqrt hq.le)
  have he : crossReduction (motherSlice q φ j) (motherSlice q φ k) c c' =
      (q : ℂ) * crossReduction φ φ (c,j) (c',k) := by
    unfold crossReduction motherSlice
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    simp only [star_mul, RCLike.star_def, Complex.conj_ofReal]
    rw [← hs]
    ring
  rw [he, hφ]
  by_cases hj : j = k <;> by_cases hc : c = c' <;> simp [hj, hc]
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  by_cases hp : p = 0
  · simp [hp]
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  field_simp

#print axioms Vienna35.motherSlice_crossReduction
end
end Vienna35
