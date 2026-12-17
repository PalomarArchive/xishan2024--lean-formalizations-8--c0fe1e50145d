module
public import Vienna14.FiniteIntegerGrid
public section
namespace Vienna14
open Polynomial
open scoped Classical

theorem finite_real_set_uniform_separation (S : Set ℝ) (hS : S.Finite) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x-y| := by
  let D : Finset ℝ :=
    insert 1 (((hS.toFinset ×ˢ hS.toFinset).filter (fun z => z.1 ≠ z.2)).image
      fun z => |z.1-z.2|)
  have hD : D.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  refine ⟨D.min' hD, ?_, ?_⟩
  · have hmem := Finset.min'_mem D hD
    rcases Finset.mem_insert.mp hmem with h|h
    · rw [h]
      exact zero_lt_one
    · obtain ⟨⟨x,y⟩,hm,he⟩ := Finset.mem_image.mp h
      rw [← he]
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hm).2)
  · intro x hx y hy hxy
    apply Finset.min'_le
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr
    refine ⟨(x,y),Finset.mem_filter.mpr ⟨?_,hxy⟩,rfl⟩
    simp [hx,hy]

/-- Finite real roots admit pairwise disjoint rational isolating intervals
of arbitrary prescribed width. This statement is existential, not a verified
Sturm implementation. -/
theorem rational_isolating_intervals_for_real_roots (P : ℝ[X]) (hP : P ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    let S := {x : ℝ | P.eval x = 0}
    ∃ l r : S → ℚ, (∀ x : S, (l x : ℝ) < x.1 ∧ x.1 < (r x : ℝ) ∧ (r x : ℝ) - (l x : ℝ) < ε ∧
      ∀ y : ℝ, y ∈ Set.Icc (l x : ℝ) (r x : ℝ) → P.eval y = 0 → y = x.1) ∧
      Pairwise (fun x y : S => Disjoint (Set.Icc (l x : ℝ) (r x : ℝ)) (Set.Icc (l y : ℝ) (r y : ℝ))) := by
  intro S
  have hS : S.Finite := by
    apply (Finset.finite_toSet P.roots.toFinset).subset
    intro x hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hx)
  obtain ⟨δ,hδ,hs⟩ := finite_real_set_uniform_separation S hS
  let d := min δ ε / 4
  have hd : 0 < d := div_pos (lt_min hδ hε) (by norm_num)
  have hdδ : 2*d < δ := by
    have hh := min_le_left δ ε
    dsimp [d]
    linarith
  have hdε : 2*d < ε := by
    have hh := min_le_right δ ε
    dsimp [d]
    linarith
  have hlo (x : S) : x.1-d < x.1 := by linarith
  have hhi (x : S) : x.1 < x.1+d := by linarith
  choose l hl₁ hl₂ using fun x : S => exists_rat_btwn (hlo x)
  choose r hr₁ hr₂ using fun x : S => exists_rat_btwn (hhi x)
  have hclose (x : S) (t : ℝ) (ht : t ∈ Set.Icc (l x : ℝ) (r x : ℝ)) :
      |t-x.1| < d := by
    have h₁ := hl₁ x
    have h₂ := hr₂ x
    have hl := ht.1
    have hr := ht.2
    rw [abs_lt]
    constructor <;> linarith
  refine ⟨l,r,?_,?_⟩
  · intro x
    refine ⟨hl₂ x,hr₁ x,?_ ,fun y hy hy' => ?_⟩
    · have hl := hl₁ x
      have hr := hr₂ x
      linarith
    · by_contra hneq
      have hs' := hs y hy' x.1 x.2 hneq
      have ht := hclose x y hy
      linarith
  · intro x y hxy
    rw [Set.disjoint_left]
    intro t htx hty
    have hx' := hclose x t htx
    have hy' := hclose y t hty
    have hdist : |x.1-y.1| ≤ |t-x.1| + |t-y.1| := by
      simpa [abs_sub_comm] using abs_sub_le x.1 t y.1
    have hxy' : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    have hbound := hs x.1 x.2 y.1 y.2 hxy'
    linarith

#print axioms rational_isolating_intervals_for_real_roots
end Vienna14
