module
public import Mathlib.Tactic

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical

abbrev StrictEdge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- Every cross-cut entry of a symmetric graph corresponds to a distinct
strict-upper-triangle coefficient. -/
def cutEdge {n : ℕ} (S : Finset (Fin n)) :
    (↥S × {i : Fin n // i ∉ S}) ↪ StrictEdge n where
  toFun x := if h : x.1.val < x.2.val then ⟨(x.1,x.2),h⟩ else
    ⟨(x.2,x.1), lt_of_le_of_ne (le_of_not_gt h)
      (fun he => x.2.2 (by rw [show x.2.val = x.1.val from he]; exact x.1.2))⟩
  inj' := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    by_cases h : a.val < b.val <;> by_cases h' : c.val < d.val
    · have he' := congrArg Subtype.val he
      simp only [dif_pos h,dif_pos h',Prod.mk.injEq] at he'
      exact Prod.ext (Subtype.ext he'.1) (Subtype.ext he'.2)
    · have he' := congrArg Subtype.val he
      simp only [dif_pos h,dif_neg h',Prod.mk.injEq] at he'
      exact False.elim (d.2 (he'.1 ▸ a.2))
    · have he' := congrArg Subtype.val he
      simp only [dif_neg h,dif_pos h',Prod.mk.injEq] at he'
      exact False.elim (b.2 (he'.1.symm ▸ c.2))
    · have he' := congrArg Subtype.val he
      simp only [dif_neg h,dif_neg h',Prod.mk.injEq] at he'
      exact Prod.ext (Subtype.ext he'.2) (Subtype.ext he'.1)

/-- Completing prescribed coefficients on distinct edges has a uniform
finite fiber, with all other upper-triangle entries free. -/
def graphRestrictionEquiv {X E F : Type*} (e : X ↪ E) :
    (E → F) ≃ (X → F) × ({a : E // a ∉ Set.range e} → F) :=
  (Equiv.piEquivPiSubtypeProd (· ∈ Set.range e) (fun _ => F)).trans
    ((Equiv.arrowCongr (Equiv.ofInjective e e.injective).symm (Equiv.refl F)).prodCongr (Equiv.refl _))

theorem graphRestriction_first {X E F : Type*} (e : X ↪ E) (g : E → F) :
    (graphRestrictionEquiv (F := F) e g).1 = g ∘ e := rfl

theorem sum_graphCutSamples {X E F R : Type*} [Fintype X] [Fintype E] [Fintype F]
    [AddCommMonoid R] (e : X ↪ E) (f : (X → F) → R) :
    (∑ g : E → F, f (g ∘ e)) =
      Fintype.card ({a : E // a ∉ Set.range e} → F) • ∑ m : X → F, f m := by
  have h := Equiv.sum_comp (graphRestrictionEquiv (F := F) e)
    (fun g : (X → F) × ({a : E // a ∉ Set.range e} → F) => f g.1)
  simp only [graphRestriction_first, Fintype.sum_prod_type, Finset.sum_const,
    Finset.card_univ, ← Finset.smul_sum] at h
  exact h

#print axioms Vienna35.cutEdge
#print axioms Vienna35.sum_graphCutSamples
end
end Vienna35
