module
public import Vienna35.OddCouplingCore

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical

/-- Unit-valued additive characters; nontriviality makes each nonzero
linear coefficient cancel over the field. -/
structure FieldPhase (F : Type*) [Field F] [Fintype F] where
  χ : F → ℂ
  zero : χ 0 = 1
  add : ∀ a b, χ (a+b) = χ a * χ b
  star_neg : ∀ a, star (χ a) = χ (-a)
  sum_zero : ∑ a, χ a = 0

variable {F A B : Type*} [Field F] [Fintype F] [Fintype B]

theorem phase_linear_sum (P : FieldPhase F) (coeff : B → F) :
    (∑ b : B → F, P.χ (∑ i, coeff i * b i)) =
      if coeff = 0 then (Fintype.card (B → F) : ℂ) else 0 := by
  have hm (x : B → F) : P.χ (∑ i, x i) = ∏ i, P.χ (x i) := by
    classical
    induction (Finset.univ : Finset B) using Finset.induction_on with
    | empty => simp [P.zero]
    | insert i s hi ih => simp [Finset.sum_insert hi, Finset.prod_insert hi, P.add, ih]
  simp_rw [hm]
  rw [← Fintype.prod_sum (fun i j => P.χ (coeff i * j))]
  by_cases h : coeff = 0
  · simp [h,P.zero,Fintype.card_fun]
  · rw [if_neg h]
    obtain ⟨i,hi⟩ : ∃ i, coeff i ≠ 0 := by
      by_contra! he
      exact h (funext he)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simpa using (Equiv.sum_comp (Equiv.mulLeft₀ (coeff i) hi) P.χ).trans P.sum_zero

/-- A graph phase split into retained, traced, and cross-linear terms.
The last parameter is the traced portion of its branch label. -/
def splitGraphVector (P : FieldPhase F) (c : ℂ) (pa : A → F) (pb : (B → F) → F)
    (G : A → B → F) (z : B → F) : A × (B → F) → ℂ :=
  fun x => c * P.χ (pa x.1 + pb x.2 + ∑ i, (G x.1 i + z i) * x.2 i)

theorem splitGraph_crossReduction (P : FieldPhase F) (c : ℂ) (pa pa' : A → F)
    (pb : (B → F) → F) (G : A → B → F) (z z' : B → F) (a a' : A) :
    crossReduction (splitGraphVector P c pa pb G z) (splitGraphVector P c pa' pb G z') a a' =
      c * star c * P.χ (pa a - pa' a') *
        (if (fun i => G a i - G a' i + (z i - z' i)) = 0 then (Fintype.card (B → F) : ℂ) else 0) := by
  let l := fun i => G a i - G a' i + (z i - z' i)
  rw [← phase_linear_sum P l, Finset.mul_sum, crossReduction]
  apply Finset.sum_congr rfl
  intro b _
  simp only [splitGraphVector, star_mul, P.star_neg]
  have he : pa a + pb b + (∑ i, (G a i + z i) * b i) +
      -(pa' a' + pb b + ∑ i, (G a' i + z' i) * b i) =
      (pa a - pa' a') + ∑ i, l i * b i := by
    simp [l, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  calc
    _ = c * star c *
      (P.χ (pa a + pb b + ∑ i, (G a i + z i) * b i) *
        P.χ (-(pa' a' + pb b + ∑ i, (G a' i + z' i) * b i))) := by ring
    _ = _ := by rw [← P.add, he, P.add]; ring

#print axioms Vienna35.splitGraph_crossReduction
end
end Vienna35
