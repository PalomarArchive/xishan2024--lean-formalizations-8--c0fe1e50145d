module
public import Mathlib.Tactic
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical

variable {C I : Type*} [Fintype C] [Fintype I] {G : I → Type*} [∀ i, Fintype (G i)]

def defectBudget (K : C → ∀ i, G i → ℕ) (g : ∀ i, G i) : ℕ :=
  ∑ c, ((∏ i, K c i (g i))-1)

theorem product_kernel_average (K : C → ∀ i, G i → ℕ) (c : C) :
    (∑ g : ∀ i, G i, ∏ i, (K c i (g i) : ℝ)) /
      Fintype.card (∀ i, G i) =
      ∏ i, ((∑ g : G i, (K c i g : ℝ)) / Fintype.card (G i)) := by
  rw [← Fintype.prod_sum (fun i (g : G i) => (K c i g : ℝ)),
    Fintype.card_pi, Nat.cast_prod, Finset.prod_div_distrib]

/-- Select the actual tuple of independent graph samples that attains the
manuscript's kernel-defect budget. The individual cut averages are explicit
premises, proved separately for the matrix fibers. -/
theorem exists_kernel_defect_budget [∀ i, Nonempty (G i)]
    (K : C → ∀ i, G i → ℕ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
    (hK : ∀ c i g, 1 ≤ K c i g)
    (hav : ∀ c i, (∑ g : G i, (K c i g : ℝ)) / Fintype.card (G i) ≤ L i) :
    ∃ g : ∀ i, G i, (defectBudget K g : ℝ) ≤
      (Fintype.card C : ℝ) * ((∏ i, L i) - 1) := by
  let N := Fintype.card (∀ i, G i)
  have hN : 0 < (N : ℝ) := by exact_mod_cast Fintype.card_pos
  have hprod (c : C) (g : ∀ i, G i) : 1 ≤ ∏ i, K c i (g i) := Finset.one_le_prod' (fun i _ => hK c i _)
  have hbar : (∑ g : ∀ i, G i, (defectBudget K g : ℝ)) / N ≤
      (Fintype.card C : ℝ) * ((∏ i, L i)-1) := by
    simp only [defectBudget, Nat.cast_sum, Nat.cast_sub (hprod _ _), Nat.cast_one, Nat.cast_prod]
    rw [Finset.sum_comm, Finset.sum_div]
    calc
      _ ≤ ∑ _ : C, ((∏ i, L i)-1) := by
        apply Finset.sum_le_sum
        intro c _
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          sub_div, div_self hN.ne']
        apply sub_le_sub_right
        rw [product_kernel_average K c]
        exact Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => hav c i)
      _ = _ := by simp; ring
  by_contra! h
  have hh := Finset.sum_lt_sum_of_nonempty
    (s := Finset.univ) Finset.univ_nonempty (fun g _ => h g)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
  exact (not_lt.mpr hbar) ((lt_div_iff₀ hN).mpr (by simpa [N, mul_comm] using hh))

#print axioms Vienna35.exists_kernel_defect_budget
end
end Vienna35
