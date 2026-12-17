module
public import Vienna35.OddCouplingTheorem
public import Mathlib.Tactic

@[expose] public section
namespace Vienna35.Thirteen
open scoped BigOperators

/-- The dimension and exact upper rank rows of the thirteen-party construction. -/
def rankRows : List (ℕ × ℕ) :=
  [(1,1),(2,16),(3,9),(4,4),(6,24),(12,12)]

theorem rankRows_cutoff (a r : ℕ) (h : (a,r) ∈ rankRows) :
    a * (r-1) ≤ 138 := by
  simp only [rankRows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> decide

theorem enough_mother_dimension {a q r d : ℕ} (h : (a,r) ∈ rankRows)
    (hd : d = a*q) (hlarge : 139 ≤ d) : r ≤ q := by
  by_contra! hb
  have hq : q ≤ r-1 := by omega
  have hh := (Nat.mul_le_mul_left a hq).trans (rankRows_cutoff a r h)
  omega

theorem unitDimensionEnsemble (n : ℕ) :
    CouplingEnsemble (fun (_ : Fin 1) (_ : Config n 1) => (1:ℂ)) (fun _ => 1) := by
  intro S hS x y
  have h : x = y := Subsingleton.elim _ _
  subst y
  simp [cutCross, crossReduction]

/-- Apply the original coupling at the exact cutoff, including the
dimension-one projection as a one-branch special case. -/
theorem exists_at_thirteen_cutoff_from_data {a q r d : ℕ}
    (h : (a,r) ∈ rankRows)
    (ha : 0 < a) (hq : 0 < q)
    (hd : d = a*q) (hlarge : 139 ≤ d)
    (u : Fin r → Config 13 a → ℂ) (w : Fin r → ℂ) (hu : CouplingEnsemble u w)
    (hmother : ∃ v : Config 14 q → ℂ, AME v) :
    ∃ v : Config 13 d → ℂ, AME v := by
  have hqr := enough_mother_dimension h hd hlarge
  rw [hd]
  exact exists_ame_of_uniform_ensemble (n := 13) (by decide) ha hq hqr u w hu hmother

#print axioms Vienna35.Thirteen.rankRows_cutoff
#print axioms Vienna35.Thirteen.unitDimensionEnsemble
#print axioms Vienna35.Thirteen.exists_at_thirteen_cutoff_from_data
end Vienna35.Thirteen
