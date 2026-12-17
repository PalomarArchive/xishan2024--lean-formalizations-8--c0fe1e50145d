module
public import Mathlib.Tactic

@[expose] public section
namespace Vienna35.Fifteen

def rankRows : List (ℕ × ℕ) :=
  [(1,1),(2,8),(3,27),(4,16),(5,5),(6,112),(10,24),(12,42),
   (15,31),(20,20),(30,128),(60,46)]

def pureCap (a : ℕ) : ℕ := if a % 2 = 0 then 7 else 56

theorem rankRows_cutoff (a r : ℕ) (h : (a,r) ∈ rankRows) :
    pureCap a * a * (r-1) ≤ 26670 := by
  simp only [rankRows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> decide

theorem enough_mother_dimension {a b q r d : ℕ} (h : (a,r) ∈ rankRows)
    (hb : b ≤ pureCap a) (hd : d = b*a*q) (hlarge : 26671 ≤ d) : r ≤ q := by
  by_contra! hsmall
  have hq : q ≤ r-1 := by omega
  exact (Nat.lt_irrefl d) (lt_of_le_of_lt (calc
    d = b*a*q := hd
    _ ≤ pureCap a * a * (r-1) := Nat.mul_le_mul (Nat.mul_le_mul_right a hb) hq
    _ ≤ 26670 := rankRows_cutoff a r h
    ) (by omega))

#print axioms Vienna35.Fifteen.rankRows_cutoff
#print axioms Vienna35.Fifteen.enough_mother_dimension
end Vienna35.Fifteen
