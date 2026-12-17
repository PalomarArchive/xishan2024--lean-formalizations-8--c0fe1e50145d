module
public import Mathlib.Tactic

@[expose] public section
namespace Vienna35

/-- The manuscript's uniform cutoff gives enough mother labels for the actual
support bound J+1, uniformly over the bounded small factor a. -/
theorem mother_dimension_ge_support {a q M J Jstar : ℕ}
    (ha : a ≤ M) (hJ : J ≤ Jstar) (hd : 1 + M*Jstar ≤ a*q) : J+1 ≤ q := by
  by_contra! h
  have hq : q ≤ Jstar := (Nat.le_of_lt_succ h).trans hJ
  have hh := Nat.mul_le_mul ha hq
  omega

#print axioms Vienna35.mother_dimension_ge_support
end Vienna35
