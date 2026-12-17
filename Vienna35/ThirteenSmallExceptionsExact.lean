module
public import Vienna35.ThirteenRangeAssembly

@[expose] public section
namespace Vienna35.Thirteen

theorem small_mother_exception_cases {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hsmall : ¬ smallFactor p e) (hb : p^e < 13) :
    p^e = 5 ∨ p^e = 7 ∨ p^e = 8 ∨ p^e = 9 ∨ p^e = 11 := by
  have htwo := hp.two_le
  have hpp : p ≤ p^e := by
    simpa only [pow_one] using (Nat.pow_le_pow_right hp.pos (Nat.succ_le_of_lt he))
  have hp13 : p < 13 := hpp.trans_lt hb
  have he4 : e < 4 := by
    by_contra! h
    have h16 : 16 ≤ p^e := by
      calc
        16 = 2^4 := by decide
        _ ≤ 2^e := Nat.pow_le_pow_right (by decide) h
        _ ≤ p^e := Nat.pow_le_pow_left htwo _
    omega
  interval_cases p <;> interval_cases e <;> norm_num [smallFactor, Nat.prime_def_lt] at *

theorem ame13_range_of_five_mother_exceptions (hc : AllCutCertificates)
    (m5 : ∃ v : Config 14 5 → ℂ, AME v) (m7 : ∃ v : Config 14 7 → ℂ, AME v)
    (m8 : ∃ v : Config 14 8 → ℂ, AME v) (m9 : ∃ v : Config 14 9 → ℂ, AME v)
    (m11 : ∃ v : Config 14 11 → ℂ, AME v) {d : ℕ} (hd : 139 ≤ d) :
    ∃ v : Config 13 d → ℂ, AME v := by
  apply ame13_range_of_actual_cuts_and_small_mothers hc _ hd
  intro p e pp he hsmall hb
  rcases small_mother_exception_cases pp he hsmall hb with h|h|h|h|h
  · rw [h]; exact m5
  · rw [h]; exact m7
  · rw [h]; exact m8
  · rw [h]; exact m9
  · rw [h]; exact m11

#print axioms ame13_range_of_five_mother_exceptions
end Vienna35.Thirteen
