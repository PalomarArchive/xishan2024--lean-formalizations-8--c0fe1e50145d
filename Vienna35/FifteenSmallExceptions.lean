module
public import Vienna35.FifteenFactorization

@[expose] public section
namespace Vienna35.Fifteen

theorem small_mother_exception_cases {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hsmall : ¬(isPure p e ∨ isSmall p e)) (hb : p^e < 15) :
    p^e = 9 ∨ p^e = 11 ∨ p^e = 13 := by
  have htwo := hp.two_le
  have hpp : p ≤ p^e := by
    simpa only [pow_one] using (Nat.pow_le_pow_right hp.pos (Nat.succ_le_of_lt he))
  have hp15 : p < 15 := hpp.trans_lt hb
  have he4 : e < 4 := by
    by_contra! h
    have h16 : 16 ≤ p^e := by
      calc
        16 = 2^4 := by decide
        _ ≤ 2^e := Nat.pow_le_pow_right (by decide) h
        _ ≤ p^e := Nat.pow_le_pow_left htwo _
    omega
  interval_cases p <;> interval_cases e <;> norm_num [isPure,isSmall,Nat.prime_def_lt] at *

theorem range15_of_three_mother_exceptions {d : Nat} (hd : 26671 ≤ d)
    (h7 : ∃ v : Config 15 7 → ℂ, AME v) (h8 : ∃ v : Config 15 8 → ℂ, AME v)
    (m9 : ∃ v : Config 16 9 → ℂ, AME v)
    (m11 : ∃ v : Config 16 11 → ℂ, AME v)
    (m13 : ∃ v : Config 16 13 → ℂ, AME v)
    (hu : ∀ a R, (a,R) ∈ rankRows →
      ∃ (u : Fin R → Config 15 a → ℂ) (w : Fin R → ℂ), CouplingEnsemble u w) :
    ∃ v : Config 15 d → ℂ, AME v := by
  apply range15_of_actual_ensembles hd h7 h8 _ hu
  intro p e pp he hf hb
  rcases small_mother_exception_cases pp he hf hb with h|h|h
  · rw [h]; exact m9
  · rw [h]; exact m11
  · rw [h]; exact m13

#print axioms Vienna35.Fifteen.range15_of_three_mother_exceptions
end Vienna35.Fifteen
