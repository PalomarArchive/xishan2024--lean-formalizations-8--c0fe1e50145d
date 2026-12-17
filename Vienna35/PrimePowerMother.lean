module
public import Vienna35.ExtendedMother
public import Vienna35.OddCouplingTheorem
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section
namespace Vienna35

/-- The explicit extended-polynomial mother state at a prime-power dimension. -/
theorem exists_primePower_mother {p m k : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hk : 0 < k) (hsize : 2*k ≤ p^m+1) :
    ∃ v : Config (2*k) (p^m) → ℂ, AME v := by
  classical
  letI : Fintype (GaloisField p m) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p m) = p^m := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p m hm.ne']
  rw [← hcard]
  exact
    (exists_even_extended_mother (GaloisField p m) hk (by simpa only [hcard] using hsize))

/-- Apply the proved odd coupling to an explicit prime-power mother code,
rather than assuming existence in that size range. -/
theorem exists_ame_with_primePower_mother {n a p m R : ℕ} [Fact p.Prime]
    (hn : Odd n) (hm : 0 < m) (ha : 0 < a) (hR : R ≤ p^m) (hsize : n+1 ≤ p^m+1)
    (u : Fin R → Config n a → ℂ) (w : Fin R → ℂ) (hu : CouplingEnsemble u w) :
    ∃ v : Config n (a*p^m) → ℂ, AME v := by
  have hN : 2*(n/2+1) = n+1 := by obtain ⟨j,hj⟩ := hn; omega
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine exists_ame_of_uniform_ensemble hn ha (pow_pos hp _) hR u w hu ?_
  rw [← hN]
  exact exists_primePower_mother (k := n/2+1) hm (Nat.succ_pos (n/2)) (by simpa [hN] using hsize)

#print axioms Vienna35.exists_primePower_mother
#print axioms Vienna35.exists_ame_with_primePower_mother
end Vienna35
