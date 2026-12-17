module
public import Vienna35.GeneralOddRangeReduction
public import Vienna35.FiniteFieldPhase

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical

abbrev OddFactorIndex (k d : ℕ) := ↥(oddSmallFactors k d)

theorem oddFactorIndex_prime {k d : ℕ} (p : OddFactorIndex k d) : p.val.Prime :=
  Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp p.property).1

theorem oddFactorIndex_exponent_pos {k d : ℕ} (p : OddFactorIndex k d) :
    0 < d.factorization p.val :=
  (oddFactorIndex_prime p).factorization_pos_of_dvd
    (fun hd => by
      have hp := (Finset.mem_filter.mp p.property).1
      simp [hd] at hp)
    (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp p.property).1)

/-- One actual finite field for each complete small prime power, even for
non-prime fields and an empty small-factor family. -/
def OddFactorField {k d : ℕ} (p : OddFactorIndex k d) : Type :=
  letI : Fact p.val.Prime := ⟨oddFactorIndex_prime p⟩
  GaloisField p.val (d.factorization p.val)

instance oddFactorField_field {k d : ℕ} (p : OddFactorIndex k d) : Field (OddFactorField p) := by
  letI : Fact p.val.Prime := ⟨oddFactorIndex_prime p⟩
  unfold OddFactorField
  infer_instance

instance oddFactorField_finite {k d : ℕ} (p : OddFactorIndex k d) : Finite (OddFactorField p) := by
  letI : Fact p.val.Prime := ⟨oddFactorIndex_prime p⟩
  unfold OddFactorField
  infer_instance

instance oddFactorField_fintype {k d : ℕ} (p : OddFactorIndex k d) : Fintype (OddFactorField p) :=
  Fintype.ofFinite _

instance oddFactorField_charP {k d : ℕ} (p : OddFactorIndex k d) : CharP (OddFactorField p) p.val := by
  letI : Fact p.val.Prime := ⟨oddFactorIndex_prime p⟩
  unfold OddFactorField
  infer_instance

instance oddFactorField_algebra {k d : ℕ} (p : OddFactorIndex k d) :
    Algebra (ZMod (ringChar (OddFactorField p))) (OddFactorField p) := by
  letI : Fact p.val.Prime := ⟨oddFactorIndex_prime p⟩
  rw [ringChar.eq (OddFactorField p) p.val]
  unfold OddFactorField
  infer_instance

theorem oddFactorField_card {k d : ℕ} (p : OddFactorIndex k d) :
    Fintype.card (OddFactorField p) = p.val ^ d.factorization p.val := by
  letI : Fact p.val.Prime := ⟨oddFactorIndex_prime p⟩
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card p.val (d.factorization p.val) (oddFactorIndex_exponent_pos p).ne'

def oddFactorPhase {k d : ℕ} (p : OddFactorIndex k d) : FieldPhase (OddFactorField p) :=
  finiteFieldPhase (OddFactorField p)

theorem oddFactorAlphabet_card (k d : ℕ) :
    Fintype.card (∀ p : OddFactorIndex k d, OddFactorField p) = oddLocalRemainder k d := by
  simp only [Fintype.card_pi,oddFactorField_card,OddFactorIndex,oddLocalRemainder]
  exact Finset.prod_coe_sort (oddSmallFactors k d) (fun p : ℕ => p ^ d.factorization p)

def oddFactorAlphabet (k d : ℕ) : Fin (oddLocalRemainder k d) ≃
    (∀ p : OddFactorIndex k d, OddFactorField p) :=
  (Fintype.equivFinOfCardEq (oddFactorAlphabet_card k d)).symm

theorem oddLocalRemainder_pos (k d : ℕ) : 0 < oddLocalRemainder k d := by
  unfold oddLocalRemainder
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

#print axioms oddFactorField_card
#print axioms oddFactorPhase
#print axioms oddFactorAlphabet
#print axioms oddLocalRemainder_pos
end
end Vienna35
