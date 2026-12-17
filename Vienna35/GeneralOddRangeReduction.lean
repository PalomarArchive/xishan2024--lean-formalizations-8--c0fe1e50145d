module
public import Vienna35.PrimePowerMother
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Log
public import Vienna35.AMESiteProduct

@[expose] public section
namespace Vienna35
open scoped BigOperators Classical
def oddPrimeBound (k p : ℕ) : ℕ := if p = 2 then 2*k else k

def oddPrimes (k : ℕ) : Finset ℕ :=
  (Finset.range (2*k+1)).filter (fun p => p.Prime ∧ p ≤ oddPrimeBound k p)

def oddManuscriptM (k : ℕ) : ℕ :=
  ∏ p ∈ oddPrimes k, p ^ Nat.log p (oddPrimeBound k p)

def oddSmallFactors (k d : ℕ) : Finset ℕ :=
  d.primeFactors.filter (fun p => p ^ d.factorization p ≤ oddPrimeBound k p)

def oddLargeFactors (k d : ℕ) : Finset ℕ :=
  d.primeFactors.filter (fun p => ¬ p ^ d.factorization p ≤ oddPrimeBound k p)

theorem oddFactorization (k : ℕ) {d : ℕ} (hd : d ≠ 0) :
    (∏ p ∈ oddSmallFactors k d, p ^ d.factorization p) *
    (∏ p ∈ oddLargeFactors k d, p ^ d.factorization p) = d := by
  rw [oddSmallFactors, oddLargeFactors, Finset.prod_filter_mul_prod_filter_not]
  exact Nat.prod_factorization_pow_eq_self hd

theorem oddSmallFactors_subset (k d : ℕ) : oddSmallFactors k d ⊆ oddPrimes k := by
  intro p hp
  have h := Finset.mem_filter.mp hp
  have hprime := Nat.prime_of_mem_primeFactors h.1
  have hpE : 0 < d.factorization p := hprime.factorization_pos_of_dvd
    (fun hd => by subst d; simpa using h.1) (Nat.dvd_of_mem_primeFactors h.1)
  have hpV : p ≤ p ^ d.factorization p := by
    simpa using Nat.pow_le_pow_right hprime.pos (show 1 ≤ d.factorization p by omega)
  have hk : oddPrimeBound k p ≤ 2*k := by
    unfold oddPrimeBound
    split <;> omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime,hpV.trans h.2⟩

theorem oddSmallProduct_le (k d : ℕ) :
    (∏ p ∈ oddSmallFactors k d, p ^ d.factorization p) ≤ oddManuscriptM k := by
  trans ∏ p ∈ oddSmallFactors k d, p ^ Nat.log p (oddPrimeBound k p)
  · apply Finset.prod_le_prod
    intro p hp
    obtain ⟨hp,hb⟩ := Finset.mem_filter.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    exact Nat.pow_le_pow_right hprime.pos (Nat.le_log_of_pow_le hprime.one_lt hb)
  · unfold oddManuscriptM
    apply Finset.prod_le_prod_of_subset_of_one_le (oddSmallFactors_subset k d)
    intro p hp _
    exact Nat.one_le_pow _ _ (Finset.mem_filter.mp hp).2.1.pos

end Vienna35
namespace Vienna35
open scoped BigOperators Classical Matrix
noncomputable section
def OddMotherDeep : Prop :=
  ∀ (p e k : ℕ), p.Prime → p ≠ 2 → 0 < e → 0 < k →
    p^e + 1 < 2*k → k ≤ p^e → ∃ v : Config (2*k) (p^e) → ℂ, AME v

theorem ame_at_dimension_one (n : ℕ) : ∃ v : Config n 1 → ℂ, AME v := by
  refine ⟨fun _ => 1, ?_, ?_⟩
  · simp [IsUnitState]
  · intro S _
    ext x y
    have hxy : x = y := Subsingleton.elim _ _
    simp [cutDensity, reduction, hxy]

theorem ame_finset_prod {n : ℕ} (S : Finset ℕ) (v : ℕ → ℕ)
    (h : ∀ p ∈ S, 0 < v p ∧ ∃ f : Config n (v p) → ℂ, AME f) :
    ∃ f : Config n (∏ p ∈ S, v p) → ℂ, AME f := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using ame_at_dimension_one n
  | @insert p S hp ih =>
    obtain ⟨hv, f, hf⟩ := h p (Finset.mem_insert_self _ _)
    have hh (i : ℕ) (hi : i ∈ S) := h i (Finset.mem_insert_of_mem hi)
    obtain ⟨g,hg⟩ := ih hh
    rw [Finset.prod_insert hp]
    exact ⟨_,siteProduct_ame hv (Finset.prod_pos fun i hi => (hh i hi).1) hf hg⟩

theorem odd_large_mothers (hdeep : OddMotherDeep) (k d : ℕ) (hk : 0 < k) :
    ∃ v : Config (2*(k+1)) (∏ p ∈ oddLargeFactors k d, p ^ d.factorization p) → ℂ, AME v := by
  apply ame_finset_prod
  intro p hp
  obtain ⟨hp, hbound⟩ := Finset.mem_filter.mp hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have he := hprime.factorization_pos_of_dvd
    (fun hd => by subst d; simp at hp) (Nat.dvd_of_mem_primeFactors hp)
  let : Fact p.Prime := ⟨hprime⟩
  refine ⟨pow_pos hprime.pos _, ?_⟩
  by_cases hshort : 2*(k+1) ≤ p^d.factorization p+1
  · exact exists_primePower_mother he (by omega) hshort
  · have hodd : p ≠ 2 := by
      intro h
      have hb : oddPrimeBound k p = 2*k := by simp [oddPrimeBound,h]
      rw [hb] at hbound
      omega
    have hb : oddPrimeBound k p = k := by simp [oddPrimeBound,hodd]
    rw [hb] at hbound
    exact hdeep p (d.factorization p) (k+1) hprime hodd he (by omega) (by omega) (by omega)

#print axioms odd_large_mothers
end
end Vienna35
namespace Vienna35
open scoped BigOperators Classical
noncomputable section
def oddLocalRemainder (k d : ℕ) : ℕ :=
  ∏ p ∈ oddSmallFactors k d, p ^ d.factorization p

def oddManuscriptJstar (k : ℕ) : ℕ :=
  ⌊((Nat.choose (2*k+1) k : ℚ) *
      ((∏ p ∈ oddPrimes k, (1 + (p : ℚ)⁻¹)) - 1))⌋₊

theorem odd_manuscript_cutoff_of_mother_and_ensemble
    (hdeep : OddMotherDeep) {k d : ℕ} (hk : 0 < k)
    (hd : 1 + oddManuscriptM k * oddManuscriptJstar k ≤ d)
    (hensemble : ∃ R ≤ oddManuscriptJstar k + 1,
      ∃ (u : Fin R → Config (2*k+1) (oddLocalRemainder k d) → ℂ) (w : Fin R → ℂ),
        CouplingEnsemble u w) :
    ∃ v : Config (2*k+1) d → ℂ, AME v := by
  have hd0 : d ≠ 0 := by omega
  let a := oddLocalRemainder k d
  let q := ∏ p ∈ oddLargeFactors k d, p ^ d.factorization p
  have hf : a*q = d := oddFactorization k hd0
  have haq : 0 < a*q := by rw [hf]; omega
  have ha : 0 < a := Nat.pos_of_mul_pos_right haq
  have hq : 0 < q := Nat.pos_of_mul_pos_left haq
  have haM : a ≤ oddManuscriptM k := oddSmallProduct_le k d
  obtain ⟨R,hR,u,w,hu⟩ := hensemble
  have hm : ∃ v : Config ((2*k+1)+1) q → ℂ, AME v := by
    rw [show (2*k+1)+1 = 2*(k+1) by omega]
    exact odd_large_mothers hdeep k d hk
  have hn : Odd (2*k+1) := ⟨k, rfl⟩
  rw [← hf]
  exact exists_ame_at_odd_cutoff_from_data hn ha hq haM
    (J := oddManuscriptJstar k) le_rfl hR (by rwa [hf]) u w hu hm

#print axioms odd_manuscript_cutoff_of_mother_and_ensemble
end
end Vienna35
