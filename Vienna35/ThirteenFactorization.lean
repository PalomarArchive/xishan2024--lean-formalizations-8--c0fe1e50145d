module
public import Vienna35.GeneralOddRangeReduction
public import Vienna35.ThirteenRangeCoupling

@[expose] public section
namespace Vienna35.Thirteen
open scoped BigOperators Classical

def smallFactor (p e : ℕ) : Prop :=
  (p = 2 ∧ (e = 1 ∨ e = 2)) ∨ (p = 3 ∧ e = 1)

instance (p e : ℕ) : Decidable (smallFactor p e) := inferInstanceAs
  (Decidable ((p = 2 ∧ (e = 1 ∨ e = 2)) ∨ (p = 3 ∧ e = 1)))

def smallFactors (d : ℕ) : Finset ℕ :=
  d.primeFactors.filter (fun p => smallFactor p (d.factorization p))

def largeFactors (d : ℕ) : Finset ℕ :=
  d.primeFactors.filter (fun p => ¬ smallFactor p (d.factorization p))

def smallDimension (d : ℕ) : ℕ :=
  ∏ p ∈ smallFactors d, p ^ d.factorization p

def largeDimension (d : ℕ) : ℕ :=
  ∏ p ∈ largeFactors d, p ^ d.factorization p

theorem dimension_eq {d : ℕ} (hd : d ≠ 0) :
    smallDimension d * largeDimension d = d := by
  rw [smallDimension,largeDimension,smallFactors,largeFactors,
    Finset.prod_filter_mul_prod_filter_not]
  exact Nat.prod_factorization_pow_eq_self hd

theorem smallFactors_subset (d : ℕ) : smallFactors d ⊆ ({2,3} : Finset ℕ) := by
  intro p hp
  have hs := (Finset.mem_filter.mp hp).2
  rcases hs with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide

theorem smallDimension_rows (d : ℕ) : ∃ R, (smallDimension d,R) ∈ rankRows := by
  have hs := smallFactors_subset d
  have he : smallFactors d = ({2,3} : Finset ℕ).filter (fun p => p ∈ smallFactors d) := by
    ext p
    exact ⟨fun h => Finset.mem_filter.mpr ⟨hs h,h⟩, fun h => (Finset.mem_filter.mp h).2⟩
  have h2 (h : 2 ∈ smallFactors d) : d.factorization 2 = 1 ∨ d.factorization 2 = 2 := by
    simpa [smallFactor] using (Finset.mem_filter.mp h).2
  have h3 (h : 3 ∈ smallFactors d) : d.factorization 3 = 1 := by
    simpa [smallFactor] using (Finset.mem_filter.mp h).2
  unfold smallDimension
  rw [he]
  by_cases ht : 2 ∈ smallFactors d <;> by_cases hh : 3 ∈ smallFactors d <;>
    simp only [Finset.filter_insert,Finset.filter_singleton,ht,hh,if_true,if_false,
      Finset.prod_insert (by decide : 2 ∉ ({3} : Finset ℕ)),
      Finset.prod_insert (by decide : 2 ∉ (∅ : Finset ℕ)),
      Finset.prod_empty,Finset.prod_singleton]
  · rcases h2 ht with he' | he' <;> rw [he',h3 hh]
    · exact ⟨24, by decide⟩
    · exact ⟨12, by decide⟩
  · rcases h2 ht with he' | he' <;> rw [he']
    · exact ⟨16, by decide⟩
    · exact ⟨4, by decide⟩
  · rw [h3 hh]
    exact ⟨9,by decide⟩
  · exact ⟨1,by decide⟩

/-- Only shorter exceptional prime powers require a non-Reed–Solomon mother. -/
theorem largeMother_of_smallExceptions (d : ℕ)
    (hexc : ∀ p e : ℕ, p.Prime → 0 < e → ¬ smallFactor p e → p^e < 13 →
      ∃ v : Config 14 (p^e) → ℂ, AME v) :
    ∃ v : Config 14 (largeDimension d) → ℂ, AME v := by
  apply ame_finset_prod
  intro p hp
  have ⟨hmem,hlarge⟩ := Finset.mem_filter.mp hp
  have hprime := Nat.prime_of_mem_primeFactors hmem
  have he := hprime.factorization_pos_of_dvd
    (fun h => by subst d; simp at hmem) (Nat.dvd_of_mem_primeFactors hmem)
  refine ⟨pow_pos hprime.pos _,?_⟩
  by_cases hbig : 13 ≤ p ^ d.factorization p
  · let : Fact p.Prime := ⟨hprime⟩
    exact exists_primePower_mother (k := 7) he (by decide) (by omega)
  · exact hexc p _ hprime he hlarge (by omega)

theorem range13_of_mothers_and_rank_rows {d : ℕ} (hd : 139 ≤ d)
    (hm : ∃ v : Config 14 (largeDimension d) → ℂ, AME v)
    (hu : ∀ a R, (a,R) ∈ rankRows →
      ∃ (u : Fin R → Config 13 a → ℂ) (w : Fin R → ℂ), CouplingEnsemble u w) :
    ∃ v : Config 13 d → ℂ, AME v := by
  obtain ⟨R,hR⟩ := smallDimension_rows d
  obtain ⟨u,w,hw⟩ := hu (smallDimension d) R hR
  have h := dimension_eq (d := d) (by omega)
  have ht : 0 < smallDimension d * largeDimension d := by omega
  exact exists_at_thirteen_cutoff_from_data hR
    (Nat.pos_of_mul_pos_right ht) (Nat.pos_of_mul_pos_left ht) h.symm hd u w hw hm

#print axioms smallDimension_rows
#print axioms largeMother_of_smallExceptions
#print axioms range13_of_mothers_and_rank_rows
end Vienna35.Thirteen
