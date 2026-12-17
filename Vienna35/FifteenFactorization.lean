module
public import Vienna35.GeneralOddRangeReduction
public import Vienna35.FifteenRangeCoupling

@[expose] public section
namespace Vienna35.Fifteen
open scoped BigOperators Classical

def isSmall (p e : Nat) : Prop :=
  (p=2 ∧ (e=1 ∨ e=2)) ∨ ((p=3 ∨ p=5) ∧ e=1)

def isPure (p e : Nat) : Prop := (p=2 ∧ e=3) ∨ (p=7 ∧ e=1)

instance (p e : Nat) : Decidable (isSmall p e) := inferInstanceAs
  (Decidable ((p=2 ∧ (e=1 ∨ e=2)) ∨ ((p=3 ∨ p=5) ∧ e=1)))

instance (p e : Nat) : Decidable (isPure p e) := inferInstanceAs
  (Decidable ((p=2 ∧ e=3) ∨ (p=7 ∧ e=1)))

def smallFactors (d : Nat) := d.primeFactors.filter (fun p => isSmall p (d.factorization p))
def pureFactors (d : Nat) := d.primeFactors.filter (fun p => isPure p (d.factorization p))
def motherFactors (d : Nat) := d.primeFactors.filter
  (fun p => ¬(isPure p (d.factorization p) ∨ isSmall p (d.factorization p)))

def dimA (d : Nat) := ∏ p ∈ smallFactors d, p^d.factorization p
def dimB (d : Nat) := ∏ p ∈ pureFactors d, p^d.factorization p
def dimQ (d : Nat) := ∏ p ∈ motherFactors d, p^d.factorization p

theorem isSmall_not_isPure {p e : Nat} (h : isSmall p e) : ¬ isPure p e := by
  intro he
  rcases h with ⟨rfl,h⟩|⟨h,rfl⟩
  · rcases he with ⟨_,he⟩|⟨he,_⟩ <;> omega
  · rcases h with h|h <;> rcases he with ⟨he,_⟩|⟨he,_⟩ <;> omega

theorem factorization_exact {d : Nat} (hd : d ≠ 0) :
    dimB d * dimA d * dimQ d = d := by
  have hsep : Disjoint (pureFactors d) (smallFactors d) := by
    refine Finset.disjoint_left.mpr (fun p hp hq => ?_)
    exact isSmall_not_isPure (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hp).2
  rw [dimB,dimA,dimQ,← Finset.prod_union hsep]
  have h : pureFactors d ∪ smallFactors d =
      d.primeFactors.filter (fun p => isPure p (d.factorization p) ∨ isSmall p (d.factorization p)) := by
    ext p
    simp [pureFactors,smallFactors,and_or_left]
  rw [h,motherFactors,Finset.prod_filter_mul_prod_filter_not]
  exact Nat.prod_factorization_pow_eq_self hd

def selectedPower (s : Finset Nat) (d p : Nat) : Nat :=
  if p ∈ s then p^d.factorization p else 1

theorem dimA_factor (d : Nat) :
    dimA d = selectedPower (smallFactors d) d 2 *
      selectedPower (smallFactors d) d 3 * selectedPower (smallFactors d) d 5 := by
  have h : smallFactors d = ({2,3,5} : Finset Nat).filter (fun p => p ∈ smallFactors d) := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    refine ⟨fun hp => ⟨?_,hp⟩,And.right⟩
    rcases (Finset.mem_filter.mp hp).2 with ⟨rfl,_⟩|⟨h,_⟩
    · exact Or.inl rfl
    · exact Or.inr h
  unfold dimA
  nth_rw 1 [h]
  rw [Finset.prod_filter]
  change (∏ p ∈ ({2,3,5} : Finset Nat), selectedPower (smallFactors d) d p) = _
  rw [Finset.prod_insert (by decide : 2 ∉ ({3,5} : Finset Nat)),
    Finset.prod_insert (by decide : 3 ∉ ({5} : Finset Nat)),Finset.prod_singleton,mul_assoc]

theorem dimB_factor (d : Nat) :
    dimB d = selectedPower (pureFactors d) d 2 * selectedPower (pureFactors d) d 7 := by
  have h : pureFactors d = ({2,7} : Finset Nat).filter (fun p => p ∈ pureFactors d) := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    refine ⟨fun hp => ⟨?_,hp⟩,And.right⟩
    rcases (Finset.mem_filter.mp hp).2 with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  unfold dimB
  nth_rw 1 [h]
  rw [Finset.prod_filter]
  change (∏ p ∈ ({2,7} : Finset Nat), selectedPower (pureFactors d) d p) = _
  rw [Finset.prod_insert (by decide : 2 ∉ ({7} : Finset Nat)),Finset.prod_singleton]

theorem dimA_rows (d : Nat) : ∃ R, (dimA d,R) ∈ rankRows := by
  have h2 : selectedPower (smallFactors d) d 2 ∈ ([1,2,4] : List Nat) := by
    by_cases h : 2 ∈ smallFactors d
    · have he : d.factorization 2 = 1 ∨ d.factorization 2 = 2 := by
        simpa [isSmall] using (Finset.mem_filter.mp h).2
      rcases he with he|he <;> simp [selectedPower,h,he]
    · simp [selectedPower,h]
  have h3 : selectedPower (smallFactors d) d 3 ∈ ([1,3] : List Nat) := by
    by_cases h : 3 ∈ smallFactors d
    · have he : d.factorization 3 = 1 := by simpa [isSmall] using (Finset.mem_filter.mp h).2
      simp [selectedPower,h,he]
    · simp [selectedPower,h]
  have h5 : selectedPower (smallFactors d) d 5 ∈ ([1,5] : List Nat) := by
    by_cases h : 5 ∈ smallFactors d
    · have he : d.factorization 5 = 1 := by simpa [isSmall] using (Finset.mem_filter.mp h).2
      simp [selectedPower,h,he]
    · simp [selectedPower,h]
  rw [dimA_factor]
  generalize selectedPower (smallFactors d) d 2 = x at *
  generalize selectedPower (smallFactors d) d 3 = y at *
  generalize selectedPower (smallFactors d) d 5 = z at *
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h2 h3 h5
  rcases h2 with rfl|rfl|rfl <;> rcases h3 with rfl|rfl <;> rcases h5 with rfl|rfl <;>
    first | exact ⟨1,by decide⟩ | exact ⟨8,by decide⟩ | exact ⟨27,by decide⟩ |
      exact ⟨16,by decide⟩ | exact ⟨5,by decide⟩ | exact ⟨112,by decide⟩ |
      exact ⟨24,by decide⟩ | exact ⟨42,by decide⟩ | exact ⟨31,by decide⟩ |
      exact ⟨20,by decide⟩ | exact ⟨128,by decide⟩ | exact ⟨46,by decide⟩

theorem b_cap (d : Nat) : dimB d ≤ pureCap (dimA d) := by
  have h7 : selectedPower (pureFactors d) d 7 ≤ 7 := by
    by_cases h : 7 ∈ pureFactors d
    · have he : d.factorization 7 = 1 := by simpa [isPure] using (Finset.mem_filter.mp h).2
      simp [selectedPower,h,he]
    · simp [selectedPower,h]
  have h2 : selectedPower (pureFactors d) d 2 ≤ 8 := by
    by_cases h : 2 ∈ pureFactors d
    · have he : d.factorization 2 = 3 := by simpa [isPure] using (Finset.mem_filter.mp h).2
      simp [selectedPower,h,he]
    · simp [selectedPower,h]
  unfold pureCap
  split
  · rename_i hEven
    have he : 2 ∉ pureFactors d := by
      intro h2pure
      have h2small : 2 ∉ smallFactors d := fun hh =>
        isSmall_not_isPure (Finset.mem_filter.mp hh).2 (Finset.mem_filter.mp h2pure).2
      have hz3 (h : 3 ∈ smallFactors d) : d.factorization 3 = 1 := by
        simpa [isSmall] using (Finset.mem_filter.mp h).2
      have hz5 (h : 5 ∈ smallFactors d) : d.factorization 5 = 1 := by
        simpa [isSmall] using (Finset.mem_filter.mp h).2
      rw [dimA_factor] at hEven
      by_cases h3 : 3 ∈ smallFactors d <;> by_cases h5 : 5 ∈ smallFactors d <;>
        simp [selectedPower,h2small,h3,h5,hz3,hz5] at hEven
    rw [dimB_factor]
    simpa [selectedPower,he] using h7
  · rw [dimB_factor]
    exact (Nat.mul_le_mul h2 h7).trans (by decide)

theorem pure_product_of_7_8 (d : Nat) (h7 : ∃ v : Config 15 7 → ℂ, AME v)
    (h8 : ∃ v : Config 15 8 → ℂ, AME v) :
    ∃ v : Config 15 (dimB d) → ℂ, AME v := by
  apply ame_finset_prod
  intro p hp
  rcases (Finset.mem_filter.mp hp).2 with ⟨rfl,e⟩|⟨rfl,e⟩
  · rw [e]
    exact ⟨by decide,h8⟩
  · rw [e]
    exact ⟨by decide,h7⟩

theorem mother_product_of_small (d : Nat)
    (hsmall : ∀ p e : Nat, p.Prime → 0 < e → ¬(isPure p e ∨ isSmall p e) → p^e < 15 →
      ∃ v : Config 16 (p^e) → ℂ, AME v) :
    ∃ v : Config 16 (dimQ d) → ℂ, AME v := by
  apply ame_finset_prod
  intro p hp
  obtain ⟨hm,hf⟩ := Finset.mem_filter.mp hp
  have hpr := Nat.prime_of_mem_primeFactors hm
  have he := hpr.factorization_pos_of_dvd (fun h => by subst d; simp at hm)
    (Nat.dvd_of_mem_primeFactors hm)
  refine ⟨pow_pos hpr.pos _,?_⟩
  by_cases hb : 15 ≤ p^d.factorization p
  · letI : Fact p.Prime := ⟨hpr⟩
    exact exists_primePower_mother (k := 8) he (by decide) (by omega)
  · exact hsmall p _ hpr he hf (by omega)

theorem range15_of_actual_ensembles {d : Nat} (hd : 26671 ≤ d)
    (h7 : ∃ v : Config 15 7 → ℂ, AME v) (h8 : ∃ v : Config 15 8 → ℂ, AME v)
    (hsmall : ∀ p e : Nat, p.Prime → 0 < e → ¬(isPure p e ∨ isSmall p e) → p^e < 15 →
      ∃ v : Config 16 (p^e) → ℂ, AME v)
    (hu : ∀ a R, (a,R) ∈ rankRows →
      ∃ (u : Fin R → Config 15 a → ℂ) (w : Fin R → ℂ), CouplingEnsemble u w) :
    ∃ v : Config 15 d → ℂ, AME v := by
  obtain ⟨r,hr⟩ := dimA_rows d
  obtain ⟨u,w,hw⟩ := hu _ _ hr
  have he := factorization_exact (d := d) (by omega)
  have hp : 0 < dimB d * dimA d * dimQ d := by rw [he]; omega
  have hp' := Nat.pos_of_mul_pos_right hp
  exact exists_at_fifteen_cutoff_from_data hr (b_cap d)
    (Nat.pos_of_mul_pos_left hp') (Nat.pos_of_mul_pos_right hp')
    (Nat.pos_of_mul_pos_left hp) he.symm hd u w hw
    (mother_product_of_small d hsmall) (pure_product_of_7_8 d h7 h8)

#print axioms Vienna35.Fifteen.range15_of_actual_ensembles
end Vienna35.Fifteen
