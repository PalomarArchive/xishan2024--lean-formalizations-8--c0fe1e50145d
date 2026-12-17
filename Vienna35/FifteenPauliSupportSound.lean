module
public import Vienna35.FifteenPauliEnumeration

@[expose] public section
namespace Vienna35.Fifteen

theorem filter_submask {a b : Nat} (h : a &&& b = a) (l : List Nat) :
    List.Sublist (l.filter a.testBit) (l.filter b.testBit) := by
  induction l with
  | nil => exact List.Sublist.slnil
  | cons i l ih =>
    have hbit (ha : a.testBit i = true) : b.testBit i = true := by
      have h' := congrArg (fun x => Nat.testBit x i) h
      rw [Nat.testBit_and, ha] at h'
      simpa using h'
    cases ha : a.testBit i <;> cases hb : b.testBit i
    · simpa [ha,hb] using ih
    · rw [List.filter_cons,List.filter_cons,ha,hb]
      exact ih.cons i
    · exact False.elim (Bool.false_ne_true (hb.symm.trans (hbit ha)))
    · rw [List.filter_cons,List.filter_cons,ha,hb]
      exact ih.cons_cons i

theorem popMask_le_of_submask {a b : Nat} (h : a &&& b = a) :
    popMask a ≤ popMask b := (filter_submask h _).length_le

theorem eq_of_submask_popMask {a b : Nat} (h : a &&& b = a) (hb : b < 32768)
    (hcard : popMask a = popMask b) : a = b := by
  have hl := (filter_submask h (List.range 15)).eq_of_length hcard
  have ha : a < 32768 := lt_of_le_of_lt (show a ≤ b from h ▸ Nat.and_le_right) hb
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 15
  · have hh := congrArg (fun l => i ∈ l) hl
    simpa [hi] using hh
  · have hpow : 2^15 ≤ (2:Nat)^i := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hpow)).trans
      (Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hpow)).symm

/-- Complete exact classification of the seven-site marginal on which a
logical-coset label can be supported, for all 4096 subset words. -/
theorem indexedCosetSupport_iff {b : Nat} (hb : popMask b = 7) (hbound : b < 32768) :
    (∃ k < 4096, suppMask (mulMask logicalMask (wordAt k)) &&& b =
      suppMask (mulMask logicalMask (wordAt k))) ↔ b ∈ indexedCosetSupports := by
  have hm (k : Nat) (hk : k < 4096)
      (h : popMask (suppMask (mulMask logicalMask (wordAt k))) ≤ 7) :
      suppMask (mulMask logicalMask (wordAt k)) ∈ indexedCosetSupports := by
    rw [indexedCosetSupports,List.mem_flatMap]
    refine ⟨k/64,List.mem_range.mpr (by omega),?_⟩
    rw [chunkSmallSupports,List.mem_filter]
    refine ⟨List.mem_map.mpr ⟨k%64,List.mem_range.mpr (by omega),?_⟩, by simpa using h⟩
    have hidx : k/64*64 + k%64 = k := by omega
    rw [hidx]
  constructor
  · rintro ⟨k,hk,hs⟩
    let t := suppMask (mulMask logicalMask (wordAt k))
    have he : t ∈ indexedCosetSupports := hm k hk (by simpa only [hb] using popMask_le_of_submask hs)
    have ht : popMask t = 7 := by
      simpa using (List.all_eq_true.mp indexedCosetSupports_seven.2.2 t he)
    exact eq_of_submask_popMask hs hbound (ht.trans hb.symm) ▸ he
  · intro h
    rw [indexedCosetSupports,List.mem_flatMap] at h
    obtain ⟨j,hj,h⟩ := h
    rw [chunkSmallSupports,List.mem_filter,List.mem_map] at h
    obtain ⟨⟨i,hi,he⟩,_⟩ := h
    refine ⟨j*64+i,by have := List.mem_range.mp hj; have := List.mem_range.mp hi; omega,?_⟩
    rw [he, Nat.and_self]

end Vienna35.Fifteen
