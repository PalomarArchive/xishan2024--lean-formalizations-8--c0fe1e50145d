module
public import Vienna35.OddCoupling

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical Matrix

def retainLast {n : ℕ} (S : Finset (Fin n)) : Finset (Fin (n+1)) :=
  insert (Fin.last n) (S.map Fin.castSuccEmb)

theorem mem_retainLast_castSucc {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    i.castSucc ∈ retainLast S ↔ i ∈ S := by
  simp [retainLast, Fin.castSucc_ne_last, Fin.castSuccEmb_apply]

theorem card_retainLast {n : ℕ} (S : Finset (Fin n)) : (retainLast S).card = S.card + 1 := by
  have h : Fin.last n ∉ S.map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    exact fun j _ hj => Fin.castSucc_ne_last j hj
  rw [retainLast, Finset.card_insert_of_notMem h, Finset.card_map]

def joinedLastSite {n q : ℕ} (v : Config (n+1) q → ℂ) : Config n q × Fin q → ℂ :=
  fun x => v (Fin.lastCases x.2 x.1)

def retainedMotherWord {n q : ℕ} (S : Finset (Fin n)) (a : LocalConfig q S × Fin q) :
    LocalConfig q (retainLast S) :=
  fun i => Fin.lastCases
    (fun _ => a.2)
    (fun j hj => a.1 ⟨j,(mem_retainLast_castSucc S j).mp hj⟩)
    i.val i.property

theorem retainedMotherWord_injective {n q : ℕ} (S : Finset (Fin n)) :
    Function.Injective (retainedMotherWord (q := q) S) := by
  intro x y h
  apply Prod.ext
  · funext j
    have h' := congrFun h ⟨j.val.castSucc,(mem_retainLast_castSucc S j.val).mpr j.property⟩
    simpa [retainedMotherWord] using h'
  · have h' := congrFun h ⟨Fin.last n, by simp [retainLast]⟩
    simpa [retainedMotherWord] using h'

def complementMotherSite {n : ℕ} (S : Finset (Fin n)) :
    {i : Fin n // i ∉ S} ≃ {i : Fin (n+1) // i ∉ retainLast S} where
  toFun i := ⟨i.val.castSucc, fun h => i.2 ((mem_retainLast_castSucc S i.val).mp h)⟩
  invFun i := Fin.lastCases
    (fun h => False.elim (h (by simp [retainLast])))
    (fun j h => ⟨j,fun h' => h ((mem_retainLast_castSucc S j).mpr h')⟩)
    i.val i.property
  left_inv i := by ext; simp
  right_inv i := by
    apply Subtype.ext
    rcases i with ⟨i,hi⟩
    refine Fin.lastCases ?_ ?_ i hi
    · intro h
      exact False.elim (h (by simp [retainLast]))
    · intro j h
      simp

def complementMotherWord {n q : ℕ} (S : Finset (Fin n)) :
    ComplementConfig q S ≃ ComplementConfig q (retainLast S) :=
  Equiv.arrowCongr (complementMotherSite S) (Equiv.refl _)

theorem motherWord_cut_join {n q : ℕ} (S : Finset (Fin n)) (a : LocalConfig q S × Fin q)
    (b : ComplementConfig q S) :
    (cutEquiv (retainLast S)).symm (retainedMotherWord S a, complementMotherWord S b) =
      Fin.lastCases a.2 ((cutEquiv S).symm (a.1,b)) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · have hlast : Fin.last n ∈ retainLast S := by simp [retainLast]
    simp [cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply, retainedMotherWord, hlast]
  · intro j
    by_cases h : j ∈ S
    · have hm := (mem_retainLast_castSucc S j).mpr h
      simp [cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply, retainedMotherWord, h, hm]
    · have hm : j.castSucc ∉ retainLast S := fun h' => h ((mem_retainLast_castSucc S j).mp h')
      simp [cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply, complementMotherWord,
        complementMotherSite, h, hm]

/-- A genuine even-party AME state gives precisely the last-site mother data
used in the odd coupling lemma. -/
theorem lastSiteUniform_of_even_ame {n q : ℕ} (hn : Odd n)
    {v : Config (n+1) q → ℂ} (hv : AME v) : LastSiteUniform (joinedLastSite v) := by
  intro S hS x y
  have hc : (retainLast S).card = (n+1)/2 := by
    obtain ⟨k,hk⟩ := hn
    rw [card_retainLast, hS]
    omega
  have hm := congrArg (fun M : Matrix (LocalConfig q (retainLast S)) _ ℂ =>
    M (retainedMotherWord S x) (retainedMotherWord S y)) (hv.2 _ hc)
  simp only [cutDensity, reduction, Function.comp_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply] at hm
  rw [← Equiv.sum_comp (complementMotherWord S)] at hm
  simp_rw [motherWord_cut_join] at hm
  unfold crossReduction lastSiteCut joinedLastSite
  rw [hm, card_retainLast, hS, pow_succ]
  by_cases h : x = y
  · subst y; simp
  · have h' : retainedMotherWord S x ≠ retainedMotherWord S y :=
      fun e => h (retainedMotherWord_injective S e)
    simp [h,h']

#print axioms Vienna35.lastSiteUniform_of_even_ame
end
end Vienna35
