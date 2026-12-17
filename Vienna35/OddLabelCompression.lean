module
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical

abbrev NondefaultSlot {C : Type} (V : C → Type) (base : ∀ c, V c) :=
  Σ c, {v : V c // v ≠ base c}

theorem card_nondefaultSlot {C : Type} [Fintype C] {V : C → Type}
    [∀ c, Fintype (V c)] (base : ∀ c, V c) :
    Fintype.card (NondefaultSlot V base) = ∑ c, (Fintype.card (V c) - 1) := by
  classical
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro c _
  rw [Fintype.card_subtype_compl]
  simp

def compressedRecord {C : Type} {V : C → Type} (base : ∀ c, V c) (r : ∀ c, V c) :
    NondefaultSlot V base → ℝ := fun s => if r s.1 = s.2.1 then 1 else 0

def recordWeight {C L : Type} [Fintype L] {V : C → Type} (r : L → ∀ c, V c)
    (w : L → ℝ) (c : C) (v : V c) : ℝ :=
  ∑ l, if r l c = v then w l else 0

theorem recordWeight_sum {C L : Type} [Fintype L] {V : C → Type} [∀ c, Fintype (V c)]
    (r : L → ∀ c, V c) (w : L → ℝ) (c : C) : ∑ v, recordWeight r w c v = ∑ l, w l := by
  unfold recordWeight
  rw [Finset.sum_comm]
  simp

/-- One slot per cut is reconstructed from the unit total mass, so Carathéodory
uses exactly one more than the sum of the nondefault kernel-character counts. -/
theorem compress_label_distributions {C L : Type} [Fintype C] [Fintype L]
    {V : C → Type} [∀ c, Fintype (V c)] (base : ∀ c, V c) (r : L → ∀ c, V c)
    (w : L → ℝ) (hw : ∀ l, 0 ≤ w l) (hs : ∑ l, w l = 1) :
    ∃ (J : Type) (_ : Fintype J) (f : J → L) (p : J → ℝ),
      Fintype.card J ≤ Fintype.card (NondefaultSlot V base) + 1 ∧
      (∀ j, 0 < p j) ∧ (∑ j, p j = 1) ∧
      ∀ c v, recordWeight (r ∘ f) p c v = recordWeight r w c v := by
  let E := NondefaultSlot V base → ℝ
  let z : L → E := fun l => compressedRecord base (r l)
  let X : E := ∑ l, w l • z l
  have hX : X ∈ convexHull ℝ (Set.range z) := by
    exact (convex_convexHull ℝ _).sum_mem (fun l _ => hw l) hs
      (fun l _ => subset_convexHull ℝ _ ⟨l,rfl⟩)
  obtain ⟨J,inst,z',p,hz,hi,hp,hsp,hmean⟩ := eq_pos_convex_span_of_mem_convexHull hX
  letI : Fintype J := inst
  have hh (j : J) := hz (show z' j ∈ Set.range z' from ⟨j,rfl⟩)
  choose f hf using hh
  have hcard : Fintype.card J ≤ Module.finrank ℝ E + 1 :=
    hi.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
  have hdim : Module.finrank ℝ E = Fintype.card (NondefaultSlot V base) := by
    simp [E, Module.finrank_fintype_fun_eq_card]
  rw [hdim] at hcard
  refine ⟨J,inst,f,p,hcard,hp,hsp,?_⟩
  have hnd (c : C) (v : V c) (hv : v ≠ base c) :
      recordWeight (r ∘ f) p c v = recordWeight r w c v := by
    let t : NondefaultSlot V base := ⟨c,⟨v,hv⟩⟩
    have h : ((∑ j, p j • z' j) : NondefaultSlot V base → ℝ) t =
        ((∑ l, w l • z l) : NondefaultSlot V base → ℝ) t :=
      congrFun hmean t
    have hpoint (a : ℝ) (z : NondefaultSlot V base → ℝ) (s : NondefaultSlot V base) :
        (a • z) s = a * z s := rfl
    simp only [Finset.sum_apply, hpoint, ← hf, z, t, compressedRecord,
      mul_ite, mul_one, mul_zero] at h
    exact h
  intro c v
  by_cases hv : v = base c
  · subst v
    have htot : (∑ v, recordWeight (r ∘ f) p c v) = ∑ v, recordWeight r w c v := by
      rw [recordWeight_sum, recordWeight_sum, hs, hsp]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (base c)),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ (base c))] at htot
    have hrem :
        (∑ v ∈ Finset.univ.erase (base c), recordWeight (r ∘ f) p c v) =
         ∑ v ∈ Finset.univ.erase (base c), recordWeight r w c v :=
      Finset.sum_congr rfl (fun v hv => hnd c v (Finset.mem_erase.mp hv).1)
    rwa [hrem, add_right_inj] at htot
  · exact hnd c v hv

#print axioms Vienna35.compress_label_distributions
end
end Vienna35
