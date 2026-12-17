module
public import Vienna35.ElevenLocal
public import Vienna35.ElevenPackedProof

@[expose] public section
namespace Vienna35.Eleven
noncomputable section
open Matrix
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem checkPackedBranches_separates {A : List (Fin 11)} {P : PackedCut}
    (hc : checkPackedBranches A P = true)
    {t t' : Fin 6 → F3} (hne : t ≠ t') (he : mb A *ᵥ t = mb A *ᵥ t') :
    ∃ w : Fin 6 → F4, graphBlock A *ᵥ w = 0 ∧
      dotProduct (beta t ∘ traced A - beta t' ∘ traced A) w ≠ 0 := by
  unfold checkPackedBranches at hc
  split at hc
  · rename_i hp
    dsimp only at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨hn,hh⟩,hL⟩,hw⟩,hX⟩ := hc
    refine ⟨_, checkNull_sound hw, beta_pairing_change A (p := ⟨P.pivot,hp⟩) hne ?_ hX⟩
    apply line_of_augFin (checkLeft_sound hL) (checkNull_sound hh) hn
    rw [Matrix.mulVec_sub, he, sub_self]
  · exact (hne (injective_of_left_inverse (checkLeft_sound hc) he)).elim

private theorem checked_zip_exists {A B : Type*} (l : List A) (m : List B)
    (f : A × B → Bool) (hle : l.length ≤ m.length) (hf : (l.zip m).all f = true)
    {a : A} (ha : a ∈ l) : ∃ b, f (a,b) = true := by
  have hz : (l.zip m).map Prod.fst = l := List.map_fst_zip hle
  rw [← hz] at ha
  obtain ⟨⟨a',b⟩, hm, he⟩ := List.mem_map.mp ha
  change a' = a at he
  subst a'
  exact ⟨b,List.all_eq_true.mp hf _ hm⟩

theorem packedCheck_exists {A : List (Fin 11)} (hA : A ∈ cutLists) :
    ∃ P, checkPacked A P = true := by
  have hl : cutLists.length = 462 := by
    rw [cutLists,List.length_sublistsLen,List.length_finRange]
    decide +kernel
  have hp : packedCuts.length = 462 := by rfl
  have hn : cutLists.length ≤ packedCuts.length := hl.le.trans hp.ge
  exact checked_zip_exists cutLists packedCuts verifyPackPair hn all_packedCut_checks hA

local instance packedFin6DecEq : DecidableEq (Fin 6) := Classical.decEq _
local instance packedFin5DecEq : DecidableEq (Fin 5) := Classical.decEq _

theorem localState_uniform_all (P : FieldPhase F4) {A : List (Fin 11)}
    (hA : A ∈ cutLists) (a a' : (Fin 5 → F3) × (Fin 5 → F4)) :
    crossReduction (localState P A) (localState P A) a a' =
      if a = a' then (((12:ℂ)^5))⁻¹ else 0 := by
  obtain ⟨p,hp⟩ := packedCheck_exists hA
  obtain ⟨ha,hg⟩ := checkPacked_sound hp
  apply localState_uniform_of_checks P ha hg _ a a'
  intro t s hne he
  unfold checkPacked at hp
  simp only [Bool.and_eq_true] at hp
  exact checkPackedBranches_separates hp.2 hne he

#print axioms Vienna35.Eleven.localState_uniform_all
end
end Vienna35.Eleven
