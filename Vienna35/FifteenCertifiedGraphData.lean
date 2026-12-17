module
public import Vienna35.FifteenPhysicalRank
public import Vienna35.FifteenRotationBits
public import Vienna35.FifteenOrbitCoverage

@[expose] public section
namespace Vienna35.Fifteen
open Matrix
open scoped Matrix Classical

structure GraphDataVerified {F : Type} [Field F] [DecidableEq F]
    (g : GraphInput) (decode : Nat → F) where
  full : List (Nat × GraphCutCert)
  bad : List (Nat × GraphCutCert)
  fullOk : ∀ r ∈ full, checkGraphRank g decode r.1 r.2 = true ∧ 7 ≤ r.2.anchor
  badOk : ∀ r ∈ bad, checkGraphRank g decode r.1 r.2 = true ∧ r.2.anchor < 7
  representativeCovered : ∀ r ∈ orbitRepresentatives, r ∈ full.map Prod.fst ∨ r ∈ bad.map Prod.fst
  badRotationClosed : ∀ r ∈ bad.map Prod.fst, rotMask 1 r ∈ bad.map Prod.fst

theorem rotation_closed_cut {Bad : List Nat}
    (h : ∀ m ∈ Bad, rotMask 1 m ∈ Bad) {S : Finset (Fin 15)}
    (hS : cutMask S ∈ Bad) (a : Fin 15) : cutMask (rotatedCut a S) ∈ Bad := by
  let e (k : Nat) : Fin 15 := ⟨k%15,Nat.mod_lt _ (by decide)⟩
  have hf (k : Nat) : cutMask (rotatedCut (e k) S) ∈ Bad := by
    induction k with
    | zero => simpa [e,rotatedCut_zero] using hS
    | succ j ih =>
      have he : e (j+1) = e j+1 := by
        apply Fin.ext
        simp only [e,Fin.val_add]
        omega
      rw [he,rotatedCut_add,cutMask_rotated]
      exact h _ ih
  have he : e a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
  simpa [he] using hf a.val

theorem unexceptional_full_rank {F : Type} [Field F] [DecidableEq F]
    {g : GraphInput} {decode : Nat → F} (C : GraphDataVerified g decode)
    (S : Finset (Fin 15)) (hS : S.card = 7) (h : cutMask S ∉ C.bad.map Prod.fst) :
    Function.Injective (physicalCut g decode S).mulVec := by
  obtain ⟨k,hk,hr⟩ := has_orbit_representative (cutMask S) (cutMask_bound S)
    ((popMask_cutMask S).trans hS)
  let a : Fin 15 := ⟨k,hk⟩
  have hm : cutMask (rotatedCut a S) ∈ orbitRepresentatives := by
    rw [cutMask_rotated]
    exact hr
  rcases C.representativeCovered _ hm with hm|hm
  · obtain ⟨c,hc,he⟩ := List.mem_map.mp hm
    obtain ⟨hok,ha⟩ := C.fullOk c hc
    have hi := (checkGraphRank_sound hok).1 ha
    rw [he] at hi
    exact physicalCut_injective_of_rotated a S (graphCut_physical_injective
      (by simpa [rotatedCut] using hS) hi)
  · have hd := rotation_closed_cut C.badRotationClosed hm (-a)
    rw [← rotatedCut_add,add_neg_cancel,rotatedCut_zero] at hd
    exact False.elim (h hd)

theorem checked_all_kernelResponses {F : Type} [Field F] [DecidableEq F]
    {g : GraphInput} {decode : Nat → F} (C : GraphDataVerified g decode)
    (S : Finset (Fin 15)) (hS : S.card = 7) : KernelResponse g decode S := by
  by_cases h : cutMask S ∈ C.bad.map Prod.fst
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp h
    obtain ⟨hok,hp⟩ := C.badOk r hr
    rw [he] at hok
    exact checked_deficient_kernelResponse hS hp hok
  · exact kernelResponse_of_injective (unexceptional_full_rank C S hS h)

#print axioms Vienna35.Fifteen.checked_all_kernelResponses
end Vienna35.Fifteen
