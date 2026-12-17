module
public import Vienna35.ThirteenCutSound
public import Mathlib.Data.List.NodupEquivFin

@[expose] public section
namespace Vienna35.Thirteen

def cutBatch (b : Fin 143) : List (List (Fin 13)) :=
  (cutLists.drop (12*b.val)).take 12

theorem cutLists_length : cutLists.length = 1716 := by
  simp only [cutLists,List.length_sublistsLen,List.length_finRange]
  decide

theorem cutBatch_length (b : Fin 143) : (cutBatch b).length = 12 := by
  simp only [cutBatch,List.length_take,List.length_drop,cutLists_length]
  have := b.isLt
  omega

theorem mem_some_cutBatch {A : List (Fin 13)} (hA : A ∈ cutLists) :
    ∃ b : Fin 143, A ∈ cutBatch b := by
  obtain ⟨j,hj,he⟩ := List.getElem_of_mem hA
  let b : Fin 143 := ⟨j/12,by rw [cutLists_length] at hj; omega⟩
  have hr : j%12 < (cutBatch b).length := by rw [cutBatch_length]; omega
  refine ⟨b,?_⟩
  have h : (cutBatch b)[j%12] = A := by
    rw [← he]
    have hx : 12*b.val + j%12 = j := by
      change 12*(j/12)+j%12 = j
      omega
    have htake : j%12 < (cutLists.drop (12*b.val)).length := by
      rw [List.length_drop]
      omega
    simp only [cutBatch, List.getElem_take, List.getElem_drop, hx]
  exact h ▸ List.getElem_mem hr

/-- Every six-site cut obtains an actual verified triple, rather than an
assumption that some abstract ensemble has the desired response. -/
theorem allCutCertificates_of_batches (witnesses : Fin 143 → List CutTriple)
    (hlen : ∀ b, (witnesses b).length = 12)
    (hcheck : ∀ b, ((cutBatch b).zip (witnesses b)).all checkTriple = true)
    {A : List (Fin 13)} (hA : A ∈ cutLists) :
    ∃ w : CutTriple, checkTriple (A,w) = true := by
  obtain ⟨b,hb⟩ := mem_some_cutBatch hA
  have hlength : (cutBatch b).length ≤ (witnesses b).length := by rw [cutBatch_length,hlen]
  have hm : (((cutBatch b).zip (witnesses b)).map Prod.fst) = cutBatch b :=
    List.map_fst_zip hlength
  rw [← hm] at hb
  obtain ⟨⟨a,w⟩,hp,he⟩ := List.mem_map.mp hb
  change a = A at he
  subst a
  exact ⟨w,List.all_eq_true.mp (hcheck b) _ hp⟩

#print axioms Vienna35.Thirteen.allCutCertificates_of_batches
end Vienna35.Thirteen
