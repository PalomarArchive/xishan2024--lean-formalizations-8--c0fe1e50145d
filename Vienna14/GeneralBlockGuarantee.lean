module
public import Vienna14.GeneralBlockAttainment
@[expose] public section
namespace Vienna14

theorem blockCeil_pos {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    0 < blockCeil n d := by
  unfold blockCeil
  exact Nat.div_pos (by omega) hd

theorem blockCeil_le_n {n d : ℕ} (hd : 0 < d) : blockCeil n d ≤ n := by
  have h : n ≤ d*n := by
    simpa using Nat.mul_le_mul_right n (show 1 ≤ d by omega)
  unfold blockCeil
  apply (Nat.div_le_iff_le_mul_add_pred hd).2
  omega

theorem blockCeil_previous_smaller {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    d * (blockCeil n d - 1) < n := by
  have hk := blockCeil_pos hn hd
  have hm : d * blockCeil n d ≤ n+d-1 := by
    simpa [blockCeil,Nat.mul_comm] using Nat.div_mul_le_self (n+d-1) d
  have h := Nat.mul_succ d (blockCeil n d - 1)
  rw [show (blockCeil n d - 1).succ = blockCeil n d by omega] at h
  omega

theorem generalBlock_adjacent_lower {n e : ℕ} (hn : 0 < n) (A : Fin e → Square n) :
    let k := blockCeil n (e*e+1)
    ∃ X : Frame n (max 1 (k-1)), Isometry X ∧
      Corrects X (Submodule.span ℂ (Set.range A)) := by
  dsimp only
  let d := e*e+1
  let k := blockCeil n d
  have hd : 0 < d := by dsimp [d]; omega
  have hk := blockCeil_pos hn hd
  by_cases he : k ≤ 2
  · have hmax : max 1 (k-1) = 1 := by omega
    change ∃ X : Frame n (max 1 (k-1)), Isometry X ∧
      Corrects X (Submodule.span ℂ (Set.range A))
    rw [hmax]
    let f : Fin 1 ↪ Fin n := ⟨fun _ => ⟨0,hn⟩,fun _ _ _ => Subsingleton.elim _ _⟩
    exact ⟨_,coordinateEmbeddingFrame_isometry f,rankOneFrame_corrects _ _⟩
  · have hpos : 0 < k-1 := by omega
    have hle : k-1 ≤ n := (Nat.sub_le _ _).trans (blockCeil_le_n hd)
    have hprev : d*(k-1) < n := blockCeil_previous_smaller hn hd
    change ∃ X : Frame n (max 1 (k-1)), Isometry X ∧
      Corrects X (Submodule.span ℂ (Set.range A))
    rw [max_eq_right (by omega : 1 ≤ k-1)]
    apply guaranteed_knill_laflamme_code hpos hle A
    change min (d*(k-1)-n) (k-1) * (2*(d*(k-1)-n)-min (d*(k-1)-n) (k-1)) ≤ e*e
    rw [Nat.sub_eq_zero_of_le hprev.le]
    simp

theorem generalBlock_guarantee_on_compression_range {n e : ℕ} (he : e < n)
    (hbound : let k := blockCeil n (e*e+1)
      let δ := (e*e+1)*k-n
      let b := min δ k
      b*(2*δ-b) ≤ e*e) :
    ExactGuaranteedCode n e (blockCeil n (e*e+1)) := by
  have hd : 0 < e*e+1 := by omega
  exact ⟨fun A => guaranteed_knill_laflamme_code
          (blockCeil_pos (by omega) hd) (blockCeil_le_n hd) A hbound,
    generalBlock_upper_witness he⟩

#print axioms generalBlock_adjacent_lower
#print axioms generalBlock_guarantee_on_compression_range
end Vienna14
