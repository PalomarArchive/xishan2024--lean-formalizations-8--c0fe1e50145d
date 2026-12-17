module
public import Vienna35.ThirteenCertificateCheck

@[expose] public section
namespace Vienna35.Thirteen
open Matrix

theorem line_of_augmented {F : Type*} [Field F] {m n : Nat}
    {M : Matrix (Fin m) (Fin n) F} {p : Fin n} {w x : Fin n → F}
    {R : Matrix (Fin n) (Fin (m+1)) F}
    (hr : R * augmented M p = 1) (hw : M *ᵥ w = 0) (hp : w p = 1) (hx : M *ᵥ x = 0) :
    x = x p • w := by
  apply Eleven.injective_of_left_inverse hr
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Matrix.mulVec, dotProduct, augmented, Matrix.of_apply, Fin.lastCases_last]
    simp_rw [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [hp]
  · have hrow (z : Fin n → F) : (augmented M p *ᵥ z) j.castSucc = (M *ᵥ z) j := by
      simp [Matrix.mulVec, dotProduct, augmented]
    rw [hrow,hrow, Matrix.mulVec_smul, hx, hw]
    simp

theorem check_sound {q m n s : Nat} [Fact q.Prime]
    {M : Matrix (Fin m) (Fin n) (ZMod q)} {L : Matrix (Fin s) (Fin n) (ZMod q)}
    {w : CutWitness} (h : check M L w = true) :
    (w.response = 0 ∧ Function.Injective M.mulVec) ∨
      (∃ p : Fin n, ∃ v : Fin n → ZMod q, ∃ c : ZMod q,
        c ≠ 0 ∧ v p = 1 ∧ M *ᵥ v = 0 ∧ L *ᵥ v ≠ 0 ∧
        L *ᵥ v = c • digits q s w.response ∧
        (∀ x : Fin n → ZMod q, M *ᵥ x = 0 → x = x p • v)) := by
  unfold check at h
  split at h
  · rename_i hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hv,hnull⟩,hleft⟩,hresp⟩,hscale⟩,hall⟩ := h
    let p : Fin n := ⟨w.pivot,hp⟩
    let v : Fin n → ZMod q := digits q n w.null
    have hn := Eleven.checkNull_sound hnull
    refine Or.inr ⟨p,v,(w.scale : ZMod q),hscale,hv,hn,?_,?_,?_⟩
    · obtain ⟨j,_,hj⟩ := List.any_eq_true.mp hresp
      exact fun z => (of_decide_eq_true hj) (congrFun z j)
    · funext j
      exact of_decide_eq_true (List.all_eq_true.mp hall j (by simp))
    · exact fun x hx => line_of_augmented (Eleven.checkLeft_sound hleft) hn hv hx
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hr,hl⟩ := h
    exact Or.inl ⟨of_decide_eq_true hr, Eleven.injective_of_left_inverse (Eleven.checkLeft_sound hl)⟩

theorem bad_response_nonzero {q m n s : Nat} [Fact q.Prime]
    {M : Matrix (Fin m) (Fin n) (ZMod q)} {L : Matrix (Fin s) (Fin n) (ZMod q)}
    {w : CutWitness} (h : check M L w = true) (hz : w.response = 0) :
    Function.Injective M.mulVec := by
  rcases check_sound h with hfull | ⟨p,v,c,hc,hp,hm,hn,he,hl⟩
  · exact hfull.2
  · exfalso
    apply hn
    rw [he,hz]
    ext j
    simp [digits]

#print axioms Vienna35.Thirteen.check_sound
#print axioms Vienna35.Thirteen.bad_response_nonzero
end Vienna35.Thirteen
