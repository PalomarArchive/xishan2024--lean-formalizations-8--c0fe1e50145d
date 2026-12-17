module
public import Vienna35.LongOddMotherParentCode

@[expose] public section
namespace Vienna35.LongOddMother
noncomputable section
open scoped BigOperators Classical

variable {K E J : Type*} [Field K] [Field E] [Fintype K]

def chartLine (e : E ≃+ K × K) (fstZero : Bool) : AddSubgroup E :=
  (if fstZero then (AddMonoidHom.fst K K).comp e.toAddMonoidHom
    else (AddMonoidHom.snd K K).comp e.toAddMonoidHom).ker

theorem mem_chartLine_true (e : E ≃+ K × K) (z : E) :
    z ∈ chartLine e true ↔ (e z).1 = 0 := Iff.rfl

theorem mem_chartLine_false (e : E ≃+ K × K) (z : E) :
    z ∈ chartLine e false ↔ (e z).2 = 0 := Iff.rfl

def chartLineEquiv (e : E ≃+ K × K) (b : Bool) : ↥(chartLine e b) ≃ K := by
  cases b
  · exact
      ⟨fun z => (e z.val).1, fun k => ⟨e.symm (k,0), by simp [mem_chartLine_false]⟩,
        fun z => Subtype.ext (e.injective (by rw [e.apply_symm_apply]; exact Prod.ext rfl (show (e z.val).2=0 from z.property).symm)),
        fun k => by simp⟩
  · exact
      ⟨fun z => (e z.val).2, fun k => ⟨e.symm (0,k), by simp [mem_chartLine_true]⟩,
        fun z => Subtype.ext (e.injective (by rw [e.apply_symm_apply]; exact Prod.ext (show (e z.val).1=0 from z.property).symm rfl)),
        fun k => by simp⟩

def inputLocal (e : E ≃+ K × K) (Dplus Dminus : Finset J) (j : J) : AddSubgroup E :=
  if j ∈ Dplus then chartLine e true else if j ∈ Dminus then chartLine e false else ⊤

def constrainedInputs (e : E ≃+ K × K) (Dplus Dminus : Finset J) :
    AddSubgroup (J → E) :=
  AddSubgroup.pi Set.univ (inputLocal e Dplus Dminus)

theorem constrainedInput_plus {e : E ≃+ K × K} {Dplus Dminus : Finset J}
    (u : ↥(constrainedInputs e Dplus Dminus)) {j : J} (hj : j ∈ Dplus) :
    (e (u.val j)).1 = 0 := by
  have h := ((AddSubgroup.mem_pi Set.univ).mp u.property) j (Set.mem_univ _)
  simpa [inputLocal,hj,mem_chartLine_true] using h

theorem constrainedInput_minus {e : E ≃+ K × K} {Dplus Dminus : Finset J}
    (u : ↥(constrainedInputs e Dplus Dminus)) {j : J} (hj : j ∈ Dminus) (hjp : j ∉ Dplus) :
    (e (u.val j)).2 = 0 := by
  have h := ((AddSubgroup.mem_pi Set.univ).mp u.property) j (Set.mem_univ _)
  simpa [inputLocal,hjp,hj,mem_chartLine_false] using h

def constrainedInputsEquiv (e : E ≃+ K × K) (Dplus Dminus : Finset J) :
    ↥(constrainedInputs e Dplus Dminus) ≃ (∀ j, ↥(inputLocal e Dplus Dminus j)) where
  toFun u j := ⟨u.val j, ((AddSubgroup.mem_pi Set.univ).mp u.property) j (Set.mem_univ _)⟩
  invFun v := ⟨fun j => (v j).val, (AddSubgroup.mem_pi Set.univ).mpr (fun j _ => (v j).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_inputLocal (e : E ≃+ K × K) (Dplus Dminus : Finset J) (j : J) :
    Nat.card ↥(inputLocal e Dplus Dminus j) =
      (Fintype.card K)^(if j ∈ Dplus ∪ Dminus then 1 else 2) := by
  by_cases h : j ∈ Dplus
  · simp only [inputLocal,h,if_true,Finset.mem_union,true_or,pow_one]
    rw [Nat.card_congr (chartLineEquiv e true),Nat.card_eq_fintype_card]
  by_cases h' : j ∈ Dminus
  · simp only [inputLocal,h,h',if_false,if_true,Finset.mem_union,false_or,pow_one]
    rw [Nat.card_congr (chartLineEquiv e false),Nat.card_eq_fintype_card]
  · simp only [inputLocal,h,h',if_false,Finset.mem_union,or_false]
    change Nat.card (↥(Set.univ : Set E)) = _
    rw [Nat.card_congr (Equiv.Set.univ E),Nat.card_congr e.toEquiv,Nat.card_prod,Nat.card_eq_fintype_card,pow_two]

theorem card_constrainedInputs [Fintype J] (e : E ≃+ K × K) (Dplus Dminus : Finset J)
    (hD : Disjoint Dplus Dminus) :
    Nat.card ↥(constrainedInputs e Dplus Dminus) =
      (Fintype.card K)^(2*Fintype.card J-Dplus.card-Dminus.card) := by
  rw [Nat.card_congr (constrainedInputsEquiv e Dplus Dminus),Nat.card_pi]
  simp_rw [card_inputLocal]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  let S := Dplus ∪ Dminus
  change (∑ j : J, (if j ∈ S then 1 else 2)) = _
  rw [← Finset.sum_add_sum_compl S]
  rw [Finset.sum_congr rfl (fun j hj => if_pos hj),
    Finset.sum_congr rfl (fun j hj => if_neg (Finset.mem_compl.mp hj))]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_compl]
  have hc : S.card = Dplus.card+Dminus.card := Finset.card_union_of_disjoint hD
  have hle : S.card ≤ Fintype.card J := Finset.card_le_univ S
  change S.card + (Fintype.card J-S.card)*2 = _
  omega

#print axioms card_constrainedInputs
end
end Vienna35.LongOddMother
