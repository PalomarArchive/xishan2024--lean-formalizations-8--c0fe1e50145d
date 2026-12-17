module
public import Vienna35.ThirteenCertificateCheck
@[expose] public section
namespace Vienna35.Thirteen
open Matrix
def fastLeft {q m n : Nat} (R : Matrix (Fin n) (Fin m) (ZMod q))
    (M : Matrix (Fin m) (Fin n) (ZMod q)) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    ((List.finRange m).map fun k => (R i k).val * (M k j).val).sum % q ==
      (if i = j then 1 else 0)
theorem fastLeft_sound {q m n : Nat} [NeZero q] {R : Matrix (Fin n) (Fin m) (ZMod q)}
    {M : Matrix (Fin m) (Fin n) (ZMod q)} (h : fastLeft R M = true) :
    R * M = 1 := by
  funext i j
  have h1 : ((List.finRange m).map fun k => (R i k).val * (M k j).val).sum % q =
      (if i = j then 1 else 0) := by
    exact beq_iff_eq.mp ((List.all_eq_true.mp ((List.all_eq_true.mp h) i (by simp))) j (by simp))
  have h2 := congrArg (fun x : Nat => (x : ZMod q)) h1
  rw [ZMod.natCast_mod, Nat.cast_list_sum, List.map_map] at h2
  have hz : (Nat.cast ∘ fun k : Fin m => (R i k).val * (M k j).val) =
      (fun k => R i k * M k j) := by
    funext k
    exact (Nat.cast_mul _ _).trans (congrArg₂ (· * ·) (ZMod.natCast_zmod_val _) (ZMod.natCast_zmod_val _))
  rw [hz] at h2
  rw [Matrix.mul_apply, Matrix.one_apply, ← List.toFinset_finRange, List.sum_toFinset _ (List.nodup_finRange _)]
  simpa only [apply_ite (fun x : Nat => (x : ZMod q)), Nat.cast_one, Nat.cast_zero] using h2
#print axioms fastLeft_sound
theorem fastLeft_to_checkLeft {q m n : Nat} [Fact q.Prime] {R : Matrix (Fin n) (Fin m) (ZMod q)}
    {M : Matrix (Fin m) (Fin n) (ZMod q)} (h : fastLeft R M = true) :
    Eleven.checkLeft R M = true := by
  exact List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ =>
    decide_eq_true (congrFun (congrFun (fastLeft_sound h) i) j)

def fastCheck {q m n s : Nat} [Fact q.Prime]
    (M : Matrix (Fin m) (Fin n) (ZMod q)) (L : Matrix (Fin s) (Fin n) (ZMod q))
    (w : CutWitness) : Bool :=
  if hp : w.pivot < n then
    let p : Fin n := ⟨w.pivot,hp⟩
    let v := digits q n w.null
    let f := L *ᵥ v
    decide (v p = 1) && Eleven.checkNull M v &&
    fastLeft (Eleven.packedMat q (fun i => (i : ZMod q)) w.left) (augmented M p) &&
    ((List.finRange s).any fun j => decide (f j ≠ 0)) &&
    decide ((w.scale : ZMod q) ≠ 0) &&
    ((List.finRange s).all fun j => decide (f j = (w.scale : ZMod q) * digits q s w.response j))
  else
    decide (w.response = 0) &&
    fastLeft (Eleven.packedMat q (fun i => (i : ZMod q)) w.left) M



theorem fastCheck_to_check {q m n s : Nat} [Fact q.Prime]
    {M : Matrix (Fin m) (Fin n) (ZMod q)} {L : Matrix (Fin s) (Fin n) (ZMod q)}
    {w : CutWitness} (h : fastCheck M L w = true) : check M L w = true := by
  unfold fastCheck at h
  unfold check
  by_cases hp : w.pivot < n
  · simp only [dite_eq_left hp, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨⟨h.1.1.1.1.1,h.1.1.1.1.2⟩,fastLeft_to_checkLeft h.1.1.1.2⟩,h.1.1.2⟩,h.1.2⟩,h.2⟩
  · simp only [dite_eq_right hp, Bool.and_eq_true] at h ⊢
    exact ⟨h.1,fastLeft_to_checkLeft h.2⟩
#print axioms fastCheck_to_check
def fastCheckTriple (p : List (Fin 13) × CutTriple) : Bool :=
  let a := p.1
  let w := p.2
  let r := (w.binary.response, w.ternary.response)
  fastCheck (singleCut a binaryGraph) (singleLabels a binaryLabels) w.binary &&
  fastCheck (singleCut a ternaryGraph) (singleLabels a ternaryLabels) w.ternary &&
  fastCheck (pairCut a) (pairLabels a) w.pair &&
  (decide (r.1 = 0 ∨ r.2 = 0 ∨ r = (15,4) ∨ r = (11,4) ∨ r = (7,7))) &&
  (decide (w.pair.response = 0 ∨ r.2 = 0))

theorem fastCheckTriple_to_checkTriple {p : List (Fin 13) × CutTriple}
    (h : fastCheckTriple p = true) : checkTriple p = true := by
  simp only [checkTriple, fastCheckTriple, Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨⟨fastCheck_to_check h.1.1.1.1, fastCheck_to_check h.1.1.1.2⟩,
    fastCheck_to_check h.1.1.2⟩, h.1.2⟩, h.2⟩

theorem fastAll_to_checkAll {xs : List (List (Fin 13) × CutTriple)}
    (h : xs.all fastCheckTriple = true) : xs.all checkTriple = true :=
  List.all_eq_true.mpr fun x hx =>
    fastCheckTriple_to_checkTriple (List.all_eq_true.mp h x hx)
#print axioms fastAll_to_checkAll
end Vienna35.Thirteen
