module
public import Vienna35.ThirteenGraphState
public import Mathlib.Data.List.NodupEquivFin

@[expose] public section
namespace Vienna35.PureCuts
open Matrix
open scoped BigOperators Classical

structure FieldEncoding (F : Type) [Field F] where
  decode : ℕ → F
  add : ℕ → ℕ → ℕ
  mul : ℕ → ℕ → ℕ
  zero : decode 0 = 0
  one : decode 1 = 1
  map_add : ∀ a b, decode (add a b) = decode a + decode b
  map_mul : ∀ a b, decode (mul a b) = decode a * decode b

def modularEncoding (q : ℕ) [Fact q.Prime] : FieldEncoding (ZMod q) where
  decode a := a
  add a b := (a+b)%q
  mul a b := (a*b)%q
  zero := by simp
  one := by simp
  map_add a b := by rw [ZMod.natCast_mod,Nat.cast_add]
  map_mul a b := by rw [ZMod.natCast_mod,Nat.cast_mul]

def digitsAt (q packed i : ℕ) : ℕ := packed / q^i % q

def cutWord {n : ℕ} (S : Finset (Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun i => decide (i ∈ S)

theorem mem_cutWord {n : ℕ} {S : Finset (Fin n)} {i : Fin n} :
    i ∈ cutWord S ↔ i ∈ S := by simp [cutWord]

theorem cutWord_nodup {n : ℕ} (S : Finset (Fin n)) : (cutWord S).Nodup :=
  (List.nodup_finRange n).filter _

theorem cutWord_length {n : ℕ} (S : Finset (Fin n)) : (cutWord S).length = S.card := by
  rw [← List.toFinset_card_of_nodup (cutWord_nodup S)]
  congr 1
  ext j
  simp [mem_cutWord]

def idxCut {n k : ℕ} (S : Finset (Fin n)) (h : S.card = k) : Fin k ≃ ↥S :=
  (finCongr ((cutWord_length S).trans h).symm).trans
    ((List.Nodup.getEquiv (cutWord S) (cutWord_nodup S)).trans
      (Equiv.subtypeEquivRight fun _ => mem_cutWord))

def codeIndex {n : ℕ} [NeZero n] (A : List (Fin n)) (i : ℕ) : Fin n :=
  A[i]?.getD 0

theorem idxCut_val {n k : ℕ} [NeZero n] (S : Finset (Fin n)) (h : S.card = k)
    (i : Fin k) : (idxCut S h i).val = codeIndex (cutWord S) i := by
  have hlt : i.val < (cutWord S).length := by rw [cutWord_length,h]; exact i.isLt
  simp [idxCut,codeIndex,List.Nodup.getEquiv,hlt]

def complementWord {n : ℕ} (A : List (Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun x => !(A.contains x)

theorem complementWord_cutWord {n : ℕ} (S : Finset (Fin n)) :
    complementWord (cutWord S) = cutWord Sᶜ := by
  unfold complementWord cutWord
  apply List.filter_congr
  intro i _
  simp

def halfCuts (n k : ℕ) [NeZero n] : List (List (Fin n)) :=
  ((List.finRange n).sublistsLen k).filter fun A => A.contains 0

theorem cutWord_mem_halfCuts {n k : ℕ} [NeZero n] {S : Finset (Fin n)}
    (hS : S.card = k) (h0 : 0 ∈ S) : cutWord S ∈ halfCuts n k := by
  apply List.mem_filter.mpr
  refine ⟨?_,by simpa [mem_cutWord] using h0⟩
  exact List.mem_sublistsLen.mpr ⟨List.filter_sublist,(cutWord_length S).trans hS⟩

def dotNat (add mul : ℕ → ℕ → ℕ) (xs : List (ℕ × ℕ)) : ℕ :=
  xs.foldr (fun z v => add (mul z.1 z.2) v) 0

theorem decode_dotNat {F : Type} [Field F] (E : FieldEncoding F) (xs : List (ℕ × ℕ)) :
    E.decode (dotNat E.add E.mul xs) =
      (xs.map fun z => E.decode z.1 * E.decode z.2).sum := by
  induction xs with
  | nil => exact E.zero
  | cons x xs ih =>
    change E.decode (E.add (E.mul x.1 x.2) (dotNat E.add E.mul xs)) = _
    rw [E.map_add,E.map_mul,ih]
    rfl

/-- Finite inverse certificate read as row-major base-q digits. -/
def check {n : ℕ} [NeZero n] (q k : ℕ) (add mul : ℕ → ℕ → ℕ)
    (G : Fin n → Fin n → ℕ) (A : List (Fin n)) (r : ℕ) : Bool :=
  let B := complementWord A
  (List.finRange k).all fun i => (List.finRange k).all fun j =>
    dotNat add mul ((List.finRange k).map fun (l : Fin k) =>
      (digitsAt q r (i*k+l), G (codeIndex B l) (codeIndex A j))) ==
      (if i=j then 1 else 0)

theorem check_sound {F : Type} [Field F] (E : FieldEncoding F) {n : ℕ} [NeZero n]
    (q k : ℕ) (G : Fin n → Fin n → ℕ) (A : List (Fin n)) (r : ℕ)
    (h : check q k E.add E.mul G A r = true) :
    (Matrix.of fun (i j : Fin k) => E.decode (digitsAt q r (i*k+j))) *
    (Matrix.of fun (i j : Fin k) => E.decode
      (G (codeIndex (complementWord A) i) (codeIndex A j))) = 1 := by
  ext i j
  have hh := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h i (by simp)) j (by simp))
  have hk := congrArg E.decode hh
  rw [decode_dotNat] at hk
  rw [Matrix.mul_apply,Matrix.one_apply, ← List.toFinset_finRange,
    List.sum_toFinset _ (List.nodup_finRange _)]
  simp only [List.map_map,apply_ite E.decode,E.zero,E.one] at hk
  exact hk

#print axioms check_sound
end Vienna35.PureCuts
