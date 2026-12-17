module
public import Mathlib.Data.List.Basic
public section
namespace Vienna14

@[expose] def paritySign (x : ℕ × Bool) : Bool := xor x.2 (x.1 % 2 == 1)

@[expose] def boolVariations (f : ℕ × Bool → Bool) : List (ℕ × Bool) → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: xs => (if f a = f b then 0 else 1) + boolVariations f (b :: xs)

theorem adjacent_paired_variation_le (a b : ℕ × Bool) (hab : b.1 < a.1) :
  (if a.2 = b.2 then 0 else 1) +
    (if paritySign a = paritySign b then 0 else 1) ≤ a.1 - b.1 := by
  by_cases h : a.1 = b.1 + 1
  · have hb : (a.1 % 2 == 1) ≠ (b.1 % 2 == 1) := by
      have hd : a.1 % 2 < 2 := Nat.mod_lt _ (by decide)
      have he : b.1 % 2 < 2 := Nat.mod_lt _ (by decide)
      by_cases f : a.1 % 2 = 1
      · have g : b.1 % 2 = 0 := by omega
        simp [f,g]
      · have f' : a.1 % 2 = 0 := by omega
        have g : b.1 % 2 = 1 := by omega
        simp [f',g]
    have hdiff : a.1-b.1 = 1 := by omega
    rw [hdiff]
    unfold paritySign
    cases a.2 <;> cases b.2 <;> cases ha : (a.1 % 2 == 1) <;>
      cases hc : (b.1 % 2 == 1) <;> simp_all
  · have : 2 ≤ a.1-b.1 := by omega
    split <;> split <;> omega

theorem paired_variation_le_endpoints
    (a : ℕ × Bool) (xs : List (ℕ × Bool)) (lower : ℕ)
    (hchain : (a :: xs).Pairwise (fun x y => y.1 < x.1))
    (hlow : ∀ x ∈ a :: xs, lower ≤ x.1) :
    boolVariations Prod.snd (a :: xs) + boolVariations paritySign (a :: xs) ≤ a.1-lower := by
  induction xs generalizing a with
  | nil => simp [boolVariations]
  | cons b xs ih =>
    rw [List.pairwise_cons] at hchain
    have hab := hchain.1 b (by simp)
    have hbl := hlow b (by simp)
    have hx := ih b hchain.2 (fun x hx => hlow x (by simp [hx]))
    have hy := adjacent_paired_variation_le a b hab
    simp only [boolVariations]
    omega

#print axioms paired_variation_le_endpoints
end Vienna14
