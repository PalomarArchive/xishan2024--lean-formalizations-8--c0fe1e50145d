module
public import Vienna35.FifteenShareSchedule

@[expose] public section
namespace Vienna35.Fifteen
noncomputable section
open scoped BigOperators Classical

/-- Elementary weighted partition identity used to interpret a schedule as
a mixture rather than just integer data. -/
theorem sum_grouped_by_label {X : Type*} {n : Nat} (l : List X)
    (p : X → ℂ) (a : X → Fin n) (f : Fin n → ℂ) :
    (l.map (fun x => p x * f (a x))).sum =
      ∑ j, (l.map (fun x => if a x = j then p x else 0)).sum * f j := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib]
    rw [← ih]
    congr 1
    simp only [ite_mul,zero_mul]
    symm
    rw [Finset.sum_eq_single (a x)]
    · simp
    · intro j hj hne
      simp [Ne.symm hne]
    · simp

theorem shareMarginal_eq_sum (l : List SharedLabel) (f : SharedLabel → Nat) (j : Nat) :
    shareMarginal l f j = (l.map (fun p => if f p = j then p.2.2.2 else 0)).sum := by
  unfold shareMarginal
  let L := l.filter (fun p => f p == j)
  have hv (l' : List SharedLabel) (s : Nat) :
      l'.foldl (fun a p => a + p.2.2.2) s = s + (l'.map (fun p => p.2.2.2)).sum := by
    induction l' generalizing s with
    | nil => simp
    | cons p l' ih => simp [ih,Nat.add_assoc]
  rw [hv,zero_add]
  induction l with
  | nil => rfl
  | cons p l ih =>
    by_cases h : f p = j
    · simpa [h] using congrArg (fun s => p.2.2.2+s) ih
    · simpa [h] using ih

theorem schedule_expected_factor (l : List SharedLabel) (f : SharedLabel → Nat)
    {N n : Nat} (hN : N ≠ 0) (hn : n ≠ 0)
    (hb : ∀ row ∈ l, f row < n)
    (hw : ∀ j < n, shareMarginal l f j * n = N)
    (v : Fin n → ℂ) :
    (l.map (fun row => ((row.2.2.2 : ℂ) / N) *
      v ⟨f row % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩)).sum =
    (n : ℂ)⁻¹ * ∑ j, v j := by
  let label (p : SharedLabel) : Fin n := ⟨f p % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩
  rw [sum_grouped_by_label l _ label v, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  have hmod (r : SharedLabel) (hr : r ∈ l) : label r = j ↔ f r = j.val := by
    simp [label,Fin.ext_iff,Nat.mod_eq_of_lt (hb r hr)]
  have he :
      (l.map (fun row => if label row = j then ((row.2.2.2 : ℂ) / N) else 0)).sum =
        ((shareMarginal l f j.val : Nat) : ℂ) / N := by
    rw [shareMarginal_eq_sum]
    have inner (k : List SharedLabel)
        (hh : ∀ s ∈ k, label s = j ↔ f s = j.val) :
        (k.map (fun row => if label row = j then ((row.2.2.2 : ℂ) / N) else 0)).sum =
          ((k.map (fun row => if f row = j.val then row.2.2.2 else 0)).sum : ℂ) / N := by
      induction k with
      | nil => simp
      | cons q k hi =>
        have hh₁ := hh q (by simp)
        have hh₂ := hi (fun s hs => hh s (by simp [hs]))
        simp only [List.map_cons,List.sum_cons,hh₂,hh₁]
        split_ifs <;> simp [add_div]
    exact inner l hmod
  rw [he]
  have hz : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have ht := hw j.val j.isLt
  apply (div_eq_iff hz).mpr
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  apply (mul_right_cancel₀ hn')
  rw [mul_assoc,mul_comm (N : ℂ),← mul_assoc,inv_mul_cancel₀ hn',one_mul]
  exact_mod_cast ht

#print axioms Vienna35.Fifteen.schedule_expected_factor
end
end Vienna35.Fifteen
