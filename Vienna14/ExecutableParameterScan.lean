module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.List.Basic

@[expose] public section
namespace Vienna14

/-- Rational Laplace expansion, used as an executable nonvanishing test. -/
def rationalDet : (n : ℕ) → (Fin n → Fin n → ℚ) → ℚ
  | 0, _ => 1
  | n+1, A => ∑ j : Fin (n+1), (-1 : ℚ)^j.val * A 0 j *
      rationalDet n (fun r c => A r.succ (j.succAbove c))

theorem rationalDet_eq (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) :
    rationalDet n A = A.det := by
  induction n with
  | zero => exact Matrix.det_fin_zero.symm
  | succ n ih =>
    rw [Matrix.det_succ_row_zero]
    simp only [rationalDet]
    apply Finset.sum_congr rfl
    intro j _
    rw [← ih]
    rfl

/-- Find the first successful index in the inclusive interval
`[start,start+increments]`. The scanner itself needs no classical choice. -/
def firstParameter (ok : ℕ → Bool) (start increments : ℕ) : Option ℕ :=
  (List.range' start (increments+1)).find? ok

theorem firstParameter_spec (ok : ℕ → Bool) (start increments u : ℕ) :
    firstParameter ok start increments = some u ↔
      start ≤ u ∧ u ≤ start + increments ∧ ok u = true ∧
      ∀ v, start ≤ v → v < u → ok v = false := by
  unfold firstParameter
  rw [List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hu,i,hi,he,hfail⟩
    rw [List.getElem_range'] at he
    simp only [mul_one, one_mul] at he
    rw [List.length_range'] at hi
    refine ⟨by omega,by omega,hu,?_⟩
    intro v hvs hvu
    have hj : v-start < i := by omega
    have hf := hfail (v-start) hj
    rw [List.getElem_range'] at hf
    simp only [one_mul, Nat.add_sub_of_le hvs, Bool.not_eq_true'] at hf
    exact hf
  · rintro ⟨hlo,hhi,hu,hfail⟩
    have hi : u-start < (List.range' start (increments+1)).length := by
      rw [List.length_range']
      omega
    refine ⟨hu,u-start,hi,?_ ,?_⟩
    · rw [List.getElem_range',one_mul,Nat.add_sub_of_le hlo]
    · intro j hj
      rw [List.getElem_range',one_mul,hfail (start+j) (by omega) (by omega)]
      rfl

theorem firstParameter_some_of_exists (ok : ℕ → Bool) (start increments : ℕ)
    (h : ∃ u, start ≤ u ∧ u ≤ start+increments ∧ ok u = true) :
    ∃ u, firstParameter ok start increments = some u := by
  cases hres : firstParameter ok start increments with
  | some u => exact ⟨u,rfl⟩
  | none =>
    obtain ⟨u,hlo,hhi,hu⟩ := h
    have hm : u ∈ List.range' start (increments+1) := by
      rw [List.mem_range']
      exact ⟨u-start,by omega,by omega⟩
    exact False.elim ((List.find?_eq_none.mp hres u hm) hu)

#print axioms rationalDet_eq
#print axioms firstParameter_spec
#print axioms firstParameter_some_of_exists

end Vienna14
