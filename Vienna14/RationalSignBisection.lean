module
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Vienna14

/-- One executable sign bisection. Exact zeros, including a rational
midpoint root, return a degenerate bracket. -/
def rationalBisectStep (f : ℚ → ℚ) (a b : ℚ) : ℚ × ℚ :=
  let m := (a+b)/2
  if f a = 0 then (a,a)
  else if f b = 0 then (b,b)
  else if f m = 0 then (m,m)
  else if f a * f m < 0 then (a,m)
  else (m,b)

theorem rationalBisectStep_spec (f : ℚ → ℚ) (a b : ℚ)
    (hab : a ≤ b) (hf : f a * f b ≤ 0) :
    let I := rationalBisectStep f a b
    a ≤ I.1 ∧ I.1 ≤ I.2 ∧ I.2 ≤ b ∧
      f I.1 * f I.2 ≤ 0 ∧ I.2-I.1 ≤ (b-a)/2 := by
  dsimp only [rationalBisectStep]
  split
  · rename_i h
    simp [h,hab] <;> linarith
  · split
    · rename_i h
      simp [h,hab] <;> linarith
    · split
      · rename_i h
        exact ⟨by linarith,le_rfl,by linarith,by simp [h],by linarith⟩
      · split
        · rename_i h
          exact ⟨le_rfl,by linarith,by linarith,h.le,by linarith⟩
        · rename_i ha hb hm h
          refine ⟨by linarith,by linarith,le_rfl,?_,by linarith⟩
          by_contra! hp
          have h' : 0 < f a * f ((a+b)/2) :=
            lt_of_le_of_ne (le_of_not_gt h) (mul_ne_zero ha hm).symm
          have hmul := mul_pos h' hp
          have hn := mul_nonpos_of_nonpos_of_nonneg hf
            (sq_nonneg (f ((a+b)/2)))
          nlinarith

/-- Execute precisely n halvings. No test on a real number occurs in the algorithm. -/
def rationalBisect (f : ℚ → ℚ) : ℕ → ℚ → ℚ → ℚ × ℚ
  | 0, a,b => (a,b)
  | n+1,a,b =>
    let I := rationalBisectStep f a b
    rationalBisect f n I.1 I.2

theorem rationalBisect_spec (f : ℚ → ℚ) (n : ℕ) (a b : ℚ)
    (hab : a ≤ b) (hf : f a * f b ≤ 0) :
    let I := rationalBisect f n a b
    a ≤ I.1 ∧ I.1 ≤ I.2 ∧ I.2 ≤ b ∧
      f I.1 * f I.2 ≤ 0 ∧ I.2-I.1 ≤ (b-a)/(2:ℚ)^n := by
  induction n generalizing a b with
  | zero =>
    exact ⟨le_rfl,hab,le_rfl,hf,by simp [rationalBisect]⟩
  | succ n ih =>
    let J := rationalBisectStep f a b
    obtain ⟨ha,hj,hb,hsg,hwidth⟩ := rationalBisectStep_spec f a b hab hf
    obtain ⟨hi₁,hi₂,hi₃,hi₄,hi₅⟩ := ih J.1 J.2 hj hsg
    change a ≤ (rationalBisect f n J.1 J.2).1 ∧
      (rationalBisect f n J.1 J.2).1 ≤ (rationalBisect f n J.1 J.2).2 ∧
      (rationalBisect f n J.1 J.2).2 ≤ b ∧
      f (rationalBisect f n J.1 J.2).1 * f (rationalBisect f n J.1 J.2).2 ≤ 0 ∧ _
    refine ⟨ha.trans hi₁,hi₂,hi₃.trans hb,hi₄,hi₅.trans ?_⟩
    rw [pow_succ,← div_div,div_right_comm]
    exact div_le_div_of_nonneg_right hwidth (by positivity)

/-- Polynomial specialization keeps every comparator and every output rational. -/
def rationalPolynomialBisect (p : Polynomial ℚ) (n : ℕ) (a b : ℚ) : ℚ × ℚ :=
  rationalBisect (fun x => p.eval x) n a b

end Vienna14
