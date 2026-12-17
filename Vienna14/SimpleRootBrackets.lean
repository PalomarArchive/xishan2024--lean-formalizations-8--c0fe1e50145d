module
public import Vienna14.RationalRootIntervals
public import Mathlib.FieldTheory.Separable
public section
namespace Vienna14
open Polynomial

theorem simple_root_interval_opposite_signs (P : ℝ[X]) (hP : P.Separable)
    (x a b : ℝ) (ha : a < x) (hb : x < b) (hx : P.eval x = 0)
    (hu : ∀ y ∈ Set.Icc a b, P.eval y = 0 → y = x) :
    P.eval a * P.eval b < 0 := by
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr (show P.IsRoot x from hx)
  have hq (y : ℝ) : P.eval y = (y-x) * Q.eval y := by rw [hQ,eval_mul,eval_sub,eval_X,eval_C]
  have hQx : Q.eval x ≠ 0 := by
    intro hz
    have hd : (X-C x : ℝ[X]) ∣ Q := dvd_iff_isRoot.mpr hz
    obtain ⟨R,hR⟩ := hd
    have hh : (X-C x : ℝ[X])^2 ∣ P := by
      refine ⟨R,?_⟩
      rw [hQ,hR,pow_two,mul_assoc]
    have hh' := (le_rootMultiplicity_iff hP.ne_zero).mpr hh
    have hle := rootMultiplicity_le_one_of_separable hP x
    omega
  have hn (y : ℝ) (hy : y ∈ Set.Icc a b) : Q.eval y ≠ 0 := by
    intro hz
    have he : P.eval y = 0 := by rw [hq,hz,mul_zero]
    exact hQx (hu y hy he ▸ hz)
  have hqa := hn a ⟨le_rfl, (ha.trans hb).le⟩
  have hqb := hn b ⟨(ha.trans hb).le, le_rfl⟩
  have hcont : Continuous (fun y : ℝ => Q.eval y) := Q.continuous
  have hprod : 0 < Q.eval a * Q.eval b := by
    rcases lt_or_gt_of_ne hqa with h₁|h₁ <;> rcases lt_or_gt_of_ne hqb with h₂|h₂
    · exact mul_pos_of_neg_of_neg h₁ h₂
    · obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc (ha.trans hb).le hcont.continuousOn ⟨h₁.le,h₂.le⟩
      exact (hn y hy hy').elim
    · obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc (ha.trans hb).le hcont.neg.continuousOn
        ⟨(neg_nonpos.mpr h₁.le),neg_nonneg.mpr h₂.le⟩
      exact (hn y hy (neg_eq_zero.mp hy')).elim
    · exact mul_pos h₁ h₂
  rw [hq,hq, show (a-x) * Q.eval a * ((b-x) * Q.eval b) =
    ((a-x)*(b-x)) * (Q.eval a * Q.eval b) by ring]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr ha) (sub_pos.mpr hb)) hprod


theorem separable_roots_have_rational_sign_brackets (P : ℝ[X]) (hP : P.Separable)
    (ε : ℝ) (hε : 0 < ε) :
    let S := {x : ℝ | P.eval x = 0}
    ∃ l r : S → ℚ, (∀ x : S, (l x : ℝ) < x.1 ∧ x.1 < (r x : ℝ) ∧ (r x : ℝ) - (l x : ℝ) < ε ∧
      P.eval (l x : ℝ) * P.eval (r x : ℝ) < 0) ∧
      Pairwise (fun x y : S => Disjoint (Set.Icc (l x : ℝ) (r x : ℝ)) (Set.Icc (l y : ℝ) (r y : ℝ))) := by
  intro S
  obtain ⟨l,r,h,hd⟩ := rational_isolating_intervals_for_real_roots P hP.ne_zero ε hε
  refine ⟨l,r,fun x => ?_,hd⟩
  obtain ⟨hl,hr,hw,hu⟩ := h x
  exact ⟨hl,hr,hw,simple_root_interval_opposite_signs P hP x.1 (l x : ℝ) (r x : ℝ) hl hr x.2 hu⟩

theorem sign_brackets_certify_all_roots_of_exact_card {ι : Type*} [Fintype ι] (P : ℝ[X])
    [Fintype {x : ℝ // P.eval x = 0}] (l r : ι → ℚ)
    (hle : ∀ i, l i ≤ r i) (hsgn : ∀ i, P.eval (l i : ℝ) * P.eval (r i : ℝ) < 0)
    (hd : Pairwise (fun i j => Disjoint (Set.Icc (l i : ℝ) (r i : ℝ)) (Set.Icc (l j : ℝ) (r j : ℝ))))
    (hc : Fintype.card ι = Fintype.card {x : ℝ // P.eval x = 0}) :
    ∀ x : ℝ, P.eval x = 0 → ∃! i, x ∈ Set.Icc (l i : ℝ) (r i : ℝ) := by
  have hx (i : ι) : ∃ x : ℝ, x ∈ Set.Icc (l i : ℝ) (r i : ℝ) ∧ P.eval x = 0 := by
    have hi : (l i : ℝ) ≤ (r i : ℝ) := by exact_mod_cast hle i
    rcases mul_neg_iff.mp (hsgn i) with h|h
    · obtain ⟨x,hx,hz⟩ := intermediate_value_Icc hi P.continuous.neg.continuousOn
        ⟨neg_nonpos.mpr h.1.le, neg_nonneg.mpr h.2.le⟩
      exact ⟨x,hx,neg_eq_zero.mp hz⟩
    · exact intermediate_value_Icc hi P.continuous.continuousOn ⟨h.1.le,h.2.le⟩
  choose x hx hzero using hx
  let f (i : ι) : {x : ℝ // P.eval x = 0} := ⟨x i,hzero i⟩
  have hfi : Function.Injective f := by
    intro i j h
    by_contra hn
    have he : x i = x j := congrArg Subtype.val h
    exact (Set.disjoint_left.mp (hd hn) (hx i)) (he.symm ▸ hx j)
  have hf := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfi,hc⟩
  intro y hy
  obtain ⟨i,hi⟩ := hf.surjective ⟨y,hy⟩
  have hiy : x i = y := congrArg Subtype.val hi
  have hmem : y ∈ Set.Icc (l i : ℝ) (r i : ℝ) := hiy ▸ hx i
  refine ⟨i,hmem,fun j hj => ?_⟩
  by_contra hn
  exact (Set.disjoint_left.mp (hd hn) hj) hmem

#print axioms separable_roots_have_rational_sign_brackets
#print axioms sign_brackets_certify_all_roots_of_exact_card
end Vienna14

