module
public import Vienna14.PairedSignVariation
public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Matrix.Spectrum

public section
namespace Vienna14
open Polynomial
open scoped Classical

theorem coeff_comp_neg_X_eq {R : Type*} [CommRing R] (p : R[X]) (i : ℕ) :
    (p.comp (-X)).coeff i = (-1)^i * p.coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, coeff_add, hp, hq, mul_add]
  | monomial n a =>
    rw [monomial_comp,neg_pow, show (-1 : R[X]) = C (-1) by simp, ← C_pow,← mul_assoc,← C_mul,C_mul_X_pow_eq_monomial]
    by_cases h : n = i
    · subst i
      simp [mul_comm]
    · simp [coeff_monomial, h]

theorem boolVariations_map_coeff
    (f : ℕ → ℝ) (xs : List ℕ) (hx : ∀ i ∈ xs, f i ≠ 0) :
    List.signVariations (xs.map f) =
      boolVariations Prod.snd (xs.map fun i => (i,decide (0 < f i))) := by
  induction xs with
  | nil => simp [boolVariations]
  | cons a xs ih =>
    cases xs with
    | nil => simp [boolVariations]
    | cons b xs =>
      have ha := hx a (by simp)
      have hb := hx b (by simp)
      have he : SignType.sign (f a) = SignType.sign (f b) ↔
          decide (0 < f a) = decide (0 < f b) := by
        rcases lt_or_gt_of_ne ha with h₁|h₁ <;> rcases lt_or_gt_of_ne hb with h₂|h₂ <;>
          simp [h₁,h₂,h₁.not_gt,h₂.not_gt]
      simp only [List.map_cons]
      rw [List.signVariations_cons_cons_of_ne_zero _ ha hb,← List.map_cons (f:=f)]
      simp only [he]
      rw [ih (fun i hi => hx i (List.mem_cons_of_mem _ hi))]
      simp [boolVariations, add_comm]

theorem real_sign_neg_one_pow (a : ℝ) (ha : a ≠ 0) (i : ℕ) :
    decide (0 < (-1)^i * a) = paritySign (i, decide (0 < a)) := by
  unfold paritySign
  have hm : i % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases hi : i % 2 = 1
  · have ho : Odd i := ⟨i/2, by omega⟩
    rw [ho.neg_one_pow]
    rcases lt_or_gt_of_ne ha with hp|hp <;> simp [hi,hp,hp.not_gt]
  · have he : Even i := ⟨i/2,by omega⟩
    rw [he.neg_one_pow]
    have hzero : i % 2 = 0 := by omega
    simp [hzero]

theorem signVariations_comp_neg_X_add_le (p : ℝ[X]) :
    p.signVariations + (p.comp (-X)).signVariations ≤ p.natDegree - p.natTrailingDegree := by
  by_cases hp : p=0
  · simp [hp]
  have hpn : p.comp (-X) ≠ 0 := fun h => hp (comp_neg_X_eq_zero_iff.mp h)
  have hd : (p.comp (-X)).natDegree = p.natDegree := by
    simp only [natDegree,degree_comp_neg_X]
  let range := (List.range (p.natDegree + 1)).reverse
  let xs := range.filter fun i => !decide (p.coeff i = 0)
  have hnon {i : ℕ} : i ∈ xs → p.coeff i ≠ 0 := by
    simp [xs]
  have hnon' (i : ℕ) : (p.comp (-X)).coeff i ≠ 0 ↔ p.coeff i ≠ 0 := by
    rw [coeff_comp_neg_X_eq]
    simp
  have hsv : p.signVariations = List.signVariations (xs.map p.coeff) := by
    rw [Polynomial.signVariations,coeffList_of_ne_zero hp,← List.signVariations_filter_ne_zero,
      List.filter_map]
    rfl
  have hsvn : (p.comp (-X)).signVariations =
      List.signVariations (xs.map (p.comp (-X)).coeff) := by
    rw [Polynomial.signVariations,coeffList_of_ne_zero hpn,hd,← List.signVariations_filter_ne_zero,
      List.filter_map]
    congr 2
    apply List.filter_congr
    intro i hi
    simp only [Function.comp_apply,Bool.not_eq_eq_eq_not, Bool.not_not,decide_eq_decide]
    simpa using not_congr (hnon' i)
  rw [hsv,hsvn,boolVariations_map_coeff _ _ (fun _ => hnon),
    boolVariations_map_coeff _ _ (fun i hi => (hnon' i).2 (hnon hi))]
  have hsign :
      boolVariations Prod.snd (xs.map fun i => (i,decide (0 < (p.comp (-X)).coeff i))) =
        boolVariations paritySign (xs.map fun i => (i,decide (0 < p.coeff i))) := by
    have heaux (l : List ℕ) (hl : ∀ i ∈ l, p.coeff i ≠ 0) :
        boolVariations Prod.snd (l.map fun i => (i,decide (0 < (p.comp (-X)).coeff i))) =
        boolVariations paritySign (l.map fun i => (i,decide (0 < p.coeff i))) := by
      induction l with
      | nil => simp [boolVariations]
      | cons a l ih =>
        cases l with
        | nil => simp [boolVariations]
        | cons b l =>
          simp only [List.map_cons,boolVariations,coeff_comp_neg_X_eq]
          have e₁ := real_sign_neg_one_pow (p.coeff a) (hl a (by simp)) a
          have e₂ := real_sign_neg_one_pow (p.coeff b) (hl b (by simp)) b
          rw [e₁,e₂]
          have hur := ih (fun i hi => hl i (List.mem_cons_of_mem _ hi))
          simp only [List.map_cons,coeff_comp_neg_X_eq,e₂] at hur
          rw [hur]
    exact heaux xs (fun _ => hnon)
  rw [hsign]
  let ys := xs.map fun i => (i,decide (0 < p.coeff i))
  change boolVariations Prod.snd ys + boolVariations paritySign ys ≤ _
  have hchain : ys.Pairwise (fun a b => b.1 < a.1) := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.filter
    exact List.pairwise_reverse.mpr List.pairwise_lt_range
  have hlow : ∀ x ∈ ys, p.natTrailingDegree ≤ x.1 := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact natTrailingDegree_le_of_ne_zero (hnon hi)
  cases hys : ys with
  | nil => simp [boolVariations]
  | cons a l =>
    apply (paired_variation_le_endpoints a l _ (hys ▸ hchain) (hys ▸ hlow)).trans
    apply Nat.sub_le_sub_right
    have ha : a ∈ ys := by rw [hys]; simp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have hr : i ∈ range := List.mem_of_mem_filter hi
    have hr' : i ∈ List.range (p.natDegree+1) := List.mem_reverse.mp hr
    exact Nat.le_of_lt_succ (List.mem_range.mp hr')

theorem root_positive_negative_zero_count (m : Multiset ℝ) :
    m.countP (0 < ·) + m.countP (· < 0) + m.count 0 = m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rcases lt_trichotomy a 0 with h|h|h
    · simp [h,h.not_gt,h.ne'] 
      omega
    · subst a
      simp
      omega
    · simp [h,h.not_gt,h.ne]
      omega

theorem Descartes_exact_of_real_split (p : ℝ[X]) (hs : p.Splits) :
    p.signVariations = p.roots.countP (0 < ·) := by
  have hpos := Polynomial.roots_countP_pos_le_signVariations (P := p)
  have hneg := Polynomial.roots_countP_pos_le_signVariations (P := p.comp (-X))
  rw [roots_comp_neg_X,Multiset.countP_map] at hneg
  have hn : p.roots.countP (fun x => 0 < -x) = p.roots.countP (· < 0) := by
    simp
  rw [← Multiset.countP_eq_card_filter] at hneg
  rw [hn] at hneg
  have hcount := root_positive_negative_zero_count p.roots
  rw [count_roots,rootMultiplicity_eq_natTrailingDegree',← hs.natDegree_eq_card_roots] at hcount
  have hb := signVariations_comp_neg_X_add_le p
  omega

#print axioms Descartes_exact_of_real_split
end Vienna14

