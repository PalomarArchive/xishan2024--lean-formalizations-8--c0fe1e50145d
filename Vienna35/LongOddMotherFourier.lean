module
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Vienna35.LongOddMother
open scoped BigOperators Matrix
open Finset

variable {K E : Type*} [Field K] [Fintype K] [DecidableEq K] [Field E]
variable (i : K →+* E) (σ : E ≃+* E)

noncomputable def fourierCore (n : ℕ) (c : ℕ → E) (x y : Kˣ) : E :=
  -∑ k ∈ range n, c k * (i x * i (↑y⁻¹ : K))^k

theorem fourierPowerMom (n : ℕ) (hn : Fintype.card K - 1 = n) (k : ℕ) :
    (∑ u : Kˣ, (i (↑u⁻¹ : K)) ^ k) = if n ∣ k then -1 else 0 := by
  classical
  calc
    _ = ∑ u : Kˣ, (i (u : K)) ^ k := Equiv.sum_comp (Equiv.inv Kˣ) _
    _ = i (∑ u : Kˣ, (u : K) ^ k) := by rw [map_sum]; simp_rw [map_pow]
    _ = _ := by rw [FiniteField.sum_pow_units,hn]; split_ifs <;> simp

theorem fourierCore_sum (n : ℕ) (hn : Fintype.card K - 1 = n)
    (hn0 : 0 < n) (c : ℕ → E) (x : Kˣ) :
    (∑ y : Kˣ, fourierCore i n c x y) = c 0 := by
  classical
  unfold fourierCore
  rw [sum_neg_distrib, sum_comm]
  simp_rw [mul_pow,← mul_assoc,← mul_sum,fourierPowerMom i n hn]
  rw [sum_eq_single 0]
  · simp
  · intro k hk hne
    have hnd : ¬ n ∣ k := fun h => (Nat.not_le.mpr (mem_range.mp hk))
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) h)
    simp [hnd]
  · simp [mem_range,hn0]

theorem fourierCore_crossSum (n : ℕ) (hn : Fintype.card K - 1 = n)
    (hσ : ∀ a : K, σ (i a) = i a) (c : ℕ → E) (x z : Kˣ) :
    (∑ y : Kˣ, fourierCore i n c x y * σ (fourierCore i n c z y)) =
      ∑ k ∈ range n, ∑ l ∈ range n, (c k * σ (c l) * (i x)^k * (i z)^l) *
        (if n ∣ k+l then -1 else 0) := by
  classical
  unfold fourierCore
  simp only [map_neg,neg_mul_neg,map_sum,map_mul,map_pow,hσ]
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [sum_comm]
  apply sum_congr rfl
  intro l hl
  rw [← fourierPowerMom i n hn, mul_sum]
  apply sum_congr rfl
  intro y _
  rw [mul_pow,mul_pow,pow_add]
  ring

theorem fourierCore_ratio_sum (n : ℕ) (hn : Fintype.card K - 1 = n)
    (hn0 : 0 < n) (x z : Kˣ) :
    (∑ k ∈ range n, (i x * i (↑z⁻¹ : K)) ^ k) = if x=z then -1 else 0 := by
  classical
  have hc : (n : E) = -1 := by
    have h := fourierPowerMom i n hn 0
    simp only [pow_zero,sum_const,card_univ,nsmul_eq_mul,mul_one,dvd_zero,if_true] at h
    rwa [Fintype.card_units,hn] at h
  by_cases he : x=z
  · subst z
    rw [if_pos rfl,← map_mul]
    simp [hc]
  · rw [if_neg he]
    let r := i x * i (↑z⁻¹ : K)
    have hpow : r^n = 1 := by
      rw [show r = i (↑(x*z⁻¹) : K) by simp [r],← map_pow, ← hn,
        FiniteField.pow_card_sub_one_eq_one _ (Units.ne_zero _),map_one]
    have hr : r ≠ 1 := by
      have hcoe : r = i (↑(x*z⁻¹) : K) := by simp [r]
      rw [hcoe,← map_one i]
      intro h
      have hu : x*z⁻¹ = 1 := Units.ext (i.injective h)
      exact he (mul_inv_eq_one.mp hu)
    change ∑ k ∈ range n, r^k = 0
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hr)
    rw [geom_sum_mul, hpow,sub_self]

theorem fourierCore_gram (n : ℕ) (hn : Fintype.card K - 1 = n)
    (hn0 : 0 < n) (hσ : ∀ a : K, σ (i a) = i a) (c : ℕ → E)
    (hc0 : c 0 = 1) (hcp : ∀ k : ℕ, 0 < k → k < n → c k * σ (c (n-k)) = -1)
    (x z : Kˣ) :
    (∑ y : Kˣ, fourierCore i n c x y * σ (fourierCore i n c z y)) =
      (if x=z then -1 else 0) - 2 := by
  classical
  have hm {k l : ℕ} (hk : k < n) (hl : l < n) :
      n ∣ k+l ↔ (k=0 ∧ l=0) ∨ k+l=n := by
    constructor
    · intro hd
      obtain ⟨d,hd⟩ := hd
      have hd0 : d < 2 := by
        by_contra! he
        have H := Nat.mul_le_mul_left n he
        omega
      have hd' : d=0 ∨ d=1 := by omega
      rcases hd' with rfl | rfl <;> simp_all
    · rintro (⟨rfl,rfl⟩| h)
      · simp
      · rw [h]
  have hs {k l : ℕ} (hk : k < n) (hl : l < n) :
      n ∣ k+l ↔ l = if k=0 then 0 else n-k := by
    rw [hm hk hl]
    split_ifs <;> omega
  rw [fourierCore_crossSum i σ n hn hσ]
  have H (k : ℕ) (hk : k < n) :
      (∑ l ∈ range n, c k * σ (c l) * (i x)^k * (i z)^l *
        (if n ∣ k+l then -1 else 0)) =
      (i x * i (↑z⁻¹ : K))^k - (if k=0 then 2 else 0) := by
    let j := if k=0 then 0 else n-k
    have hj : j < n := by dsimp [j]; split_ifs <;> omega
    have hjd : n ∣ k+j := (hs hk hj).mpr rfl
    rw [sum_eq_single j]
    · rw [if_pos hjd]
      by_cases he : k=0
      · subst k
        simp [j,hc0]
        ring
      · have hkp := hcp k (Nat.pos_of_ne_zero he) hk
        rw [show j=n-k by simp [j,he], hkp]
        have hpow : (i z)^n = 1 := by
          rw [← map_pow,← hn,FiniteField.pow_card_sub_one_eq_one _ (Units.ne_zero _),map_one]
        have h1 : (i z)^k * (i z)^(n-k) = 1 := by rw [← pow_add,Nat.add_sub_of_le hk.le,hpow]
        have h2 : (i z)^k * (i (↑z⁻¹ : K))^k = 1 := by
          rw [← mul_pow,← map_mul]
          simp
        have hh : (i z)^(n-k) = (i (↑z⁻¹ : K))^k := by
          apply mul_left_cancel₀ (pow_ne_zero _ ((map_ne_zero_iff i i.injective).mpr (Units.ne_zero z)))
          exact h1.trans h2.symm
        rw [hh,mul_pow,if_neg he,sub_zero]
        ring
    · intro l hl hjl
      have hnd := mt (hs hk (mem_range.mp hl)).mp hjl
      simp [hnd]
    · simp [hj]
  calc
    _ = ∑ k ∈ range n, ((i x * i (↑z⁻¹ : K))^k - (if k=0 then 2 else 0)) :=
      sum_congr rfl fun k hk => H k (mem_range.mp hk)
    _ = _ := by
      rw [sum_sub_distrib,fourierCore_ratio_sum i n hn hn0]
      simp [hn0]

noncomputable def fourierCoefficient (α τ : E) (k : ℕ) : E :=
  if k%2=0 then α^(k/2) else τ*α^(k/2)

theorem fourierCoefficient_pair (m : ℕ) (α τ : E)
    (hα : σ α = α) (hpow : α^m = -1) (hτ : τ * σ τ = α)
    (k : ℕ) (hk : 0 < k) (hkn : k < 2*m) :
    fourierCoefficient α τ k * σ (fourierCoefficient α τ (2*m-k)) = -1 := by
  by_cases he : k%2=0
  · have he' : (2*m-k)%2=0 := by omega
    rw [fourierCoefficient,if_pos he,fourierCoefficient,if_pos he',map_pow,hα,← pow_add,
      show k/2+(2*m-k)/2=m by omega,hpow]
  · have he' : (2*m-k)%2≠0 := by omega
    rw [fourierCoefficient,if_neg he,fourierCoefficient,if_neg he',map_mul,map_pow,hα]
    calc
      _ = (τ*σ τ)*(α^(k/2)*α^((2*m-k)/2)) := by ring
      _ = α^m := by
        rw [hτ,← pow_add,← pow_succ',show k/2+(2*m-k)/2+1=m by omega]
      _ = -1 := hpow

theorem sum_range_fourier_pair (f : ℕ → E) (m : ℕ) :
    (∑ k ∈ range (2*m), f k) = ∑ j ∈ range m, (f (2*j) + f (2*j+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = (2*m+1)+1 by omega,sum_range_succ,sum_range_succ,
      sum_range_succ,ih]
    ring

theorem fourierCore_repr (m : ℕ) (hm : Fintype.card K - 1 = 2*m)
    (α τ : E) (hpow : α^m = -1) (h2 : (2:E) ≠ 0) (x y : Kˣ) :
    let r := i x * i (↑y⁻¹ : K)
    fourierCore i (2*m) (fourierCoefficient α τ) x y =
      2*(1+τ*r)/(α*r^2-1) := by
  classical
  let r := i x * i (↑y⁻¹ : K)
  change -(∑ k ∈ range (2*m), fourierCoefficient α τ k * r^k) = 2*(1+τ*r)/(α*r^2-1)
  let δ := α*r^2
  have hpowr : r^(2*m) = 1 := by
    rw [show r = i (↑(x*y⁻¹) : K) by simp [r],← map_pow,← hm,
      FiniteField.pow_card_sub_one_eq_one _ (Units.ne_zero _),map_one]
  have hδ : δ^m = -1 := by
    rw [show δ = α*r^2 from rfl,mul_pow,← pow_mul,hpowr,hpow,mul_one]
  have hδn : δ-1 ≠ 0 := by
    intro he
    have he' : δ=1 := sub_eq_zero.mp he
    rw [he',one_pow] at hδ
    apply h2
    calc
      (2:E) = 1+1 := by ring
      _ = 1 + -1 := congrArg (fun t : E => 1+t) hδ
      _ = 0 := by simp
  have hsplit (j : ℕ) :
      fourierCoefficient α τ (2*j)*r^(2*j) +
        fourierCoefficient α τ (2*j+1)*r^(2*j+1) = (1+τ*r)*δ^j := by
    rw [fourierCoefficient,if_pos (by omega),fourierCoefficient,if_neg (by omega)]
    rw [show (2*j)/2=j by omega,show (2*j+1)/2=j by omega,pow_succ,pow_mul]
    simp only [δ,mul_pow]
    ring
  rw [sum_range_fourier_pair]
  simp_rw [hsplit,← mul_sum]
  apply (eq_div_iff hδn).mpr
  rw [neg_mul, mul_assoc, geom_sum_mul, hδ]
  ring

#print axioms fourierCore_repr

noncomputable def fourierBordered (n : ℕ) (c : ℕ → E) (b : E) :
    Matrix (Unit ⊕ Kˣ) (Unit ⊕ Kˣ) E := fun x y =>
  match x, y with
  | .inl _, .inl _ => -b / σ b
  | .inl _, .inr _ => b
  | .inr _, .inl _ => b
  | .inr x, .inr y => fourierCore i n c x y

theorem fourierBordered_hermitian (n : ℕ) (hn : Fintype.card K - 1 = n)
    (hn0 : 0 < n) (hσ : ∀ a : K, σ (i a) = i a)
    (c : ℕ → E) (hc0 : c 0 = 1) (hcp : ∀ k : ℕ, 0 < k → k < n → c k * σ (c (n-k)) = -1)
    (b : E) (h2 : (2:E) ≠ 0) (hb : b * σ b = 2) (hinv : σ (σ b) = b) :
    fourierBordered i σ n c b * ((fourierBordered i σ n c b).map σ)ᵀ = -1 := by
  classical
  let w : E := -b / σ b
  have hb0 : b ≠ 0 := by intro h; simp [h] at hb; exact h2 hb.symm
  have hσb : σ b ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hb0
  have hwσ : σ w = -σ b / b := by simp [w,hinv]
  have hww : w * σ w = 1 := by
    rw [hwσ]; dsimp [w]; field_simp
  have hwL : w * σ b + b = 0 := by dsimp [w]; field_simp; ring
  have hwR : b * σ w + σ b = 0 := by rw [hwσ]; field_simp; ring
  have hc : (Fintype.card Kˣ : E) = -1 := by
    have h := fourierPowerMom i n hn 0
    simpa using h
  have hrow (x : Kˣ) : ∑ u : Kˣ, fourierCore i n c x u = 1 :=
    (fourierCore_sum i n hn hn0 c x).trans hc0
  have hsrow (x : Kˣ) : ∑ u : Kˣ, σ (fourierCore i n c x u) = 1 := by
    rw [← map_sum, hrow,map_one]
  ext x y
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  rcases x with u|x <;> rcases y with v|y
  all_goals simp only [Fintype.sum_unique]
  · cases u; cases v
    change w*σ w + (∑ u : Kˣ, b*σ b) = -
      (1 : Matrix (Unit ⊕ Kˣ) (Unit ⊕ Kˣ) E) (.inl ()) (.inl ())
    simp only [hww,hb,sum_const,card_univ,nsmul_eq_mul,hc,Matrix.one_apply,if_true]
    ring
  · cases u
    change w*σ b + (∑ u : Kˣ, b*σ (fourierCore i n c y u)) = -
      (1 : Matrix (Unit ⊕ Kˣ) (Unit ⊕ Kˣ) E) (.inl ()) (.inr y)
    rw [← mul_sum,hsrow,mul_one,hwL]
    simp [Matrix.one_apply]
  · cases v
    change b*σ w + (∑ u : Kˣ, fourierCore i n c x u * σ b) = -
      (1 : Matrix (Unit ⊕ Kˣ) (Unit ⊕ Kˣ) E) (.inr x) (.inl ())
    rw [← sum_mul,hrow,one_mul,hwR]
    simp [Matrix.one_apply]
  · change b*σ b + (∑ u : Kˣ, fourierCore i n c x u * σ (fourierCore i n c y u)) = -
      (1 : Matrix (Unit ⊕ Kˣ) (Unit ⊕ Kˣ) E) (.inr x) (.inr y)
    rw [hb, fourierCore_gram i σ n hn hn0 hσ c hc0 hcp]
    by_cases hxy : x=y <;> simp [hxy,Matrix.one_apply] <;> ring

noncomputable def exactBorderedParent (α τ b : E) :
    Matrix (Unit ⊕ Kˣ) (Unit ⊕ Kˣ) E := fun x y =>
  match x, y with
  | .inl _, .inl _ => -b / σ b
  | .inl _, .inr _ => b
  | .inr _, .inl _ => b
  | .inr x, .inr y => let r := i x * i (↑y⁻¹ : K)
    2*(1+τ*r)/(α*r^2-1)

theorem exactBorderedParent_eq_fourier (m : ℕ) (hm : Fintype.card K - 1 = 2*m)
    (α τ b : E) (hpow : α^m = -1) (h2 : (2:E) ≠ 0) :
    exactBorderedParent i σ α τ b =
      fourierBordered i σ (2*m) (fourierCoefficient α τ) b := by
  ext x y
  rcases x with ⟨⟩|x <;> rcases y with ⟨⟩|y
  all_goals first | rfl | exact (fourierCore_repr i m hm α τ hpow h2 x y).symm

theorem exactBorderedParent_hermitian (m : ℕ) (hm0 : 0 < m) (hm : Fintype.card K - 1 = 2*m)
    (α τ b : E) (hσ : ∀ a : K, σ (i a) = i a)
    (hα : σ α = α) (hpow : α^m = -1) (hτ : τ*σ τ = α)
    (h2 : (2:E) ≠ 0) (hb : b*σ b = 2) (hbInv : σ (σ b) = b) :
    exactBorderedParent i σ α τ b * ((exactBorderedParent i σ α τ b).map σ)ᵀ = -1 := by
  rw [exactBorderedParent_eq_fourier i σ m hm α τ b hpow h2]
  exact fourierBordered_hermitian i σ _ hm (by omega) hσ _ (by simp [fourierCoefficient])
    (fourierCoefficient_pair σ m α τ hα hpow hτ) b h2 hb hbInv

#print axioms exactBorderedParent_hermitian

#print axioms fourierCore_gram
#print axioms fourierCore_crossSum
#print axioms fourierCore_ratio_sum
end Vienna35.LongOddMother