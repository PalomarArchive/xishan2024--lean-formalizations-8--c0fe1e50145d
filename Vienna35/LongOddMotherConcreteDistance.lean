module
public import Vienna35.LongOddMotherLength
public import Vienna35.LongOddMotherEmbeddedChart
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic

@[expose] public section
/- Norm and antipodal row calculations for Hontarenko–Życzkowski,
    arXiv:2609.11796v2, §S4.2 and equation (S51). Independent Lean implementation. -/

open Polynomial
namespace Vienna35.LongOddMother

variable {F : Type*} [Field F]

set_option maxHeartbeats 300000

noncomputable def normPoly (σ : F ≃+* F) (P Q : F[X]) : F[X] :=
  P * P.map σ - X * (Q * Q.map σ)

lemma natDegree_normProduct (σ : F ≃+* F) (P : F[X]) (h : P ≠ 0) :
    (P * P.map σ).natDegree = 2 * P.natDegree := by
  rw [natDegree_mul h (Polynomial.map_ne_zero_iff (f := (σ : F →+* F)) σ.injective |>.mpr h),
    natDegree_map_eq_of_injective σ.injective]
  omega

lemma natDegree_oddNormProduct (σ : F ≃+* F) (Q : F[X]) (h : Q ≠ 0) :
    (X * (Q * Q.map σ)).natDegree = 2 * Q.natDegree + 1 := by
  rw [natDegree_mul X_ne_zero
    (mul_ne_zero h (Polynomial.map_ne_zero_iff (f := (σ : F →+* F)) σ.injective |>.mpr h)),
    natDegree_X,
    natDegree_normProduct σ Q h]
  omega

lemma normPoly_ne_zero (σ : F ≃+* F)  (P Q : F[X])
    (h : P ≠ 0 ∨ Q ≠ 0) : normPoly σ P Q ≠ 0 := by
  unfold normPoly
  intro hz
  have he := sub_eq_zero.mp hz
  by_cases hp : P = 0
  · have hq := h.resolve_left (not_not_intro hp)
    have hm : Q.map (σ : F →+* F) ≠ 0 := Polynomial.map_ne_zero_iff (f := (σ : F →+* F)) σ.injective |>.mpr hq
    exact (mul_ne_zero X_ne_zero
      (mul_ne_zero hq hm)) (by simpa [hp] using he.symm)
  by_cases hq : Q = 0
  · have hm : P.map (σ : F →+* F) ≠ 0 := Polynomial.map_ne_zero_iff (f := (σ : F →+* F)) σ.injective |>.mpr hp
    exact (mul_ne_zero hp hm) (by simpa [hq] using he)
  have hd := congrArg natDegree he
  rw [natDegree_normProduct σ P hp, natDegree_oddNormProduct σ Q hq] at hd
  omega

lemma normPoly_degree_bound (σ : F ≃+* F) 
    (P Q : F[X]) (n : ℕ) (hp : P = 0 ∨ 2*P.natDegree ≤ n)
    (hq : Q = 0 ∨ 2*Q.natDegree + 1 ≤ n) :
    (normPoly σ P Q).natDegree ≤ n := by
  unfold normPoly
  refine (natDegree_sub_le_of_le (m := n) (n := n) ?_ ?_).trans (max_self n).le
  · rcases hp with hp | hp
    · simp [hp]
    · by_cases hz : P = 0
      · simp [hz]
      · rwa [natDegree_normProduct σ P hz]
  · rcases hq with hq | hq
    · simp [hq]
    · by_cases hz : Q = 0
      · simp [hz]
      · rwa [natDegree_oddNormProduct σ Q hz]


lemma eval_map_of_fixed (σ : F ≃+* F) (P : F[X]) (u : F) (hu : σ u = u) :
    (P.map σ).eval u = σ (P.eval u) := by
  have hh : (σ : F →+* F) u = u := hu
  have he := Polynomial.eval_map_apply (f := (σ : F →+* F)) (p := P) u
  rw [hh] at he
  exact he

lemma square_dvd_normPoly_of_common_root (σ : F ≃+* F)
    (P Q : F[X]) (u : F) (hu : σ u = u)
    (hp : P.eval u = 0) (hq : Q.eval u = 0) :
    (X - C u)^2 ∣ normPoly σ P Q := by
  have hp' : (P.map σ).eval u = 0 := by rw [eval_map_of_fixed σ P u hu, hp, map_zero]
  have hq' : (Q.map σ).eval u = 0 := by rw [eval_map_of_fixed σ Q u hu, hq, map_zero]
  have H (R S : F[X]) (hR : R.eval u = 0) (hS : S.eval u = 0) :
      (X-C u)^2 ∣ R*S := by
    rw [pow_two]
    exact mul_dvd_mul (dvd_iff_isRoot.mpr hR) (dvd_iff_isRoot.mpr hS)
  unfold normPoly
  have hh := H P (P.map σ) hp hp'
  have hg := dvd_mul_of_dvd_right (H Q (Q.map σ) hq hq') (X : F[X])
  exact dvd_sub hh hg

lemma normPoly_singleton_root (σ : F ≃+* F) (P Q : F[X])
    (x θ : F) (hx : σ x = x) (hθ : σ θ = -θ) (hθsq : θ^2 = α)
    (hu : σ (α*x^2) = α*x^2) (htwo : (2 : F) ≠ 0)
    (h : (P.eval (α*x^2) + (θ*x)*Q.eval (α*x^2)) *
           σ (P.eval (α*x^2) + (θ*x)*Q.eval (α*x^2)) +
         (P.eval (α*x^2) - (θ*x)*Q.eval (α*x^2)) *
           σ (P.eval (α*x^2) - (θ*x)*Q.eval (α*x^2)) = 0) :
    (normPoly σ P Q).eval (α*x^2) = 0 := by
  unfold normPoly
  simp only [eval_sub, eval_mul, eval_X, eval_map_of_fixed σ _ _ hu]
  simp only [map_add, map_sub, map_mul, hθ, hx] at h
  have h' : (2 : F) * (P.eval (α*x^2) * σ (P.eval (α*x^2)) -
      (θ^2 * x^2) * (Q.eval (α*x^2) * σ (Q.eval (α*x^2)))) = 0 := by
    calc
      _ = _ := ?_
      _ = 0 := h
    ring
  rw [hθsq] at h'
  exact (mul_eq_zero.mp h').resolve_left htwo

lemma normPoly_counted_roots_le (σ : F ≃+* F) 
    (P Q : F[X]) (h : P ≠ 0 ∨ Q ≠ 0) (n : ℕ)
    (hp : P = 0 ∨ 2*P.natDegree ≤ n) (hq : Q = 0 ∨ 2*Q.natDegree+1 ≤ n)
    [DecidableEq F] (S : Multiset F)
    (hS : ∀ u, (X - C u) ^ S.count u ∣ normPoly σ P Q) :
    S.card ≤ n := by
  apply le_trans (Multiset.card_le_card (Multiset.le_iff_count.mpr ?_))
    ((card_roots' _).trans (normPoly_degree_bound σ P Q n hp hq))
  intro u
  rw [count_roots, le_rootMultiplicity_iff (normPoly_ne_zero σ P Q h)]
  exact hS u


/-- Clear the two conjugate denominators in one admissible mixed row, then
deduce the norm cancellation in (S49). -/
lemma mixed_eval_norm_cancel (σ : F ≃+* F) (d a b U V : F) (hd : d ≠ 0)
    (ha : a ≠ 0) (hab : a * σ a + b * σ b = 0)
    (hi : σ (σ d) = d)
    (hrow : a * (U/d) + b * (V/(σ d)) = 0) :
    U*σ U + V*σ V = 0 := by
  have hσd : σ d ≠ 0 := fun hh => hd (σ.injective (by simpa only [map_zero] using hh))
  have hlin : a * (U/d) = -(b*(V/(σ d))) := eq_neg_of_add_eq_zero_left hrow
  have hh := congrArg (fun t : F => t * σ t) hlin
  simp only [map_neg, neg_mul_neg, map_mul, map_div₀, hi] at hh
  have hh' : (a * σ a) * (U * σ U) = (b * σ b) * (V * σ V) := by
    field_simp at hh
    linear_combination (norm := ring) hh
  have hσa : σ a ≠ 0 := fun hh => ha (σ.injective (by simpa only [map_zero] using hh))
  apply (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero ha hσa)
  linear_combination hh' + (V * σ V) * hab

/-- The genuine rational singleton admissibility implies a root of H. -/
lemma mixed_row_root (σ : F ≃+* F) (α : F) (P Q : F[X])
    (x θ d a b : F) (hx : σ x = x) (hθ : σ θ = -θ) (hθsq : θ^2 = α)
    (hu : σ (α*x^2) = α*x^2) (htwo : (2 : F) ≠ 0)
    (hd : d ≠ 0) (ha : a ≠ 0) (hab : a * σ a + b * σ b = 0)
    (hi : σ (σ d) = d)
    (hrow : a*((P.eval (α*x^2)+(θ*x)*Q.eval (α*x^2))/d) +
      b*((P.eval (α*x^2)-(θ*x)*Q.eval (α*x^2))/(σ d)) = 0) :
    (normPoly σ P Q).eval (α*x^2) = 0 := by
  apply normPoly_singleton_root (α := α) σ P Q x θ hx hθ hθsq hu htwo
  exact mixed_eval_norm_cancel σ d a b _ _ hd ha hab hi hrow

/-- The two original equations in a complete antipodal pair force both
cleared numerator values to be zero. -/
lemma original_pair_values_zero (a b U V : F) (hdet : a^2-b^2 ≠ 0)
    (h₁ : a*U-b*V = 0) (h₂ : a*V-b*U = 0) : U = 0 ∧ V = 0 := by
  constructor
  · apply (mul_eq_zero.mp ?_).resolve_left hdet
    linear_combination a*h₁+b*h₂
  · apply (mul_eq_zero.mp ?_).resolve_left hdet
    linear_combination a*h₂+b*h₁

lemma original_pair_root (σ : F ≃+* F) (α : F) (P Q : F[X])
    (x θ d e a b : F) (hu : σ (α*x^2) = α*x^2)
    (htwo : (2 : F) ≠ 0) (hs : θ*x ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hdet : a^2-b^2 ≠ 0)
    (h₁ : a*((P.eval (α*x^2)+(θ*x)*Q.eval (α*x^2))/d) -
      b*((P.eval (α*x^2)-(θ*x)*Q.eval (α*x^2))/e) = 0)
    (h₂ : a*((P.eval (α*x^2)-(θ*x)*Q.eval (α*x^2))/e) -
      b*((P.eval (α*x^2)+(θ*x)*Q.eval (α*x^2))/d) = 0) :
    (X - C (α*x^2))^2 ∣ normPoly σ P Q := by
  obtain ⟨hplus,hminus⟩ := original_pair_values_zero a b _ _ hdet h₁ h₂
  have hplus' := (div_eq_zero_iff.mp hplus).resolve_right hd
  have hminus' := (div_eq_zero_iff.mp hminus).resolve_right he
  apply square_dvd_normPoly_of_common_root σ P Q _ hu
  · have H : (2:F)*P.eval (α*x^2) = 0 := by
      linear_combination hplus' + hminus'
    exact (mul_eq_zero.mp H).resolve_left htwo
  · have H : ((2:F)*(θ*x))*Q.eval (α*x^2) = 0 := by
      linear_combination hplus' - hminus'
    exact (mul_eq_zero.mp H).resolve_left (mul_ne_zero htwo hs)


lemma border_root (σ : F ≃+* F) (P Q : F[X]) (h : P.eval 0 = 0) :
    (normPoly σ P Q).eval 0 = 0 := by
  simp [normPoly, h]

/-- Mixed coefficients of the deleted antipodal pair are admissible (S51). -/
lemma compressed_row_admissible (σ : F ≃+* F) (c d a b : F)
    (hc : σ c = -c) (hd : σ d = d) (hab : a*σ a + b*σ b = 0) :
    (c*a-d*b)*σ (c*a-d*b) + (d*a-c*b)*σ (d*a-c*b) = 0 := by
  simp only [map_sub, map_mul, hc, hd]
  linear_combination (d^2-c^2)*hab

/- A single row register and a disjoint double-row register cannot exceed
the degree budget; the optional border zero is included in the first. -/
set_option maxHeartbeats 45000 in
lemma mixed_register_bound (σ : F ≃+* F)
    (P Q : F[X]) (h : P ≠ 0 ∨ Q ≠ 0) (n : ℕ)
    (hp : P = 0 ∨ 2*P.natDegree ≤ n) (hq : Q = 0 ∨ 2*Q.natDegree+1 ≤ n)
    [DecidableEq F] (single pair : Finset F) (hd : Disjoint single pair)
    (hs : ∀ u ∈ single, (normPoly σ P Q).eval u = 0)
    (hpairs : ∀ u ∈ pair, (X - C u)^2 ∣ normPoly σ P Q) :
    single.card + 2 * pair.card ≤ n := by
  have hn := normPoly_counted_roots_le σ P Q h n hp hq
    (single.val + (pair.val + pair.val))
  have hn' : (single.val + (pair.val + pair.val)).card ≤ n := by
    refine hn fun u => ?_
    simp only [Multiset.count_add]
    have count1 (s : Finset F) (h : u ∈ s) : s.val.count u = 1 :=
      Multiset.count_eq_one_of_mem s.nodup h
    have count0 (s : Finset F) (h : u ∉ s) : s.val.count u = 0 :=
      Multiset.count_eq_zero_of_notMem h
    by_cases hu : u ∈ single
    · have hv : u ∉ pair := fun hv => (Finset.disjoint_left.mp hd) hu hv
      rw [count1 single hu, count0 pair hv]
      change (X - C u)^1 ∣ normPoly σ P Q
      rw [pow_one]
      exact dvd_iff_isRoot.mpr (hs u hu)
    · by_cases hv : u ∈ pair
      · rw [count0 single hu, count1 pair hv]
        exact hpairs u hv
      · rw [count0 single hu, count0 pair hv]
        exact one_dvd _
  simpa [Multiset.card_add, two_mul] using hn'

#print axioms compressed_row_admissible
#print axioms mixed_register_bound
#print axioms mixed_row_root
#print axioms original_pair_root
#print axioms normPoly_singleton_root
#print axioms square_dvd_normPoly_of_common_root
#print axioms normPoly_counted_roots_le

#print axioms normPoly_ne_zero
#print axioms normPoly_degree_bound


open BigOperators
section KernelNumerator

variable {F : Type*} [Field F]

lemma evenOdd_split (f : F[X]) :
    ∃ P Q : F[X], f = P.comp (X^2) + X * Q.comp (X^2) := by
  refine Polynomial.induction_on' f ?_ ?_
  · intro f g hf hg
    obtain ⟨P,Q,hf⟩ := hf
    obtain ⟨R,S,hg⟩ := hg
    refine ⟨P+R,Q+S,?_⟩
    rw [hf, hg, add_comp, add_comp]
    ring
  · intro n a
    by_cases hn : n % 2 = 0
    · have H : n = 2*(n/2) := by omega
      refine ⟨monomial (n/2) a, 0, ?_⟩
      simp only [zero_comp, mul_zero, add_zero, monomial_comp, ← pow_mul]
      rw [← H, C_mul_X_pow_eq_monomial]
    · have H : n = 2*(n/2)+1 := by omega
      refine ⟨0, monomial (n/2) a, ?_⟩
      simp only [zero_comp, zero_add, monomial_comp, ← pow_mul]
      rw [← mul_assoc, mul_comm (X : F[X]) (C a), mul_assoc, ← pow_succ', ← H,
        C_mul_X_pow_eq_monomial]

lemma evenOdd_bounds (f P Q : F[X]) (n : ℕ) (hd : f.natDegree ≤ n)
    (hf : f = P.comp (X^2) + X * Q.comp (X^2)) :
    (P = 0 ∨ 2*P.natDegree ≤ n) ∧ (Q = 0 ∨ 2*Q.natDegree+1 ≤ n) := by
  have hP : (P.comp (X^2)).natDegree = 2 * P.natDegree := by
    rw [natDegree_comp, natDegree_pow, natDegree_X]
    omega
  have hQ : Q ≠ 0 → (X * Q.comp (X^2)).natDegree = 2 * Q.natDegree + 1 := by
    intro hq
    have hq' : Q.comp (X^2) ≠ 0 := by
      intro hz
      have hnn : (X^2 : F[X]).natDegree ≠ 0 := by simp [natDegree_pow]
      rcases comp_eq_zero_iff.mp hz with h | ⟨_, h⟩
      · exact hq h
      · exact hnn (by rw [h, natDegree_C])
    rw [natDegree_mul X_ne_zero hq', natDegree_X, natDegree_comp, natDegree_pow, natDegree_X]
    omega
  by_cases hq : Q = 0
  · exact ⟨Or.inr (by simpa only [hf, hq, zero_comp, mul_zero, add_zero, hP] using hd),
      Or.inl hq⟩
  have Hq := hQ hq
  by_cases hlt : (P.comp (X^2)).natDegree < (X * Q.comp (X^2)).natDegree
  · have hh : f.natDegree = (X * Q.comp (X^2)).natDegree :=
      hf ▸ natDegree_add_eq_right_of_natDegree_lt hlt
    rw [hP,Hq] at hlt
    rw [hh,Hq] at hd
    exact ⟨Or.inr (by omega), Or.inr hd⟩
  · have hgt : (X * Q.comp (X^2)).natDegree < (P.comp (X^2)).natDegree := by
      rw [hP,Hq] at *
      omega
    have hh : f.natDegree = (P.comp (X^2)).natDegree :=
      hf ▸ natDegree_add_eq_left_of_natDegree_lt hgt
    rw [hP,Hq] at hgt
    rw [hh,hP] at hd
    exact ⟨Or.inr hd, Or.inr (by omega)⟩


variable [DecidableEq F]

noncomputable def polesPoly (J : Finset F) : F[X] :=
  ∏ j ∈ J, (X - C j)

noncomputable def clearNumerator (J : Finset F) (c : F → F) (b : F) : F[X] :=
  C b * polesPoly J + ∑ j ∈ J, C (c j) * polesPoly (J.erase j)

omit [DecidableEq F] in
lemma eval_polesPoly (J : Finset F) (v : F) :
    (polesPoly J).eval v = ∏ j ∈ J, (v-j) := by
  simp [polesPoly, eval_prod]

lemma eval_polesPoly_clear (J : Finset F) (c : F → F) (b v : F)
    (hv : v ∉ J) :
    (clearNumerator J c b).eval v = (b + ∑ j ∈ J, c j / (v-j)) * (polesPoly J).eval v := by
  have hp (j : F) (hj : j ∈ J) :
      (polesPoly J).eval v = (v-j) * (polesPoly (J.erase j)).eval v := by
    simp only [eval_polesPoly]
    rw [mul_comm, Finset.prod_erase_mul _ _ hj]
  simp only [clearNumerator, eval_add, eval_mul, eval_C, eval_finsetSum, add_mul,
    Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hne : v-j ≠ 0 := sub_ne_zero.mpr (fun he => hv (he ▸ hj))
  rw [hp j hj]
  field_simp

lemma eval_polesPoly_at_pole (J : Finset F) (c : F → F) (b j : F) (hj : j ∈ J) :
    (clearNumerator J c b).eval j = c j * (polesPoly (J.erase j)).eval j := by
  have hzero (S : Finset F) (hS : j ∈ S) : (polesPoly S).eval j = 0 := by
    rw [eval_polesPoly]
    exact Finset.prod_eq_zero hS (sub_self j)
  simp only [clearNumerator, eval_add, eval_mul, eval_C, eval_finsetSum, hzero J hj,
    mul_zero, zero_add]
  apply Finset.sum_eq_single j
  · intro i hi hij
    rw [hzero (J.erase i) (Finset.mem_erase.mpr ⟨Ne.symm hij,hj⟩), mul_zero]
  · exact fun h => False.elim (h hj)

omit [DecidableEq F] in
lemma eval_polesPoly_ne_zero (J : Finset F) (v : F) (hv : v ∉ J) :
    (polesPoly J).eval v ≠ 0 := by
  rw [eval_polesPoly]
  exact Finset.prod_ne_zero_iff.mpr (fun j hj => sub_ne_zero.mpr (fun h => hv (h ▸ hj)))

lemma clearNumerator_ne_zero (J : Finset F) (c : F → F) (b : F)
    (h : b ≠ 0 ∨ ∃ j ∈ J, c j ≠ 0) : clearNumerator J c b ≠ 0 := by
  intro hn
  have hz : ∀ j ∈ J, c j = 0 := by
    intro j hj
    have H := eval_polesPoly_at_pole J c b j hj
    rw [hn, eval_zero] at H
    exact (mul_eq_zero.mp H.symm).resolve_right
      (eval_polesPoly_ne_zero _ _ (Finset.notMem_erase j J))
  rcases h with hb | ⟨j,hj,hc⟩
  · have hsum : (∑ j ∈ J, C (c j) * polesPoly (J.erase j)) = 0 :=
      Finset.sum_eq_zero (fun j hj => by simp [hz j hj])
    have hm : polesPoly J ≠ 0 := by
      unfold polesPoly
      exact Finset.prod_ne_zero_iff.mpr (fun a _ => X_sub_C_ne_zero a)
    exact mul_ne_zero (C_ne_zero.mpr hb) hm (by simpa [clearNumerator, hsum] using hn)
  · exact hc (hz j hj)

omit [DecidableEq F] in
lemma natDegree_polesPoly (J : Finset F) : (polesPoly J).natDegree = J.card := by
  rw [polesPoly, natDegree_prod J (fun a => X - C a) (fun a _ => X_sub_C_ne_zero a)]
  simp

lemma clearNumerator_degree (J : Finset F) (c : F → F) (b : F) (n : ℕ)
    (h : b = 0 ∨ J.card ≤ n) (hc : J.card - 1 ≤ n) :
    (clearNumerator J c b).natDegree ≤ n := by
  unfold clearNumerator
  refine (natDegree_add_le_of_degree_le ?_ ?_)
  · rcases h with h | h
    · simp [h]
    · exact (natDegree_mul_le.trans (by simpa [natDegree_polesPoly] using h))
  · apply natDegree_sum_le_of_forall_le
    intro j hj
    apply natDegree_mul_le.trans
    simpa [natDegree_polesPoly, Finset.card_erase_of_mem hj] using hc


omit [DecidableEq F] in
lemma conj_eval_polesPoly (σ : F ≃+* F) (J : Finset F) (v : F)
    (hJ : ∀ j ∈ J, σ j = j) :
    σ ((polesPoly J).eval v) = (polesPoly J).eval (σ v) := by
  simp only [eval_polesPoly, map_prod, map_sub]
  exact Finset.prod_congr rfl (fun j hj => by rw [hJ j hj])

noncomputable def kernelCombo (J : Finset F) (c : F → F) (b v : F) : F :=
  b + ∑ j ∈ J, c j / (v-j)

lemma kernelCombo_eq_num_div (J : Finset F) (c : F → F) (b v : F) (hv : v ∉ J) :
    kernelCombo J c b v = (clearNumerator J c b).eval v / (polesPoly J).eval v := by
  rw [eq_div_iff (eval_polesPoly_ne_zero J v hv), eval_polesPoly_clear J c b v hv]
  rfl

omit [DecidableEq F] in
lemma evenOdd_eval (f P Q : F[X]) (hf : f = P.comp (X^2) + X * Q.comp (X^2)) (v : F) :
    f.eval v = P.eval (v^2) + v * Q.eval (v^2) := by
  simp [hf, eval_comp]

#print axioms conj_eval_polesPoly
#print axioms kernelCombo_eq_num_div

#print axioms clearNumerator_ne_zero
#print axioms clearNumerator_degree
#print axioms eval_polesPoly_clear
#print axioms evenOdd_split
#print axioms evenOdd_bounds

end KernelNumerator


section FullRootLemma

variable [DecidableEq F]

set_option maxHeartbeats 60000 in
/- S4's mixed row nullspace lemma. Finite poles are J; b is the
constant coefficient (zero when infinity is absent).
Elements of single/pair are distinct values v² of their sign classes. -/
theorem mixed_kernel_no_nonzero_combo (σ : F ≃+* F)
    (hinv : ∀ v, σ (σ v) = v) (htwo : (2:F) ≠ 0)
    (J single pair : Finset F) (hJ : ∀ j ∈ J, σ j = j) (hzero : 0 ∉ J)
    (hd : Disjoint single pair) (c : F → F) (b : F) (n : ℕ)
    (hsize : n < single.card + 2*pair.card)
    (hconst : b = 0 ∨ J.card ≤ n) (hpoles : J.card - 1 ≤ n)
    (hsingle : ∀ u ∈ single, (u = 0 ∧ kernelCombo J c b 0 = 0) ∨
      ∃ v a d : F, v^2 = u ∧ σ v = -v ∧ v ∉ J ∧ -v ∉ J ∧
        a ≠ 0 ∧ a*σ a+d*σ d = 0 ∧
        a*kernelCombo J c b v+d*kernelCombo J c b (-v) = 0)
    (hpair : ∀ u ∈ pair, ∃ v a d : F, v^2 = u ∧ σ v = -v ∧
      v ≠ 0 ∧ v ∉ J ∧ -v ∉ J ∧ a^2-d^2 ≠ 0 ∧
      a*kernelCombo J c b v-d*kernelCombo J c b (-v) = 0 ∧
      a*kernelCombo J c b (-v)-d*kernelCombo J c b v = 0) :
    b = 0 ∧ ∀ j ∈ J, c j = 0 := by
  by_contra hn
  have hc : b ≠ 0 ∨ ∃ j ∈ J, c j ≠ 0 := by
    by_contra hh
    push Not at hh
    exact hn hh
  let f := clearNumerator J c b
  have hf0 : f ≠ 0 := clearNumerator_ne_zero J c b hc
  obtain ⟨P,Q,hf⟩ := evenOdd_split f
  have hpq : P ≠ 0 ∨ Q ≠ 0 := by
    by_contra h
    push Not at h
    apply hf0
    simp [hf, h.1, h.2]
  have ⟨hp,hq⟩ := evenOdd_bounds f P Q n (clearNumerator_degree J c b n hconst hpoles) hf
  have hvp (v : F) (hv : v ∉ J) :
      kernelCombo J c b v =
        (P.eval (v^2)+v*Q.eval (v^2))/(polesPoly J).eval v := by
    rw [kernelCombo_eq_num_div J c b v hv]
    change f.eval v / (polesPoly J).eval v = _
    rw [evenOdd_eval f P Q hf]
  have hvm (v : F) (hv : -v ∉ J) :
      kernelCombo J c b (-v) =
        (P.eval (v^2)-v*Q.eval (v^2))/(polesPoly J).eval (-v) := by
    rw [hvp (-v) hv]
    simp [sub_eq_add_neg]
  have hfix (v : F) (hv : σ v = -v) : σ (v^2) = v^2 := by
    simp [hv]
  apply (not_le_of_gt hsize)
  refine mixed_register_bound σ P Q hpq n hp hq single pair hd ?_ ?_
  · intro u hu
    rcases hsingle u hu with ⟨rfl,h⟩ | ⟨v,a,d,rfl,hv,hvj,hmj,ha,had,he⟩
    · apply border_root
      rw [hvp 0 hzero] at h
      have H := (div_eq_zero_iff.mp h).resolve_right (eval_polesPoly_ne_zero _ _ hzero)
      simpa only [zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero] using H
    · have hden := conj_eval_polesPoly σ J v hJ
      rw [hv] at hden
      rw [hvp v hvj, hvm v hmj, ← hden] at he
      have H := mixed_row_root σ (v^2) P Q 1 v ((polesPoly J).eval v) a d
        (map_one σ) hv rfl (by simpa only [one_pow, mul_one] using hfix v hv) htwo
        (eval_polesPoly_ne_zero _ _ hvj) ha had (hinv _) (by simpa only [one_pow, mul_one] using he)
      simpa only [one_pow, mul_one] using H
  · intro u hu
    obtain ⟨v,a,d,rfl,hv,hvn,hvj,hmj,ha,h₁,h₂⟩ := hpair u hu
    rw [hvp v hvj, hvm v hmj] at h₁ h₂
    have H := original_pair_root σ (v^2) P Q 1 v ((polesPoly J).eval v)
      ((polesPoly J).eval (-v)) a d (by simpa only [one_pow, mul_one] using hfix v hv) htwo (by simpa only [one_pow, mul_one] using hvn)
      (eval_polesPoly_ne_zero _ _ hvj) (eval_polesPoly_ne_zero _ _ hmj) ha
      (by simpa using h₁) (by simpa using h₂)
    simpa only [one_pow, mul_one] using H

#print axioms mixed_kernel_no_nonzero_combo
end FullRootLemma
end Vienna35.LongOddMother


open BigOperators
namespace Vienna35.LongOddMother

variable {F R C : Type*} [Field F] [Finite F] [Fintype R] [Fintype C]

/-- Transfer exact column independence of a square finite matrix to row
independence, via finite-cardinality linear duality. -/
theorem row_independent_of_column {M : R → C → F}
    (hcard : Fintype.card R = Fintype.card C)
    (hc : ∀ s : C → F, (∀ i, ∑ j, M i j * s j = 0) → s = 0)
    (w : R → F) (hw : ∀ j, ∑ i, w i * M i j = 0) : w = 0 := by
  classical
  let f (s : C → F) (i : R) := ∑ j, M i j * s j
  have hf : Function.Injective f := by
    intro x y hxy
    have H : x-y = 0 := hc _ (fun i => by
      have h := congrFun hxy i
      change (∑ j, M i j * x j) = (∑ j, M i j * y j) at h
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, h, sub_self])
    exact sub_eq_zero.mp H
  let e : R ≃ C := Fintype.equivOfCardEq hcard
  let g (s : C → F) (j : C) := f s (e.symm j)
  have hg : Function.Injective g := by
    intro x y h
    apply hf
    funext i
    simpa [g] using congrFun h (e i)
  have hgs : Function.Surjective g := Finite.injective_iff_surjective.mp hg
  have hfs : Function.Surjective f := by
    intro y
    obtain ⟨s, hs⟩ := hgs (fun j => y (e.symm j))
    refine ⟨s, ?_⟩
    funext i
    simpa [g] using congrFun hs (e i)
  have H (y : R → F) : ∑ i, w i * y i = 0 := by
    obtain ⟨s, rfl⟩ := hfs y
    simp only [f, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← Finset.sum_mul, hw, zero_mul, Finset.sum_const_zero]
  funext i
  simpa [Pi.zero_apply, mul_ite] using H (fun j => if j = i then 1 else 0)

#print axioms row_independent_of_column
end Vienna35.LongOddMother


namespace Vienna35.LongOddMother
open BigOperators
variable {F : Type*} [Field F] [DecidableEq F]

abbrev RegRows (single pair : Finset F) := (↑single : Type _) ⊕ ((↑pair : Type _) × Bool)
abbrev RegCols (J : Finset F) (t : ℕ) := (↑J : Type _) ⊕ Fin t

noncomputable def regKernel {J : Finset F} {t : ℕ} (v : F) :
    RegCols J t → F := Sum.elim (fun j => (v-j.val)⁻¹) (fun _ => 1)

noncomputable def regCoeff {J : Finset F} {t : ℕ} (c : RegCols J t → F) (j : F) : F :=
  if h : j ∈ J then c (.inl ⟨j,h⟩) else 0

noncomputable def regBorder {J : Finset F} {t : ℕ} (c : RegCols J t → F) : F :=
  ∑ i : Fin t, c (.inr i)

lemma regKernel_apply {J : Finset F} {t : ℕ} (c : RegCols J t → F) (v : F) :
    (∑ j, regKernel v j * c j) = kernelCombo J (regCoeff c) (regBorder c) v := by
  simp only [Fintype.sum_sum_type, regKernel, Sum.elim_inl, Sum.elim_inr, one_mul,
    kernelCombo, regBorder]
  rw [add_comm]
  congr 1
  rw [← Finset.sum_attach J]
  refine Finset.sum_congr rfl ?_
  intro j _
  simp [regCoeff,j.property, div_eq_mul_inv, mul_comm]

lemma regCombo_apply {J : Finset F} {t : ℕ} (c : RegCols J t → F) (v a d : F) :
    (∑ j, (a * regKernel v j + d * regKernel (-v) j) * c j) =
      a*kernelCombo J (regCoeff c) (regBorder c) v +
        d*kernelCombo J (regCoeff c) (regBorder c) (-v) := by
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, regKernel_apply]

lemma regMinusCombo_apply {J : Finset F} {t : ℕ} (c : RegCols J t → F) (v a d : F) :
    (∑ j, (a * regKernel v j - d * regKernel (-v) j) * c j) =
      a*kernelCombo J (regCoeff c) (regBorder c) v -
        d*kernelCombo J (regCoeff c) (regBorder c) (-v) := by
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, regKernel_apply]

noncomputable def regMatrix {J single pair : Finset F} {t : ℕ}
    (sV sA sB : (↑single : Type _) → F) (pV pA pB : (↑pair : Type _) → F) :
    RegRows single pair → RegCols J t → F
  | .inl i, j => if i.val = 0 then regKernel 0 j else
      sA i * regKernel (sV i) j + sB i * regKernel (-(sV i)) j
  | .inr (i,false), j => pA i * regKernel (pV i) j - pB i * regKernel (-(pV i)) j
  | .inr (i,true), j => pA i * regKernel (-(pV i)) j - pB i * regKernel (pV i) j

theorem regMatrix_column_independent (σ : F ≃+* F)
    (hinv : ∀ v, σ (σ v) = v) (htwo : (2:F) ≠ 0)
    (J single pair : Finset F) (t : ℕ) (ht : t ≤ 1)
    (hJ : ∀ j ∈ J, σ j = j) (hz : 0 ∉ J) (hd : Disjoint single pair)
    (hcard : J.card+t = single.card+2*pair.card) (hpos : 0 < J.card+t)
    (sV sA sB : (↑single : Type _) → F) (pV pA pB : (↑pair : Type _) → F)
    (hs : ∀ i, i.val ≠ 0 → (sV i)^2 = i.val ∧ σ (sV i) = -(sV i) ∧
      sV i ∉ J ∧ -(sV i) ∉ J ∧ sA i ≠ 0 ∧ sA i*σ (sA i)+sB i*σ (sB i)=0)
    (hp : ∀ i, (pV i)^2 = i.val ∧ σ (pV i) = -(pV i) ∧ pV i ≠ 0 ∧
      pV i ∉ J ∧ -(pV i) ∉ J ∧ (pA i)^2-(pB i)^2 ≠ 0)
    (c : RegCols J t → F)
    (hc : ∀ i, ∑ j, regMatrix sV sA sB pV pA pB i j * c j = 0) :
    c = 0 := by
  have hmain : regBorder c = 0 ∧ ∀ j ∈ J, regCoeff c j = 0 := by
    refine mixed_kernel_no_nonzero_combo σ hinv htwo J single pair hJ hz hd
      (regCoeff c) (regBorder c) (J.card+t-1) (by omega)
      (by by_cases h : t=0
          · subst t; left; simp [regBorder]
          · right; omega)
      (by omega) ?_ ?_
    · intro u hu
      let i : (↑single : Type _) := ⟨u,hu⟩
      by_cases h0 : u=0
      · left
        refine ⟨h0, ?_⟩
        have H := hc (.inl i)
        simpa only [regMatrix, show i.val=0 from h0, ite_true, regKernel_apply] using H
      · right
        obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hs i h0
        refine ⟨sV i,sA i,sB i,h1,h2,h3,h4,h5,h6,?_⟩
        have H := hc (.inl i)
        simpa only [regMatrix, show i.val ≠ 0 from h0, ite_false, regCombo_apply] using H
    · intro u hu
      let i : (↑pair : Type _) := ⟨u,hu⟩
      obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hp i
      refine ⟨pV i,pA i,pB i,h1,h2,h3,h4,h5,h6,?_,?_⟩
      · simpa only [regMatrix, regMinusCombo_apply] using hc (.inr (i,false))
      · have H := regMinusCombo_apply c (-(pV i)) (pA i) (pB i)
        simp only [neg_neg] at H
        have H0 := hc (.inr (i,true))
        simpa only [regMatrix, H] using H0
  obtain ⟨hb,hfinite⟩ := hmain
  funext j
  cases j with
  | inl j => simpa [regCoeff,j.property] using hfinite j.val j.property
  | inr j =>
    have h : t = 1 := by have := j.isLt; omega
    subst t
    have hj : j = 0 := Subsingleton.elim _ _
    simpa [regBorder,hj] using hb


theorem regMatrix_row_independent [Finite F] (σ : F ≃+* F)
    (hinv : ∀ v, σ (σ v) = v) (htwo : (2:F) ≠ 0)
    (J single pair : Finset F) (t : ℕ) (ht : t ≤ 1)
    (hJ : ∀ j ∈ J, σ j = j) (hz : 0 ∉ J) (hd : Disjoint single pair)
    (hcard : J.card+t = single.card+2*pair.card) (hpos : 0 < J.card+t)
    (sV sA sB : (↑single : Type _) → F) (pV pA pB : (↑pair : Type _) → F)
    (hs : ∀ i, i.val ≠ 0 → (sV i)^2 = i.val ∧ σ (sV i) = -(sV i) ∧
      sV i ∉ J ∧ -(sV i) ∉ J ∧ sA i ≠ 0 ∧ sA i*σ (sA i)+sB i*σ (sB i)=0)
    (hp : ∀ i, (pV i)^2 = i.val ∧ σ (pV i) = -(pV i) ∧ pV i ≠ 0 ∧
      pV i ∉ J ∧ -(pV i) ∉ J ∧ (pA i)^2-(pB i)^2 ≠ 0)
    (w : RegRows single pair → F)
    (hw : ∀ j : RegCols J t, ∑ i, w i * regMatrix sV sA sB pV pA pB i j = 0) :
    w = 0 := by
  apply row_independent_of_column _ _ w hw
  · simpa [RegRows, RegCols, Nat.mul_comm] using hcard.symm
  · exact regMatrix_column_independent σ hinv htwo J single pair t ht hJ hz hd
      hcard hpos sV sA sB pV pA pB hs hp


omit [Field F] [DecidableEq F] in
lemma choose_poles_and_border (J : Finset F) (t m : ℕ) (ht : t ≤ 1)
    (h : m ≤ J.card+t) :
    ∃ S : Finset F, S ⊆ J ∧ ∃ e : ℕ, e ≤ t ∧ S.card+e=m := by
  by_cases hh : m ≤ J.card
  · obtain ⟨S,hS,hc⟩ := Finset.exists_subset_card_eq hh
    exact ⟨S,hS,0,Nat.zero_le _,by omega⟩
  · exact ⟨J,Finset.Subset.rfl,1,by omega,by omega⟩

#print axioms regMatrix_row_independent
#print axioms regMatrix_column_independent
end Vienna35.LongOddMother


namespace Vienna35.LongOddMother
open BigOperators
variable {F : Type*} [Field F] [DecidableEq F]

noncomputable def supportPairs (A D : Finset F) (c d : F → F) : Finset F :=
  A.filter (fun u => u ∉ D ∧ c u ≠ 0 ∧ d u ≠ 0)

noncomputable def supportMixed (A D : Finset F) (c d : F → F) : Finset F :=
  A.filter (fun u => (c u ≠ 0 ∨ d u ≠ 0) ∧ ¬(u ∉ D ∧ c u ≠ 0 ∧ d u ≠ 0))

noncomputable def supportSingles (A D : Finset F) (c d : F → F) (b : F) : Finset F :=
  if b = 0 then supportMixed A D c d else insert 0 (supportMixed A D c d)

lemma supportSingles_disjoint (A D : Finset F) (c d : F → F) (b : F)
    (hz : 0 ∉ A) : Disjoint (supportSingles A D c d b) (supportPairs A D c d) := by
  apply Finset.disjoint_left.mpr
  intro u hs hp
  simp only [supportPairs, Finset.mem_filter] at hp
  have h0 : u ≠ 0 := fun h => hz (h ▸ hp.1)
  have hs' : u ∈ supportMixed A D c d := by
    by_cases hb : b=0 <;> simpa [supportSingles,hb,h0] using hs
  exact (Finset.mem_filter.mp hs').2.2 hp.2

lemma support_register_card (A D : Finset F) (c d : F → F) (b : F)
    (hDA : D ⊆ A) (hz : 0 ∉ A) :
    (supportSingles A D c d b).card + 2*(supportPairs A D c d).card ≤
      (if b=0 then 0 else 1) + ((A \ D).filter (fun u => c u ≠ 0)).card +
        ((A \ D).filter (fun u => d u ≠ 0)).card + D.card := by
  have h0 : 0 ∉ supportMixed A D c d := fun h => hz (Finset.mem_filter.mp h).1
  have hC : (supportSingles A D c d b).card =
      (if b=0 then 0 else 1) + (supportMixed A D c d).card := by
    by_cases hb : b=0
    · simp [supportSingles,hb]
    · simp [supportSingles,hb, Finset.card_insert_of_notMem h0,Nat.add_comm]
  have hc (k : F → F) :
      ((A \ D).filter (fun u => k u ≠ 0)).card =
        (A.filter fun u => u ∉ D ∧ k u ≠ 0).card := by
    congr 1
    ext u
    simp only [Finset.mem_filter,Finset.mem_sdiff,and_assoc]
  have hd : D = A.filter (· ∈ D) := by
    ext u
    exact ⟨fun h => Finset.mem_filter.mpr ⟨hDA h,h⟩, fun h => (Finset.mem_filter.mp h).2⟩
  have H : (supportMixed A D c d).card + 2*(supportPairs A D c d).card ≤
      ((A \ D).filter (fun u => c u ≠ 0)).card +
      ((A \ D).filter (fun u => d u ≠ 0)).card + D.card := by
    rw [hc c, hc d]
    conv_rhs => rw [hd]
    simp only [supportMixed,supportPairs,Finset.card_filter,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro u hu
    by_cases hD : u ∈ D <;> by_cases hC : c u = 0 <;> by_cases hE : d u = 0 <;>
      simp [hD,hC,hE]
  omega

lemma support_register_pos (A D : Finset F) (c d : F → F) (b : F)
    (h : b ≠ 0 ∨ ∃ u ∈ A, c u ≠ 0 ∨ d u ≠ 0) :
    0 < (supportSingles A D c d b).card+2*(supportPairs A D c d).card := by
  rcases h with hb | ⟨u,hu,hact⟩
  · have hmem : 0 ∈ supportSingles A D c d b := by simp [supportSingles,hb]
    have H := Finset.card_pos.mpr ⟨0,hmem⟩
    omega
  · by_cases hp : u ∉ D ∧ c u ≠ 0 ∧ d u ≠ 0
    · have hmem : u ∈ supportPairs A D c d := Finset.mem_filter.mpr ⟨hu,hp⟩
      have H := Finset.card_pos.mpr ⟨u,hmem⟩
      omega
    · have hmem : u ∈ supportMixed A D c d := Finset.mem_filter.mpr ⟨hu,hact,hp⟩
      have hmem' : u ∈ supportSingles A D c d b := by
        by_cases hb : b=0 <;> simp [supportSingles,hb,hmem]
      have H := Finset.card_pos.mpr ⟨u,hmem'⟩
      omega

omit [DecidableEq F] in
lemma compression_norm_generic (σ : F ≃+* F) (c d a b : F)
    (hcross : c*σ d+d*σ c=0) (hab : a*σ a+b*σ b=0) :
    (c*a-d*b)*σ (c*a-d*b) + (d*a-c*b)*σ (d*a-c*b) = 0 := by
  simp only [map_sub,map_mul]
  linear_combination (c*σ c+d*σ d)*hab-(a*σ b+b*σ a)*hcross

lemma supportMixed_admissible (σ : F ≃+* F) (A D : Finset F) (c d : F → F)
    (a b : F) (hab : a*σ a+b*σ b=0) (hdet : a^2-b^2 ≠ 0)
    (hD : ∀ u ∈ D, σ (c u) = -(c u) ∧ σ (d u) = d u)
    (u : F) (hu : u ∈ supportMixed A D c d) :
    c u*a-d u*b ≠ 0 ∧
      (c u*a-d u*b)*σ (c u*a-d u*b) + (d u*a-c u*b)*σ (d u*a-c u*b) = 0 := by
  have hc : c u*σ (d u)+d u*σ (c u)=0 := by
    by_cases hd : u ∈ D
    · obtain ⟨hc,hd⟩ := hD u hd
      rw [hc,hd]
      ring
    · by_contra H
      have hn : c u ≠ 0 ∧ d u ≠ 0 := by
        constructor
        · intro hc; simp [hc] at H
        · intro hc; simp [hc] at H
      exact (Finset.mem_filter.mp hu).2.2 ⟨hd, hn.1, hn.2⟩
  have H := compression_norm_generic σ (c u) (d u) a b hc hab
  refine ⟨?_,H⟩
  intro h0
  have h1 : (d u*a-c u*b)*σ (d u*a-c u*b)=0 := by simpa only [h0,zero_mul,zero_add] using H
  have h2 : d u*a-c u*b=0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact h
    · exact σ.injective (h.trans (map_zero σ).symm)
  have hx : (a^2-b^2)*c u=0 := by linear_combination a*h0+b*h2
  have hy : (a^2-b^2)*d u=0 := by linear_combination a*h2+b*h0
  rcases (Finset.mem_filter.mp hu).2.1 with hh | hh
  · exact hh ((mul_eq_zero.mp hx).resolve_left hdet)
  · exact hh ((mul_eq_zero.mp hy).resolve_left hdet)

#print axioms support_register_card
#print axioms supportMixed_admissible
end Vienna35.LongOddMother


namespace Vienna35.LongOddMother
open BigOperators
variable {F : Type*} [Field F] [DecidableEq F]

noncomputable def supportWeight {A D : Finset F} {c d : F → F} {b : F} :
    RegRows (supportSingles A D c d b) (supportPairs A D c d) → F
  | .inl i => if i.val = 0 then b else 1
  | .inr (i,false) => c i.val
  | .inr (i,true) => d i.val

noncomputable def localPairEval (c d a e kv km : F) : F :=
  c*(a*kv-e*km)+d*(a*km-e*kv)

omit [DecidableEq F] in
lemma localPairEval_comp (c d a e kv km : F) :
    localPairEval c d a e kv km = (c*a-d*e)*kv+(d*a-c*e)*km := by
  unfold localPairEval
  ring

noncomputable def supportMatrix {J A D : Finset F} {t : ℕ}
    (c d v : F→F) (b a e : F) :
    RegRows (supportSingles A D c d b) (supportPairs A D c d) → RegCols J t → F :=
  regMatrix (fun i => v i.val) (fun i => c i.val*a-d i.val*e)
    (fun i => d i.val*a-c i.val*e) (fun i => v i.val) (fun _ => a) (fun _ => e)

lemma supportMatrix_sum {J A D : Finset F} {t : ℕ} (c d v : F→F) (b a e : F)
    (hz : 0 ∉ A) (j : RegCols J t) :
    (∑ i, supportWeight i * supportMatrix (A := A) (D := D) c d v b a e i j) =
      b*regKernel 0 j + ∑ u ∈ A, localPairEval (c u) (d u) a e
        (regKernel (v u) j) (regKernel (-(v u)) j) := by
  let s := supportSingles A D c d b
  let p := supportPairs A D c d
  let R (u : F) := localPairEval (c u) (d u) a e (regKernel (v u) j) (regKernel (-(v u)) j)
  have Hs : (∑ i : ↥s, supportWeight (.inl i) *
      supportMatrix (A:=A) (D:=D) c d v b a e (.inl i) j) =
      ∑ u ∈ s, if u=0 then b*regKernel 0 j else R u := by
    rw [← Finset.sum_attach s]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : i.val=0 <;>
      simp [supportMatrix,regMatrix,supportWeight,h,R,localPairEval_comp]
  have Hp : (∑ i : ↥p × Bool, supportWeight (b:=b) (.inr i) *
      supportMatrix (A:=A) (D:=D) c d v b a e (.inr i) j) = ∑ u ∈ p, R u := by
    rw [Fintype.sum_prod_type,← Finset.sum_attach p]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Fintype.sum_bool,supportWeight,supportMatrix,regMatrix,R,localPairEval]
    ring
  have Hborder :
      (∑ u ∈ s, if u=0 then b*regKernel 0 j else R u) =
        b*regKernel 0 j + ∑ u ∈ supportMixed A D c d, R u := by
    have hm : ∀ u ∈ supportMixed A D c d, u ≠ 0 :=
      fun u hu h => hz (h ▸ (Finset.mem_filter.mp hu).1)
    have He : (∑ u ∈ supportMixed A D c d, if u=0 then b*regKernel 0 j else R u) =
        ∑ u ∈ supportMixed A D c d, R u := by
      exact Finset.sum_congr rfl (fun u hu => by simp [hm u hu])
    by_cases hb : b=0
    · simpa [s,supportSingles,hb] using He
    · have h0 : 0 ∉ supportMixed A D c d := fun h => hm 0 h rfl
      simp only [s,supportSingles,hb,ite_false,Finset.sum_insert h0,ite_true,He]
  have Hpartition : (∑ u ∈ supportMixed A D c d, R u) + (∑ u ∈ p, R u) = ∑ u ∈ A, R u := by
    simp only [supportMixed,p,supportPairs,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    by_cases ha : c u ≠ 0 ∨ d u ≠ 0
    · by_cases hb : u ∉ D ∧ c u ≠ 0 ∧ d u ≠ 0 <;> simp [ha,hb]
    · push Not at ha
      simp [R,localPairEval,ha.1,ha.2]
  rw [Fintype.sum_sum_type]
  change (∑ i : ↥s, supportWeight (.inl i) *
      supportMatrix (A:=A) (D:=D) c d v b a e (.inl i) j) +
    (∑ i : ↥p × Bool, supportWeight (b:=b) (.inr i) *
      supportMatrix (A:=A) (D:=D) c d v b a e (.inr i) j) = _
  rw [Hs,Hp,Hborder,add_assoc,Hpartition]

lemma supportWeight_ne_zero {A D : Finset F} {c d : F→F} {b : F} (hz : 0 ∉ A)
    (h : b ≠ 0 ∨ ∃ u ∈ A, c u ≠ 0 ∨ d u ≠ 0) :
    supportWeight (A:=A) (D:=D) (c:=c) (d:=d) (b:=b) ≠ 0 := by
  intro hw
  have Hw (i : RegRows (supportSingles A D c d b) (supportPairs A D c d)) :
      supportWeight i = 0 := congrFun hw i
  rcases h with hb | ⟨u,hu,hact⟩
  · have hmem : 0 ∈ supportSingles A D c d b := by simp [supportSingles,hb]
    exact hb (by simpa [supportWeight] using Hw (.inl ⟨0,hmem⟩))
  · have h0 : u ≠ 0 := fun h => hz (h ▸ hu)
    by_cases hp : u ∉ D ∧ c u ≠ 0 ∧ d u ≠ 0
    · have hmem : u ∈ supportPairs A D c d := Finset.mem_filter.mpr ⟨hu,hp⟩
      exact hp.2.1 (by simpa [supportWeight] using Hw (.inr (⟨u,hmem⟩,false)))
    · have hmem : u ∈ supportMixed A D c d := Finset.mem_filter.mpr ⟨hu,hact,hp⟩
      have hmem' : u ∈ supportSingles A D c d b := by
        by_cases hb : b=0 <;> simp [supportSingles,hb,hmem]
      exact (one_ne_zero : (1:F) ≠ 0) (by simpa [supportWeight,h0] using Hw (.inl ⟨u,hmem'⟩))

#print axioms supportMatrix_sum
#print axioms supportWeight_ne_zero
end Vienna35.LongOddMother


namespace Vienna35.LongOddMother
open BigOperators
variable {F : Type*} [Field F] [DecidableEq F] [Finite F]

noncomputable def wordKernel (v : F) (j : Option F) : F :=
  j.elim 1 (fun y => (v-y)⁻¹)

noncomputable def signWord (A : Finset F) (c d v : F→F) (b a e : F) (j : Option F) : F :=
  b*wordKernel 0 j+∑ u ∈ A, localPairEval (c u) (d u) a e
    (wordKernel (v u) j) (wordKernel (-(v u)) j)

omit [DecidableEq F] [Finite F] in
lemma nonzero_anti_not_fixed (σ : F ≃+* F) (htwo : (2:F) ≠ 0)
    (v : F) (hv : v ≠ 0) (ha : σ v = -v) : σ v ≠ v := by
  intro h
  have H : (2:F)*v=0 := by rw [h] at ha; linear_combination ha
  exact hv ((mul_eq_zero.mp H).resolve_left htwo)

theorem signWord_zero_columns_bound (σ : F ≃+* F) (hinv : ∀ v, σ (σ v)=v)
    (htwo : (2:F) ≠ 0) (A D J : Finset F) (t : ℕ) (ht : t≤1)
    (hA : 0∉A) (hJ0 : 0∉J) (hJ : ∀ j ∈ J, σ j=j)
    (c d v : F→F) (b a e : F) (hab : a*σ a+e*σ e=0) (hdet : a^2-e^2≠0)
    (hv : ∀ u ∈ A, (v u)^2=u ∧ σ (v u)=-(v u))
    (hD : ∀ u ∈ D, σ (c u)=-(c u) ∧ σ (d u)=d u)
    (hact : b ≠ 0 ∨ ∃ u ∈ A, c u ≠ 0 ∨ d u ≠ 0)
    (hzero : ∀ j ∈ J, signWord A c d v b a e (some j)=0)
    (hborder : 0<t → signWord A c d v b a e none=0) :
    J.card+t < (supportSingles A D c d b).card+2*(supportPairs A D c d).card := by
  by_contra hn
  have hle := Nat.le_of_not_gt hn
  let s := supportSingles A D c d b
  let p := supportPairs A D c d
  obtain ⟨S,hS,f,hf,hcard⟩ := choose_poles_and_border J t (s.card+2*p.card) ht hle
  have hsz : 0 < S.card+f := by rw [hcard]; exact support_register_pos A D c d b hact
  have hvis (u : F) (hu : u ∈ A) : (v u)^2=u ∧ σ (v u)=-(v u) ∧
      v u≠0 ∧ v u∉S ∧ -(v u)∉S := by
    obtain ⟨h1,h2⟩ := hv u hu
    have hnv : v u ≠ 0 := by
      intro hh
      have hh' : (0:F) = u := by simpa [hh] using h1
      exact hA (hh'.symm ▸ hu)
    have hP : v u∉S := fun hh => nonzero_anti_not_fixed σ htwo (v u) hnv h2 (hJ _ (hS hh))
    have hM : -(v u)∉S := by
      intro hh
      have HH := hJ _ (hS hh)
      simp only [map_neg, h2, neg_neg] at HH
      exact nonzero_anti_not_fixed σ htwo (v u) hnv h2 (h2.trans HH.symm)
    exact ⟨h1,h2,hnv,hP,hM⟩
  apply (supportWeight_ne_zero (A:=A) (D:=D) hA hact)
  have hs (i : ↥s) (hi : i.val≠0) : i.val ∈ supportMixed A D c d := by
    have H := i.property
    by_cases hb : b=0 <;> simpa [s,supportSingles,hb,hi] using H
  have hp (i : ↥p) : i.val∈A := (Finset.mem_filter.mp i.property).1
  refine regMatrix_row_independent σ hinv htwo S s p f (hf.trans ht)
    (fun u hu => hJ u (hS hu)) (fun h => hJ0 (hS h))
    (supportSingles_disjoint A D c d b hA) hcard hsz
    (fun i => v i.val) (fun i => c i.val*a-d i.val*e)
    (fun i => d i.val*a-c i.val*e) (fun i => v i.val) (fun _ => a) (fun _ => e)
    ?_ ?_ _ ?_
  · intro i hi
    have hm := hs i hi
    obtain ⟨h1,h2,_,h4,h5⟩ := hvis i.val (Finset.mem_filter.mp hm).1
    obtain ⟨ha,hb⟩ := supportMixed_admissible σ A D c d a e hab hdet hD i.val hm
    exact ⟨h1,h2,h4,h5,ha,hb⟩
  · intro i
    obtain ⟨h1,h2,h3,h4,h5⟩ := hvis i.val (hp i)
    exact ⟨h1,h2,h3,h4,h5,hdet⟩
  · intro j
    change (∑ i, supportWeight i * supportMatrix c d v b a e i j)=0
    rw [supportMatrix_sum c d v b a e hA]
    cases j with
    | inl j => exact hzero j.val (hS j.property)
    | inr j => exact hborder (lt_of_lt_of_le (Nat.zero_le _ |>.trans_lt j.isLt) hf)

theorem signWord_distance (σ : F ≃+* F) (hinv : ∀ v, σ (σ v)=v)
    (htwo : (2:F) ≠ 0) (A D J : Finset F) (t h q : ℕ) (ht : t≤1)
    (hDSub : D ⊆ A) (hA : 0∉A) (hJ0 : 0∉J) (hJ : ∀ j ∈ J, σ j=j)
    (hcq : J.card+t+h=q) (hDq : D.card ≤ q)
    (c d v : F→F) (b a e : F) (hab : a*σ a+e*σ e=0) (hdet : a^2-e^2≠0)
    (hv : ∀ u ∈ A, (v u)^2=u ∧ σ (v u)=-(v u))
    (hD : ∀ u ∈ D, σ (c u)=-(c u) ∧ σ (d u)=d u)
    (hact : b ≠ 0 ∨ ∃ u ∈ A, c u ≠ 0 ∨ d u ≠ 0)
    (hzero : ∀ j ∈ J, signWord A c d v b a e (some j)=0)
    (hborder : 0<t → signWord A c d v b a e none=0) :
    q-D.card < (if b=0 then 0 else 1) + ((A \ D).filter (fun u => c u ≠ 0)).card +
        ((A \ D).filter (fun u => d u ≠ 0)).card+h := by
  have H := signWord_zero_columns_bound σ hinv htwo A D J t ht hA hJ0 hJ
    c d v b a e hab hdet hv hD hact hzero hborder
  have H' := support_register_card A D c d b hDSub hA
  omega

#print axioms signWord_distance
end Vienna35.LongOddMother


namespace Vienna35.LongOddMother

variable {F : Type*} [Field F] [DecidableEq F]

def squareCode (θ x : F) : F := (θ*x)^2

noncomputable def signChartKeys (B : Finset F) (θ : F) : Finset F := B.image (squareCode θ)

omit [DecidableEq F] in
lemma squareCode_sign (θ : F) (hθ : θ ≠ 0) (x y : F)
    (h : squareCode θ x = squareCode θ y) : x=y ∨ x=-y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact Or.inl (mul_left_cancel₀ hθ h)
  · right
    apply mul_left_cancel₀ hθ
    simpa only [mul_neg] using h

noncomputable def signChartRep (B D : Finset F) (θ u : F) : F := by
  classical
  exact if h : ∃ x ∈ D, squareCode θ x=u then Classical.choose h else
    if h : ∃ x ∈ B, squareCode θ x=u then Classical.choose h else 0

lemma signChartRep_spec (B D : Finset F) (θ u : F)
    (hD : D ⊆ B) (hu : u ∈ signChartKeys B θ) :
    signChartRep B D θ u ∈ B ∧ squareCode θ (signChartRep B D θ u)=u := by
  classical
  unfold signChartRep
  by_cases h : ∃ x ∈ D, squareCode θ x=u
  · simpa only [dite_eq_left h] using ⟨hD (Classical.choose_spec h).1,(Classical.choose_spec h).2⟩
  · have hh := Finset.mem_image.mp hu
    simpa only [dite_eq_right h,dite_eq_left hh] using Classical.choose_spec hh

lemma signChartRep_measured (B D : Finset F) (θ x : F) (hθ : θ≠0)
    (hD : ∀ y ∈ D, -y∉D) (hx : x∈D) :
    signChartRep B D θ (squareCode θ x)=x := by
  classical
  have h : ∃ y ∈ D, squareCode θ y=squareCode θ x := ⟨x,hx,rfl⟩
  unfold signChartRep
  rw [dite_eq_left h]
  obtain ⟨ha,hb⟩ := Classical.choose_spec h
  rcases squareCode_sign θ hθ _ _ hb with hh | hh
  · exact hh
  · exact False.elim (hD x hx (hh ▸ ha))

omit [DecidableEq F] in
lemma squareCode_ne_zero (θ x : F) (hθ : θ ≠ 0) (hx : x ≠ 0) : squareCode θ x ≠ 0 :=
  pow_ne_zero _ (mul_ne_zero hθ hx)

noncomputable def signChartEquiv (B D : Finset F) (θ : F) (hθ : θ≠0) (htwo : (2:F)≠0)
    (hD : D ⊆ B) (hB0 : 0∉B) (hneg : ∀ x ∈ B, -x∈B) :
    ((↑(signChartKeys B θ) : Type _) × Bool) ≃ (↑B : Type _) := by
  let R (u : (↑(signChartKeys B θ) : Type _)) := signChartRep B D θ u.val
  have hr (u : (↑(signChartKeys B θ) : Type _)) : R u ∈ B ∧ squareCode θ (R u)=u.val :=
    signChartRep_spec B D θ _ hD u.property
  let m (p : ((↑(signChartKeys B θ) : Type _) × Bool)) : (↑B : Type _) :=
    if p.2 then ⟨-(R p.1),hneg _ (hr p.1).1⟩ else ⟨R p.1,(hr p.1).1⟩
  have hm (p : ((↑(signChartKeys B θ) : Type _) × Bool)) : squareCode θ (m p).val=p.1.val := by
    obtain ⟨u,k⟩ := p
    have H : (θ*R u)^2 = u.val := (hr u).2
    cases k <;> simp [m,squareCode,H]
  refine Equiv.ofBijective m ⟨?_,?_⟩
  · intro ⟨u,k⟩ ⟨w,l⟩ h
    have hu : u=w := by
      apply Subtype.ext
      exact (hm (u,k)).symm.trans ((congrArg (fun z : (↑B : Type _) => squareCode θ z.val) h).trans (hm (w,l)))
    subst w
    have hR0 : R u ≠ 0 := fun hz => hB0 (hz ▸ (hr u).1)
    have hv : R u ≠ -(R u) := by
      intro hz
      have hh : (2:F)*R u=0 := by linear_combination hz
      exact hR0 ((mul_eq_zero.mp hh).resolve_left htwo)
    cases k <;> cases l <;> first | rfl | exact False.elim (hv (congrArg Subtype.val h)) |
      exact False.elim (hv (congrArg Subtype.val h).symm)
  · intro x
    let u : (↑(signChartKeys B θ) : Type _) :=
      ⟨squareCode θ x.val,Finset.mem_image.mpr ⟨x.val,x.property,rfl⟩⟩
    have hxu : squareCode θ x.val = squareCode θ (R u) := (hr u).2.symm
    rcases squareCode_sign θ hθ _ _ hxu with he | he
    · exact ⟨(u,false),Subtype.ext he.symm⟩
    · exact ⟨(u,true),Subtype.ext he.symm⟩

lemma signChartEquiv_false (B D : Finset F) (θ : F) (hθ : θ≠0) (htwo : (2:F)≠0)
    (hD : D ⊆ B) (hB0 : 0∉B) (hneg : ∀ x ∈ B, -x∈B)
    (u : (↑(signChartKeys B θ) : Type _)) :
    (signChartEquiv B D θ hθ htwo hD hB0 hneg (u,false)).val = signChartRep B D θ u.val :=
  rfl

lemma signChartEquiv_true (B D : Finset F) (θ : F) (hθ : θ≠0) (htwo : (2:F)≠0)
    (hD : D ⊆ B) (hB0 : 0∉B) (hneg : ∀ x ∈ B, -x∈B)
    (u : (↑(signChartKeys B θ) : Type _)) :
    (signChartEquiv B D θ hθ htwo hD hB0 hneg (u,true)).val = -(signChartRep B D θ u.val) :=
  rfl

lemma signChart_measured_card (D : Finset F) (θ : F) (hθ : θ≠0)
    (hD : ∀ x ∈ D, -x∉D) : (signChartKeys D θ).card=D.card := by
  unfold signChartKeys
  apply Finset.card_image_of_injOn
  intro x hx y hy h
  rcases squareCode_sign θ hθ x y h with hh | hh
  · exact hh
  · exact False.elim (hD y hy (hh ▸ hx))

#print axioms signChartEquiv
#print axioms signChart_measured_card

end Vienna35.LongOddMother


namespace Vienna35.LongOddMother

variable {F : Type*} [Field F]

noncomputable def etaPlus (θ τ : F) := (θ+τ)/(2*θ)
noncomputable def etaMinus (θ τ : F) := (τ-θ)/(2*θ)

lemma eta_diff (θ τ : F) (htwo : (2:F) ≠ 0) (hθ : θ ≠ 0) :
    etaPlus θ τ-etaMinus θ τ = 1 := by
  unfold etaPlus etaMinus
  field_simp
  ring

lemma eta_det (θ τ : F) (htwo : (2:F) ≠ 0) (hθ : θ ≠ 0) :
    (etaPlus θ τ)^2-(etaMinus θ τ)^2 = τ/θ := by
  unfold etaPlus etaMinus
  field_simp
  ring

lemma eta_norm_cancel (σ : F ≃+* F) (θ τ : F)
    (htwo : (2:F) ≠ 0) (hθ : θ ≠ 0) (hθc : σ θ = -θ)
    (ht : τ*σ τ = θ^2) :
    etaPlus θ τ * σ (etaPlus θ τ) + etaMinus θ τ * σ (etaMinus θ τ) = 0 := by
  unfold etaPlus etaMinus
  simp only [map_add, map_sub, map_mul, map_ofNat, map_div₀, hθc]
  field_simp
  linear_combination -2 * ht

lemma compressed_row_ne_zero (c d a b : F) (hdet : a^2-b^2 ≠ 0) (hcd : c ≠ 0 ∨ d ≠ 0) :
    c*a-d*b ≠ 0 ∨ d*a-c*b ≠ 0 := by
  by_contra h
  push Not at h
  have hc : (a^2-b^2)*c = 0 := by linear_combination a*h.1+b*h.2
  have hd : (a^2-b^2)*d = 0 := by linear_combination a*h.2+b*h.1
  rcases hcd with hc' | hd'
  · exact hc' ((mul_eq_zero.mp hc).resolve_left hdet)
  · exact hd' ((mul_eq_zero.mp hd).resolve_left hdet)

noncomputable def kernel (v : F) : Option F → F
  | none => -1
  | some y => (v-y)⁻¹

noncomputable def parentEntry (θ τ b : F) : Option F → Option F → F
  | none, none => -(b^2/2)
  | none, some _ => b
  | some _, none => b
  | some x, some y => 2*y*(y+τ*x)/(θ^2*x^2-y^2)

noncomputable def rowKernel (θ τ : F) : Option F → Option F → F
  | none, y => kernel 0 y
  | some x, y => etaPlus θ τ * kernel (θ*x) y - etaMinus θ τ * kernel (-(θ*x)) y

noncomputable def rowScale (b : F) : Option F → F
  | none => -b/2
  | some _ => 1
noncomputable def colScale (b : F) : Option F → F
  | none => -b
  | some y => 2*y

lemma bulk_partial_frac (θ τ x y : F) (htwo : (2:F) ≠ 0) (hθ : θ ≠ 0)
    (hp : θ*x-y ≠ 0) (hm : -(θ*x)-y ≠ 0) :
    2*y*(y+τ*x)/(θ^2*x^2-y^2) =
      (etaPlus θ τ*(θ*x-y)⁻¹ - etaMinus θ τ*(-(θ*x)-y)⁻¹)*(2*y) := by
  let A := θ*x-y
  let B := -(θ*x)-y
  have hprod : θ^2*x^2-y^2 = -(A*B) := by dsimp [A,B]; ring
  have hden : θ^2*x^2-y^2 ≠ 0 := by rw [hprod]; exact neg_ne_zero.mpr (mul_ne_zero hp hm)
  apply (div_eq_iff hden).2
  rw [hprod]
  change _ = (etaPlus θ τ*A⁻¹ - etaMinus θ τ*B⁻¹)*(2*y) * -(A*B)
  have hA : A⁻¹ * -(A*B) = -B := by
    rw [mul_neg, ← mul_assoc, inv_mul_cancel₀ hp, one_mul]
  have hB : B⁻¹ * -(A*B) = -A := by
    rw [mul_comm A B, mul_neg, ← mul_assoc, inv_mul_cancel₀ hm, one_mul]
  rw [show (etaPlus θ τ*A⁻¹ - etaMinus θ τ*B⁻¹)*(2*y) * -(A*B) =
      (etaPlus θ τ*(A⁻¹ * -(A*B)) - etaMinus θ τ*(B⁻¹ * -(A*B)))*(2*y) by ring,
    hA,hB]
  dsimp [A,B]
  unfold etaPlus etaMinus
  field_simp
  ring

lemma parent_balanced_factor (θ τ b : F) (x y : Option F)
    (htwo : (2:F) ≠ 0) (hθ : θ ≠ 0)
    (hy : ∀ t, y=some t → t ≠ 0)
    (hp : ∀ s t, x=some s → y=some t → θ*s-t ≠ 0)
    (hm : ∀ s t, x=some s → y=some t → -(θ*s)-t ≠ 0) :
    parentEntry θ τ b x y = rowScale b x * rowKernel θ τ x y * colScale b y := by
  cases x with
  | none =>
    cases y with
    | none => unfold parentEntry rowScale rowKernel kernel colScale; ring
    | some y =>
      have hy' := hy y rfl
      unfold parentEntry rowScale rowKernel kernel colScale
      simp only [zero_sub]
      field_simp
  | some x =>
    cases y with
    | none =>
      unfold parentEntry rowScale rowKernel kernel colScale
      simp only [one_mul]
      have H := eta_diff θ τ htwo hθ
      linear_combination -b*H
    | some y =>
      simpa only [parentEntry, rowScale, rowKernel, kernel, colScale, one_mul] using
        bulk_partial_frac θ τ x y htwo hθ (hp x y rfl rfl) (hm x y rfl rfl)

#print axioms eta_norm_cancel
#print axioms compressed_row_ne_zero
#print axioms parent_balanced_factor
end Vienna35.LongOddMother


namespace Vienna35.LongOddMother
open BigOperators
variable {F : Type*} [Field F] [DecidableEq F] [Finite F]

noncomputable def chartCoeff (B D : Finset F) (θ : F) (hθ : θ ≠ 0) (htwo : (2:F)≠0)
    (hD : D⊆B) (hB : 0∉B) (hn : ∀ x ∈ B, -x∈B)
    (u : Option (↑B : Type _) → F) (ε : Bool) (z : F) : F :=
  if h : z ∈ signChartKeys B θ then u (some (signChartEquiv B D θ hθ htwo hD hB hn (⟨z,h⟩,ε))) else 0

omit [Finite F] in
lemma chartCoeff_measured (B D : Finset F) (θ : F) (hθ : θ ≠ 0) (htwo : (2:F)≠0)
    (hD : D⊆B) (hB : 0∉B) (hn : ∀ x ∈ B, -x∈B)
    (hd : ∀ x∈D, -x∉D)
    (u : Option (↑B : Type _) → F) (x : F) (hx : x∈D) :
    chartCoeff B D θ hθ htwo hD hB hn u false (squareCode θ x) = u (some ⟨x,hD hx⟩) ∧
    chartCoeff B D θ hθ htwo hD hB hn u true (squareCode θ x) = u (some ⟨-x,hn x (hD hx)⟩) := by
  have hu : squareCode θ x ∈ signChartKeys B θ := Finset.mem_image.mpr ⟨x,hD hx,rfl⟩
  unfold chartCoeff
  rw [dite_eq_left hu,dite_eq_left hu]
  constructor
  · congr 2
    apply Subtype.ext
    exact (signChartEquiv_false B D θ hθ htwo hD hB hn ⟨_,hu⟩).trans
      (signChartRep_measured B D θ x hθ hd hx)
  · congr 2
    apply Subtype.ext
    rw [signChartEquiv_true,signChartRep_measured B D θ x hθ hd hx]

noncomputable def chartParentWord (B : Finset F) (θ τ b : F)
    (u : Option (↑B : Type _) → F) (y : Option F) : F :=
  ∑ i, u i * parentEntry θ τ b (i.map Subtype.val) y

noncomputable def wordScale (b : F) : Option F → F
  | none => b
  | some y => 2*y

omit [DecidableEq F] [Finite F] in
lemma parentEntry_wordKernel (θ τ b : F) (htwo : (2:F) ≠ 0) (hθ : θ≠0)
    (B : Finset F) (hB : 0∉B) (x : Option (↑B : Type _)) (y : Option F)
    (hy : ∀ z, y=some z → z∈B)
    (hnopole : ∀ (x y : F), x∈B → y∈B → θ*x-y≠0 ∧ -(θ*x)-y≠0) :
    parentEntry θ τ b (x.map Subtype.val) y =
      (match x with
      | none => (-b/2)*wordKernel 0 y
      | some i => etaPlus θ τ * wordKernel (θ*i.val) y -
        etaMinus θ τ * wordKernel (-(θ*i.val)) y)*wordScale b y := by
  have hy0 : ∀ z, y=some z → z≠0 := fun z hz h => hB (h ▸ hy z hz)
  have HP : ∀ s z, x.map Subtype.val=some s → y=some z → θ*s-z ≠ 0 := by
    intro s z hs hz
    have hm : s ∈ B := by
      cases x with
      | none => simp at hs
      | some x =>
        have hh : x.val = s := Option.some.inj hs
        exact hh ▸ x.property
    exact (hnopole s z hm (hy z hz)).1
  have HM : ∀ s z, x.map Subtype.val=some s → y=some z → -(θ*s)-z ≠ 0 := by
    intro s z hs hz
    have hm : s ∈ B := by
      cases x with
      | none => simp at hs
      | some x =>
        have hh : x.val = s := Option.some.inj hs
        exact hh ▸ x.property
    exact (hnopole s z hm (hy z hz)).2
  have H := parent_balanced_factor θ τ b (x.map Subtype.val) y htwo hθ hy0 HP HM
  cases x <;> cases y <;>
    simp only [Option.map_none,Option.map_some,rowScale,rowKernel,colScale,kernel,
      wordKernel,wordScale,Option.elim,one_mul,mul_neg,mul_one] at H ⊢ <;>
      rw [H] <;> ring


omit [Finite F] in
lemma chartParentWord_eq_signWord (σ : F ≃+* F) (B D : Finset F) (θ τ b : F)
    (hθ : θ ≠ 0) (htwo : (2:F)≠0) (hθa : σ θ = -θ)
    (hD : D⊆B) (hB : 0∉B) (hn : ∀ x ∈ B, -x∈B) (hfix : ∀ x ∈ B, σ x=x)
    (u : Option (↑B : Type _) → F) (y : Option F) (hy : ∀ z, y=some z → z∈B) :
    chartParentWord B θ τ b u y =
    signWord (signChartKeys B θ)
      (chartCoeff B D θ hθ htwo hD hB hn u false)
      (chartCoeff B D θ hθ htwo hD hB hn u true)
      (fun z => θ*signChartRep B D θ z) ((-b/2)*u none) (etaPlus θ τ) (etaMinus θ τ) y *
      wordScale b y := by
  have hnopole (x z : F) (hx : x∈B) (hz : z∈B) :
      θ*x-z≠0 ∧ -(θ*x)-z≠0 := by
    have hx' : x≠0 := fun h => hB (h ▸ hx)
    have h1 : σ (θ*x)=-(θ*x) := by rw [map_mul,hθa,hfix x hx,neg_mul]
    have h2 : σ (-(θ*x))= -(-(θ*x)) := by rw [map_neg,h1]
    have h3 : θ*x≠0 := mul_ne_zero hθ hx'
    constructor
    · intro h
      have he := sub_eq_zero.mp h
      exact nonzero_anti_not_fixed σ htwo (θ*x) h3 h1 (he.symm ▸ hfix z hz)
    · intro h
      have he := sub_eq_zero.mp h
      exact nonzero_anti_not_fixed σ htwo (-(θ*x)) (neg_ne_zero.mpr h3) h2 (he.symm ▸ hfix z hz)
  let A := signChartKeys B θ
  let X := signChartEquiv B D θ hθ htwo hD hB hn
  let T (i : (↑B : Type _)) := u (some i) *
    (etaPlus θ τ * wordKernel (θ*i.val) y-etaMinus θ τ*wordKernel (-(θ*i.val)) y)
  have Hsum : (∑ i : (↑B : Type _), T i) =
      ∑ z ∈ A, localPairEval
      (chartCoeff B D θ hθ htwo hD hB hn u false z)
      (chartCoeff B D θ hθ htwo hD hB hn u true z)
      (etaPlus θ τ) (etaMinus θ τ)
      (wordKernel (θ*signChartRep B D θ z) y)
      (wordKernel (-(θ*signChartRep B D θ z)) y) := by
    rw [← Equiv.sum_comp X T, Fintype.sum_prod_type, ← Finset.sum_attach A]
    apply Finset.sum_congr rfl
    intro z hz
    have h := z.property
    unfold chartCoeff
    simp only [Fintype.sum_bool,dite_eq_left h,T,X,signChartEquiv_false,signChartEquiv_true,
      mul_neg,neg_neg,localPairEval]
    ring
  rw [chartParentWord,Fintype.sum_option,signWord,add_mul]
  rw [parentEntry_wordKernel θ τ b htwo hθ B hB none y hy hnopole]
  have H : (∑ i : (↑B : Type _), u (some i)*parentEntry θ τ b
      ((some i).map Subtype.val) y) = (∑ i, T i)*wordScale b y := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [parentEntry_wordKernel θ τ b htwo hθ B hB (some i) y hy hnopole]
    simp only [T,mul_assoc]
  rw [H,Hsum]
  ring

#print axioms chartParentWord_eq_signWord


def keepChart (D : Finset F) {B : Finset F} (i : Option (↑B : Type _)) : Prop :=
  match i with
  | none => True
  | some x => x.val ∉ D ∧ -(x.val) ∉ D

instance keepChartDecidable (D : Finset F) {B : Finset F} (i : Option (↑B : Type _)) :
    Decidable (keepChart D i) := by
  cases i <;> unfold keepChart <;> infer_instance

omit [Finite F] in
lemma squareCode_mem_signed (D : Finset F) (θ x : F) (hθ : θ ≠ 0) :
    squareCode θ x ∈ signChartKeys D θ ↔ x ∈ D ∨ -x ∈ D := by
  constructor
  · intro h
    obtain ⟨y,hy,hy'⟩ := Finset.mem_image.mp h
    rcases squareCode_sign θ hθ x y hy'.symm with hh | hh
    · exact Or.inl (hh.symm ▸ hy)
    · right
      have he : -x=y := by rw [hh, neg_neg]
      exact he.symm ▸ hy
  · rintro (hx | hx)
    · exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
    · exact Finset.mem_image.mpr ⟨-x,hx,by simp [squareCode]⟩

omit [Finite F] in
lemma chart_left_count (B D : Finset F) (θ b : F) (hθ : θ ≠ 0) (htwo : (2:F)≠0)
    (hD : D⊆B) (hB : 0∉B) (hn : ∀ x ∈ B, -x∈B) (hb : b≠0)
    (u : Option (↑B : Type _) → F) :
    (if (-b/2)*u none=0 then 0 else 1) +
      (((signChartKeys B θ) \ (signChartKeys D θ)).filter
        (fun z => chartCoeff B D θ hθ htwo hD hB hn u false z ≠ 0)).card +
      (((signChartKeys B θ) \ (signChartKeys D θ)).filter
        (fun z => chartCoeff B D θ hθ htwo hD hB hn u true z ≠ 0)).card =
    (Finset.univ.filter (fun i : Option (↑B : Type _) => keepChart D i ∧ u i≠0)).card := by
  classical
  let A := signChartKeys B θ
  let C := signChartKeys D θ
  let X := signChartEquiv B D θ hθ htwo hD hB hn
  let T (i : (↑B : Type _)) : ℕ := if keepChart D (some i) ∧ u (some i)≠0 then 1 else 0
  have hD0 : -b/2≠0 := div_ne_zero (neg_ne_zero.mpr hb) htwo
  have H0 : (if (-b/2)*u none=0 then 0 else 1) =
      (if keepChart D (none : Option (↑B : Type _)) ∧ u none≠0 then 1 else 0) := by
    by_cases h : u none=0 <;> simp [keepChart,h,hD0]
  have hC (z : (↑A : Type _)) (ε : Bool) :
      keepChart D (some (X (z,ε))) ↔ z.val ∉ C := by
    have hz := (signChartRep_spec B D θ z.val hD z.property).2
    have H := (squareCode_mem_signed D θ (signChartRep B D θ z.val) hθ)
    rw [hz] at H
    cases ε
    · simpa only [X,keepChart,signChartEquiv_false,C,not_or] using not_congr H.symm
    · simpa only [X,keepChart,signChartEquiv_true,neg_neg,C,not_or,and_comm] using not_congr H.symm
  have hsum : (∑ i : (↑B : Type _), T i) =
    (((signChartKeys B θ) \ (signChartKeys D θ)).filter
      (fun z => chartCoeff B D θ hθ htwo hD hB hn u false z ≠ 0)).card +
    (((signChartKeys B θ) \ (signChartKeys D θ)).filter
      (fun z => chartCoeff B D θ hθ htwo hD hB hn u true z ≠ 0)).card := by
    rw [← Equiv.sum_comp X T, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, T, hC, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    all_goals
      rw [Finset.card_filter]
      rw [show A \ C = A.filter (fun z => z∉C) by ext; simp [Finset.mem_sdiff]]
      simp only [Finset.sum_filter]
      rw [← Finset.sum_attach A]
      apply Finset.sum_congr rfl
      intro z hz
      have hh : z.val ∈ signChartKeys B θ := z.property
      by_cases h : z.val∈C <;> simp [h,chartCoeff,hh,X]
  conv_rhs => rw [Finset.card_filter,Fintype.sum_option]
  rw [H0, show (∑ i : (↑B : Type _), (if
     keepChart D (some i) ∧ u (some i)≠0 then 1 else 0)) = ∑ i, T i from rfl,hsum]
  omega

#print axioms chart_left_count


theorem optionParent_distance (σ : F ≃+* F) (hinv : ∀ v, σ (σ v)=v)
    (B D : Finset F) (θ τ b : F) (hθ : θ ≠ 0) (hτ : τ≠0) (hb : b≠0)
    (htwo : (2:F)≠0) (hθa : σ θ = -θ) (hτn : τ*σ τ = θ^2)
    (hD : D⊆B) (hB : 0∉B) (hn : ∀ x ∈ B, -x∈B) (hfix : ∀ x ∈ B, σ x=x)
    (hd : ∀ x∈D, -x∉D) (u : Option (↑B : Type _) → F) (hu : u≠0)
    (hdelP : ∀ x (hx : x∈D), σ (u (some ⟨x,hD hx⟩)) = -u (some ⟨x,hD hx⟩))
    (hdelM : ∀ x (hx : x∈D), σ (u (some ⟨-x,hn x (hD hx)⟩)) = u (some ⟨-x,hn x (hD hx)⟩)) :
    B.card+1-D.card <
      (Finset.univ.filter (fun i : Option (↑B : Type _) => keepChart D i ∧ u i≠0)).card +
      (Finset.univ.filter (fun i : Option (↑B : Type _) =>
        chartParentWord B θ τ b u (i.map Subtype.val) ≠ 0)).card := by
  let A := signChartKeys B θ
  let M := signChartKeys D θ
  let X := signChartEquiv B D θ hθ htwo hD hB hn
  let c := chartCoeff B D θ hθ htwo hD hB hn u false
  let d := chartCoeff B D θ hθ htwo hD hB hn u true
  let v (z : F) := θ*signChartRep B D θ z
  let w := (-b/2)*u none
  let a := etaPlus θ τ
  let e := etaMinus θ τ
  let out (y : Option (↑B : Type _)) := chartParentWord B θ τ b u (y.map Subtype.val)
  let Z : Finset (↑B : Type _) := Finset.univ.filter (fun z => out (some z)=0)
  let J := Z.image Subtype.val
  let t : ℕ := if out none=0 then 1 else 0
  let h := (Finset.univ.filter (fun z => out z ≠ 0)).card
  have hDJ : M⊆A := Finset.image_subset_image hD
  have hA0 : 0∉A := by
    intro h
    obtain ⟨x,hx,hx'⟩ := Finset.mem_image.mp h
    exact squareCode_ne_zero θ x hθ (fun hx0 => hB (hx0 ▸ hx)) hx'
  have hJB (j : F) (hj : j ∈ J) : j∈B := by
    obtain ⟨x,hx,hx'⟩ := Finset.mem_image.mp hj
    exact hx' ▸ x.property
  have hact : w ≠ 0 ∨ ∃ z ∈ A, c z≠0 ∨ d z≠0 := by
    by_contra H
    push Not at H
    apply hu
    funext y
    cases y with
    | none =>
      exact (mul_eq_zero.mp H.1).resolve_left (div_ne_zero (neg_ne_zero.mpr hb) htwo)
    | some y =>
      obtain ⟨⟨z,k⟩,hy⟩ := X.surjective y
      rw [← hy]
      cases k
      · have hh := (H.2 z.val z.property).1
        simpa only [c,chartCoeff,dite_eq_left z.property,X,Pi.zero_apply] using hh
      · have hh := (H.2 z.val z.property).2
        simpa only [d,chartCoeff,dite_eq_left z.property,X,Pi.zero_apply] using hh
  have hv (z : F) (hz : z ∈ A) : (v z)^2=z ∧ σ (v z)=-(v z) := by
    have H := signChartRep_spec B D θ z hD hz
    exact ⟨H.2,by simp only [v,map_mul,hθa,hfix _ H.1,neg_mul]⟩
  have hmeas (z : F) (hz : z ∈ M) : σ (c z)=-(c z) ∧ σ (d z)=d z := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨H1,H2⟩ := chartCoeff_measured B D θ hθ htwo hD hB hn hd u x hx
    exact ⟨by simpa only [c,H1] using hdelP x hx,by simpa only [d,H2] using hdelM x hx⟩
  have hJzero (j : F) (hj : j∈J) : signWord A c d v w a e (some j)=0 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
    have H0 : chartParentWord B θ τ b u (some x.val)=0 := (Finset.mem_filter.mp hx).2
    rw [chartParentWord_eq_signWord σ B D θ τ b hθ htwo hθa hD hB hn hfix u (some x.val)
      (fun z hz => Option.some.inj hz ▸ x.property)] at H0
    exact (mul_eq_zero.mp H0).resolve_right
      (mul_ne_zero htwo (fun hh => hB (hh ▸ x.property)))
  have ht : t≤1 := by unfold t; split <;> decide
  have hJborder (ht0 : 0<t) : signWord A c d v w a e none=0 := by
    have H0 : chartParentWord B θ τ b u none=0 := by
      by_contra hn
      have Ht : t=0 := by simp [t,out,hn]
      omega
    rw [chartParentWord_eq_signWord σ B D θ τ b hθ htwo hθa hD hB hn hfix u none
      (by simp)] at H0
    exact (mul_eq_zero.mp H0).resolve_right hb
  have hsum : J.card+t+h=B.card+1 := by
    have hzc : J.card=Z.card := Finset.card_image_of_injective _ Subtype.val_injective
    have h0 : ((Finset.univ : Finset (↑B : Type _)).filter
        (fun z => out (some z)=0)).card +
        ((Finset.univ : Finset (↑B : Type _)).filter (fun z => out (some z)≠0)).card = B.card := by
      simpa using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (↑B : Type _))) (p := fun z => out (some z)=0)
    have hh : h = (if out none≠0 then 1 else 0) +
        ((Finset.univ : Finset (↑B : Type _)).filter (fun z => out (some z)≠0)).card := by
      unfold h
      rw [Finset.card_filter,Fintype.sum_option,← Finset.card_filter]
    have hc : t+(if out none≠0 then 1 else 0)=1 := by
      by_cases hz : out none=0 <;> simp [t,hz]
    rw [hzc,hh]
    change Z.card + t + _ = _
    change Z.card + _ = _ at h0
    omega
  have hm : M.card=D.card := signChart_measured_card D θ hθ hd
  have H := signWord_distance σ hinv htwo A M J t h (B.card+1) ht hDJ hA0
    (fun h => hB (hJB _ h)) (fun j hj => hfix j (hJB j hj)) hsum
    (by rw [hm]; have := Finset.card_le_card hD; omega)
    c d v w a e (eta_norm_cancel σ θ τ htwo hθ hθa hτn)
    (by dsimp [a,e]; rw [eta_det θ τ htwo hθ]; exact div_ne_zero hτ hθ)
    hv hmeas hact hJzero hJborder
  rw [hm] at H
  have Hleft := chart_left_count B D θ b hθ htwo hD hB hn hb u
  change _ + _ + _ = _ at Hleft
  rw [← Hleft]
  exact H

#print axioms optionParent_distance

end Vienna35.LongOddMother


namespace Vienna35.LongOddMother
open scoped BigOperators Matrix
variable (K : Type) [Field K] [Fintype K] [DecidableEq K]

theorem quadratic_distance (hodd : ringChar K ≠ 2) : QuadraticDistance K := by
  classical
  intro α hα P hP D hD u hu hdelP hdelM
  let E := OddParentQuadratic α
  let : DecidableEq E := Classical.decEq E
  let θ : E := oddParentTheta α
  let σ : E ≃+* E := parentFrob (K:=K)
  let B : Finset E := embeddedBaseUnits (K:=K)
  let L : Finset E := D.image (embeddedUnit (E:=E))
  let X : BorderedSite K ≃ Option (↑B : Type) := embeddedParentChart (K:=K) (E:=E)
  let U : Option (↑B : Type) → E := fun y => u (X.symm y)
  have hθsq : θ^2 = algebraMap K E α := oddParentTheta_square α
  have hα0 : α≠0 := by
    intro h
    exact hα.out ⟨0,by simp [h]⟩
  have hαE : algebraMap K E α ≠ 0 := fun h => hα0 ((algebraMap K E).injective (by simpa using h))
  have hθ0 : θ ≠ 0 := fun h => hαE (by simpa [h] using hθsq.symm)
  have hτ0 : P.τ ≠ 0 := by
    intro h
    exact hαE (by simpa [hP,h] using P.τ_norm.symm)
  have hb0 : P.b ≠ 0 := by
    intro h
    exact P.two_ne_zero (by simpa [h] using P.b_norm.symm)
  have hLB : L ⊆ B := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact embeddedUnit_mem y
  have hB0 : 0 ∉ B := fun h => embeddedBaseUnits_ne_zero (K:=K) (⟨0,h⟩ : ↥B) rfl
  have hBneg (x : E) (hx : x∈B) : -x∈B := (embeddedBaseNeg (K:=K) (⟨x,hx⟩ : ↥B)).property
  have hfix (x : E) (hx : x∈B) : σ x=x := embeddedBaseUnits_fixed (K:=K) (⟨x,hx⟩ : ↥B)
  have hLdis (x : E) (hx : x∈L) : -x∉L := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    rw [← embeddedUnit_neg]
    intro h
    have hh := (mem_embeddedUnit_image (E:=E) D (-y)).mp h
    exact (Finset.disjoint_left.mp hD) hh (Finset.mem_image.mpr ⟨y,hy,rfl⟩)
  have hU : U≠0 := by
    intro h
    apply hu
    funext i
    simpa only [U,Equiv.symm_apply_apply,Pi.zero_apply] using congrFun h (X i)
  have hUdelP (x : E) (hx : x∈L) : σ (U (some ⟨x,hLB hx⟩)) = -U (some ⟨x,hLB hx⟩) := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    have HH : (⟨embeddedUnit (E:=E) y,hLB hx⟩ : ↥B) = embeddedUnitChart y := rfl
    rw [HH]
    change σ (U (X (.inr y))) = -U (X (.inr y))
    simpa only [U,Equiv.symm_apply_apply] using hdelP y hy
  have hUdelM (x : E) (hx : x∈L) : σ (U (some ⟨-x,hBneg x (hLB hx)⟩)) = U (some ⟨-x,hBneg x (hLB hx)⟩) := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    have HH : (⟨-embeddedUnit (E:=E) y,hBneg _ (hLB hx)⟩ : ↥B) = embeddedUnitChart (-y) := by
      exact (embeddedUnitChart_neg (E:=E) y).symm
    rw [HH]
    change σ (U (X (.inr (-y)))) = U (X (.inr (-y)))
    simpa only [U,Equiv.symm_apply_apply] using hdelM y hy
  have H := optionParent_distance σ
    (parentFrob_involutive (oddParentQuadratic_finrank α))
    B L θ P.τ P.b hθ0 hτ0 hb0 P.two_ne_zero (oddParentTheta_frob α hodd)
    (P.τ_norm.trans ((congrArg (algebraMap K E) hP).trans hθsq.symm))
    hLB hB0 hBneg hfix hLdis U hU hUdelP hUdelM
  have hBcard : B.card+1 = Fintype.card K := by
    have HH := Fintype.card_congr X
    rw [card_borderedSites,Fintype.card_option,Fintype.card_coe] at HH
    omega
  have hLcard : L.card=D.card := Finset.card_image_of_injective D embeddedUnit_injective
  have hkeep (i : BorderedSite K) : keepChart L (X i) ↔
      i ∉ antipodalSites K D ∪ antipodalSites K (D.image Neg.neg) := by
    rcases i with a|i
    · change True ↔ (Sum.inl a : BorderedSite K) ∉
        antipodalSites K D ∪ antipodalSites K (D.image Neg.neg)
      simp [antipodalSites]
    · simp only [X,keepChart,L,Finset.mem_union,antipodalSites_mem,not_or]
      change (embeddedUnit (E:=E) i ∉ D.image (embeddedUnit (E:=E)) ∧
        -embeddedUnit (E:=E) i ∉ D.image (embeddedUnit (E:=E))) ↔ _
      simp only [← embeddedUnit_neg,mem_embeddedUnit_image]
      have HH : i ∈ D.image Neg.neg ↔ -i∈D := by
        constructor
        · intro h
          obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp h
          have h' : -i=j := by rw [← hji,neg_neg]
          exact h'.symm ▸ hj
        · intro h
          exact Finset.mem_image.mpr ⟨-i,h,neg_neg i⟩
      rw [HH]
  have hentries (i j : BorderedSite K) :
      parentEntry θ P.τ P.b ((X i).map Subtype.val) ((X j).map Subtype.val)=P.matrix i j := by
    rcases i with ⟨⟩|i <;> rcases j with ⟨⟩|j
    · change -(P.b^2/2) = -P.b / σ P.b
      have hn : σ P.b ≠ 0 := fun h => hb0 (σ.injective (by simpa using h))
      symm
      apply (div_eq_iff hn).mpr
      rw [show -(P.b^2/2)*σ P.b = -P.b * (P.b*σ P.b)/2 by ring, show P.b*σ P.b=2 from P.b_norm]
      exact (mul_div_cancel_right₀ _ P.two_ne_zero).symm
    · rfl
    · rfl
    · change 2 * algebraMap K E (j:K) * (algebraMap K E (j:K)+P.τ*algebraMap K E (i:K)) /
        (θ^2*(algebraMap K E (i:K))^2-(algebraMap K E (j:K))^2) = _
      rw [show θ^2 = algebraMap K E P.α from hθsq.trans (congrArg (algebraMap K E) hP.symm)]
      exact (exactBorderedParent_entry (algebraMap K E) σ (algebraMap K E P.α) P.τ P.b i j).symm
  have hwords (j : BorderedSite K) :
      chartParentWord B θ P.τ P.b U ((X j).map Subtype.val) = (u ᵥ* P.matrix) j := by
    unfold chartParentWord Matrix.vecMul dotProduct
    rw [← Equiv.sum_comp X]
    exact Finset.sum_congr rfl (fun i _ => by rw [show U (X i)=u i by simp [U],hentries])
  have hleft :
      (Finset.univ.filter (fun i : Option (↑B : Type) => keepChart L i ∧ U i≠0)).card =
      (Finset.univ.filter (fun i : BorderedSite K =>
        i ∉ (antipodalSites K D ∪ antipodalSites K (D.image Neg.neg)) ∧ u i ≠ 0)).card := by
    simp only [Finset.card_filter]
    rw [← Equiv.sum_comp X]
    exact Finset.sum_congr rfl (fun i _ => by simp only [hkeep,U,Equiv.symm_apply_apply])
  have hright :
    (Finset.univ.filter (fun i : Option (↑B : Type) =>
      chartParentWord B θ P.τ P.b U (i.map Subtype.val) ≠ 0)).card =
    (Finset.univ.filter (fun j : BorderedSite K => (u ᵥ* P.matrix) j ≠ 0)).card := by
    simp only [Finset.card_filter]
    rw [← Equiv.sum_comp X]
    exact Finset.sum_congr rfl (fun i _ => by rw [hwords])
  rw [hBcard,hLcard,hleft,hright] at H
  exact H

#print axioms quadratic_distance
end Vienna35.LongOddMother

