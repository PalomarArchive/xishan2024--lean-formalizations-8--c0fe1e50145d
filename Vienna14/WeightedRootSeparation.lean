module
public import Vienna14.PenaltyDetPolynomial
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
noncomputable section
namespace Vienna14
open scoped BigOperators

def weightedComplexSum {n : ℕ} (w : ℝ) (x : Fin n → ℂ) : ℂ :=
  ∑ i, (w:ℂ)^i.val * x i

theorem real_geometric_sum_mul (w : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, w^i) * (w-1) = w^n-1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ,add_mul,ih,pow_succ]
      ring

/-- Weighted base-w sums separate finite words whose symbols have norm at
most one and whose distinct symbols are δ-separated. -/
theorem weightedComplexSum_separates {n : ℕ} (w δ : ℝ) (hw : 1 < w)
    (hδ : 2 ≤ δ*(w-1)) (x y : Fin n → ℂ)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (hsep : ∀ i, x i ≠ y i → δ ≤ ‖x i-y i‖)
    (he : weightedComplexSum w x = weightedComplexSum w y) : x = y := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    have hw0 : 0 < w := zero_lt_one.trans hw
    have hs : (w:ℂ)^n * (x (Fin.last n)-y (Fin.last n)) =
        -(∑ i : Fin n, (w:ℂ)^i.val * (x i.castSucc-y i.castSucc)) := by
      unfold weightedComplexSum at he
      rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc] at he
      simp only [Fin.val_castSucc,Fin.val_last] at he
      simp only [mul_sub,Finset.sum_sub_distrib]
      linear_combination he
    have hlast : x (Fin.last n) = y (Fin.last n) := by
      by_contra hh
      have hlo := mul_le_mul_of_nonneg_left (hsep (Fin.last n) hh) (pow_nonneg hw0.le n)
      have hhi : ‖∑ i : Fin n, (w:ℂ)^i.val * (x i.castSucc-y i.castSucc)‖ ≤
          2 * (∑ i ∈ Finset.range n, w^i) := by
        apply (norm_sum_le _ _).trans
        rw [← Fin.sum_univ_eq_sum_range (fun i => w^i),Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw0,mul_comm 2]
        exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith [hx i.castSucc,hy i.castSucc]))
          (pow_nonneg hw0.le _)
      have hbound : w^n * δ ≤ 2 * (∑ i ∈ Finset.range n, w^i) := by
        refine hlo.trans ?_
        have hN := congrArg norm hs
        rw [norm_neg,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw0] at hN
        exact hN.le.trans hhi
      have hgeo := real_geometric_sum_mul w n
      have htimes := mul_le_mul_of_nonneg_right hbound (sub_pos.mpr hw).le
      have htimes' := mul_le_mul_of_nonneg_left hδ (pow_nonneg hw0.le n)
      nlinarith
    have hprefix : (fun i : Fin n => x i.castSucc) = fun i : Fin n => y i.castSucc := by
      apply ih (fun i => x i.castSucc) (fun i => y i.castSucc)
        (fun i => hx _) (fun i => hy _) (fun i => hsep _) _
      unfold weightedComplexSum at he ⊢
      rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,hlast] at he
      exact add_right_cancel he
    funext i
    refine Fin.lastCases hlast (fun j => congrFun hprefix j) i

theorem rootUnitySin_lower (s j : ℕ) (hj : 0 < j) (hjs : j < s) :
    (2:ℝ)/(s:ℝ) ≤ Real.sin (Real.pi*(j:ℝ)/(s:ℝ)) := by
  have hsR : 0 < (s:ℝ) := by exact_mod_cast (hj.trans hjs)
  let m := min j (s-j)
  have hm : 0 < m := lt_min hj (Nat.sub_pos_of_lt hjs)
  have hmle : 2*m ≤ s := by
    have hmj : m ≤ j := min_le_left _ _
    have hms : m ≤ s-j := min_le_right _ _
    omega
  have harg : (0:ℝ) ≤ Real.pi*(m:ℝ)/(s:ℝ) := by positivity
  have harg2 : Real.pi*(m:ℝ)/(s:ℝ) ≤ Real.pi/2 := by
    apply (div_le_iff₀ hsR).mpr
    have hm' : (2:ℝ)*(m:ℝ) ≤ (s:ℝ) := by exact_mod_cast hmle
    nlinarith [mul_le_mul_of_nonneg_left hm' Real.pi_pos.le]
  have hsin : Real.sin (Real.pi*(m:ℝ)/(s:ℝ)) =
      Real.sin (Real.pi*(j:ℝ)/(s:ℝ)) := by
    by_cases h : j ≤ s-j
    · simp [m,min_eq_left h]
    · rw [show m = s-j by exact min_eq_right (le_of_not_ge h),Nat.cast_sub hjs.le]
      rw [show Real.pi*((s:ℝ)-(j:ℝ))/(s:ℝ) = Real.pi - Real.pi*(j:ℝ)/(s:ℝ) by
        field_simp]
      exact Real.sin_pi_sub _
  rw [← hsin]
  apply le_trans _ (Real.mul_le_sin harg harg2)
  rw [show 2 / Real.pi * (Real.pi * (m:ℝ) / (s:ℝ)) = 2*(m:ℝ)/(s:ℝ) by
    field_simp [Real.pi_ne_zero]]
  apply (div_le_div_iff_of_pos_right hsR).mpr
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  linarith

theorem distinct_rootUnity_norm_sub_lower (s : ℕ) (hs : s ≠ 0)
    (z v : ℂ) (hz : z^s = 1) (hv : v^s = 1) (hne : z ≠ v) :
    (4:ℝ)/(s:ℝ) ≤ ‖z-v‖ := by
  have hz0 : z ≠ 0 := by
    intro h
    simp [h,zero_pow hs] at hz
  have hv0 : v ≠ 0 := by
    intro h
    simp [h,zero_pow hs] at hv
  let r := Units.mk0 (z/v) (div_ne_zero hz0 hv0)
  let _ : NeZero s := ⟨hs⟩
  have hr : r ∈ rootsOfUnity s ℂ := by
    rw [mem_rootsOfUnity,Units.ext_iff,Units.val_pow_eq_pow_val,Units.val_one]
    change (z/v)^s = 1
    rw [div_pow,hz,hv,div_one]
  obtain ⟨j,hjs,hj⟩ := (Complex.mem_rootsOfUnity s r).mp hr
  have hj0 : 0 < j := by
    by_contra! h
    have h0 : j = 0 := by omega
    have hv' : z/v = 1 := by simpa [h0,r] using hj.symm
    exact hne ((div_eq_iff hv0).mp hv' |>.trans (one_mul _))
  have hnv : ‖v‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hv hs
  have he : z-v = v*(z/v-1) := by field_simp
  rw [he,norm_mul,hnv,one_mul]
  change _ ≤ ‖(r:ℂ)-1‖
  rw [← hj]
  rw [show (2:ℂ)*Real.pi*Complex.I*((j:ℂ)/(s:ℂ)) =
    Complex.I * ((2*Real.pi*(j:ℝ)/(s:ℝ):ℝ):ℂ) by push_cast; ring]
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show (2*Real.pi*(j:ℝ)/(s:ℝ))/2 = Real.pi*(j:ℝ)/(s:ℝ) by ring]
  have hsin := rootUnitySin_lower s j hj0 hjs
  apply (le_abs_self _).trans' ?_
  have hhalf : (4:ℝ)/(s:ℝ) = 2*(2/(s:ℝ)) := by ring
  rw [hhalf]
  linarith

theorem weightedRootUnitySum_injective {M s : ℕ} (hs : s ≠ 0)
    (x y : Fin M → ℂ) (hx : ∀ i, x i^s = 1) (hy : ∀ i, y i^s = 1)
    (he : weightedComplexSum (4*(s:ℝ)+1) x = weightedComplexSum (4*(s:ℝ)+1) y) :
    x = y := by
  have hsR : 0 < (s:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs
  apply weightedComplexSum_separates _ (4/(s:ℝ)) (by linarith) _ x y
    (fun i => (Complex.norm_eq_one_of_pow_eq_one (hx i) hs).le)
    (fun i => (Complex.norm_eq_one_of_pow_eq_one (hy i) hs).le)
    (fun i hi => distinct_rootUnity_norm_sub_lower s hs _ _ (hx i) (hy i) hi) he
  field_simp
  nlinarith

end Vienna14
#print axioms Vienna14.weightedComplexSum_separates

#print axioms Vienna14.weightedRootUnitySum_injective
