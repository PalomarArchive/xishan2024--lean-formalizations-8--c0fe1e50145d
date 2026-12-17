module
public import Vienna14.RoundingPolynomial
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle

@[expose] public section
namespace Vienna14
open Polynomial

noncomputable def bezoutRootSeparation (P B : ℝ[X]) (A : ℝ) : ℝ :=
  1/((1+polynomialValueBound B A)*(1+polynomialValueBound P.derivative.derivative A))

theorem polynomialValueBound_nonneg_arg (P : ℝ[X]) {A : ℝ} (hA : 0 ≤ A) :
    0 ≤ polynomialValueBound P A :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hA _))

/-- A checked Bézout identity gives a concrete lower bound for the
separation of two real roots, with no root-count oracle. -/
theorem bezout_root_separation_bound (P S B : ℝ[X]) (A x y : ℝ)
    (hBez : S*P+B*P.derivative=1)
    (hx : P.eval x=0) (hy : P.eval y=0) (hxy : x≠y)
    (hax : |x|≤A) (hay : |y|≤A) :
    0 < bezoutRootSeparation P B A ∧ bezoutRootSeparation P B A ≤ |x-y| := by
  let M := polynomialValueBound B A
  let L := polynomialValueBound P.derivative.derivative A
  have hA : 0 ≤ A := (abs_nonneg x).trans hax
  have hM : 0 ≤ M := polynomialValueBound_nonneg_arg _ hA
  have hL : 0 ≤ L := polynomialValueBound_nonneg_arg _ hA
  have hML : 0 < (1+M)*(1+L) := mul_pos (by linarith) (by linarith)
  change 0 < 1/((1+M)*(1+L)) ∧ 1/((1+M)*(1+L)) ≤ |x-y|
  refine ⟨one_div_pos.mpr hML,?_⟩
  have Hbez (t : ℝ) (ht : P.eval t=0) : B.eval t * P.derivative.eval t = 1 := by
    have H := congrArg (fun Q : ℝ[X] => Q.eval t) hBez
    simpa [eval_add,eval_mul,ht] using H
  let u := min x y
  let v := max x y
  have huv : u < v := by
    rcases lt_or_gt_of_ne hxy with h|h <;> simp [u,v,min_eq_left h.le,min_eq_right h.le,max_eq_left h.le,max_eq_right h.le,h]
  have hu : P.eval u=0 := by
    rcases le_total x y with h|h <;> simp [u,min_eq_left h,min_eq_right h,hx,hy]
  have hv : P.eval v=0 := by
    rcases le_total x y with h|h <;> simp [v,max_eq_left h,max_eq_right h,hx,hy]
  have hua : |u|≤A := by
    rcases le_total x y with h|h <;> simp [u,min_eq_left h,min_eq_right h,hax,hay]
  have hva : |v|≤A := by
    rcases le_total x y with h|h <;> simp [v,max_eq_left h,max_eq_right h,hax,hay]
  obtain ⟨w,hw,hw0⟩ := exists_deriv_eq_zero huv P.continuous.continuousOn (hu.trans hv.symm)
  rw [(P.hasDerivAt w).deriv] at hw0
  have hwa : |w|≤A := by
    have H := abs_le.mp hua
    have K := abs_le.mp hva
    exact abs_le.mpr ⟨H.1.trans hw.1.le,hw.2.le.trans K.2⟩
  have hlip := polynomial_eval_lipschitz_bound P.derivative A w u hwa hua
  rw [hw0,sub_zero, abs_sub_comm u w, abs_of_pos (sub_pos.mpr hw.1)] at hlip
  have hgap : w-u ≤ |x-y| := by
    have HH : v-u = |x-y| := by
      rcases le_total x y with h|h
      · rw [abs_of_nonpos (sub_nonpos.mpr h)]
        simp [u,v,min_eq_left h,max_eq_right h]
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]
        simp [u,v,min_eq_right h,max_eq_left h]
    rw [← HH]
    linarith [hw.2]
  have HB := polynomial_eval_abs_le_bound B A u hua
  have HD := hlip.trans (mul_le_mul_of_nonneg_left hgap hL)
  have HH : |B.eval u| * |P.derivative.eval u| = 1 := by
    rw [← abs_mul,Hbez u hu,abs_one]
  have H1 : 1 ≤ (1+M)*(1+L)*|x-y| := by
    calc
      1 = |B.eval u| * |P.derivative.eval u| := HH.symm
      _ ≤ (1+M)*((1+L)*|x-y|) := mul_le_mul (HB.trans (by dsimp [M]; linarith))
        (HD.trans (mul_le_mul_of_nonneg_right (by linarith : L ≤ 1+L) (abs_nonneg _)))
        (abs_nonneg _) (by linarith)
      _ = _ := by ring
  exact (div_le_iff₀ hML).mpr (by linarith [H1])

end Vienna14
