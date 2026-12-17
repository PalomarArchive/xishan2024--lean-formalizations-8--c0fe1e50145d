module
public import Vienna14.PenaltyDetPolynomial
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Topology.Connected.PathConnected
@[expose] public section
noncomputable section
namespace Vienna14
open MvPolynomial
open scoped BigOperators

theorem finite_prod_abs_le_one {κ : Type*} (s : Finset κ) (x : κ → ℝ)
    (hx : ∀ i ∈ s, |x i| ≤ 1) : |∏ i ∈ s, x i| ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,abs_mul]
    have hx₁ := hx i (Finset.mem_insert_self _ _)
    have hx₂ := ih (fun j hj => hx j (Finset.mem_insert_of_mem hj))
    exact (mul_le_of_le_one_left (abs_nonneg _) hx₁).trans hx₂

theorem finite_prod_difference_bound {κ : Type*} (s : Finset κ) (x y L : κ → ℝ)
    (hx : ∀ i ∈ s, |x i| ≤ 1) (hy : ∀ i ∈ s, |y i| ≤ 1)
    (hL : ∀ i ∈ s, |x i-y i| ≤ L i) :
    |(∏ i ∈ s, x i) - ∏ i ∈ s, y i| ≤ ∑ i ∈ s, L i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi,
      show x i * (∏ i ∈ s, x i) - y i * (∏ i ∈ s, y i) =
        x i * ((∏ i ∈ s, x i) - (∏ i ∈ s, y i)) + (x i-y i) * (∏ i ∈ s, y i) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have hx₁ := hx i (Finset.mem_insert_self _ _)
    have hY := finite_prod_abs_le_one s y (fun j hj => hy j (Finset.mem_insert_of_mem hj))
    have h₁ := (mul_le_of_le_one_left (abs_nonneg ((∏ i ∈ s,x i)-(∏ i ∈ s,y i))) hx₁).trans
      (ih (fun j hj => hx j (Finset.mem_insert_of_mem hj))
        (fun j hj => hy j (Finset.mem_insert_of_mem hj))
        (fun j hj => hL j (Finset.mem_insert_of_mem hj)))
    have h₂ := (mul_le_of_le_one_right (abs_nonneg _) hY).trans (hL i (Finset.mem_insert_self _ _))
    linarith

def modelPolynomialL1 {κ : Type*} (P : MvPolynomial κ ℝ) : ℝ :=
  ∑ u ∈ P.support, |P.coeff u|

/-- Exact degree times coefficient norm Lipschitz estimate in sup metric
on the unit cube, using only finite products and power differences. -/
theorem modelPolynomial_unitCube_lipschitz {κ : Type*}
    (P : MvPolynomial κ ℝ) (x y : κ → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) (hc : ∀ i, |x i-y i| ≤ δ) :
    |eval x P-eval y P| ≤ (P.totalDegree:ℝ)*modelPolynomialL1 P*δ := by
  classical
  change |eval₂ (RingHom.id ℝ) x P - eval₂ (RingHom.id ℝ) y P| ≤ _
  simp only [eval₂_eq,RingHom.id_apply,← Finset.sum_sub_distrib, ← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul]
  rw [modelPolynomialL1,mul_comm (P.totalDegree:ℝ),mul_assoc,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro u hu
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (finite_prod_difference_bound u.support (fun i => x i^u i) (fun i => y i^u i)
    (fun i => (u i:ℝ)*δ) ?_ ?_ ?_).trans ?_
  · intro i hi
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hx i)
  · intro i hi
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hy i)
  · intro i hi
    refine (abs_pow_sub_pow_le (a := x i) (b := y i) (n := u i)).trans ?_
    have hmax : 0 ≤ max |x i| |y i| := (abs_nonneg _).trans (le_max_left _ _)
    have hp : max |x i| |y i| ^ (u i-1) ≤ 1 := pow_le_one₀ hmax (max_le (hx i) (hy i))
    have ht : 0 ≤ |x i-y i| *(u i:ℝ) := mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
    refine (mul_le_of_le_one_right ht hp).trans ?_
    rw [mul_comm (u i:ℝ)]
    exact mul_le_mul_of_nonneg_right (hc i) (Nat.cast_nonneg _)
  · rw [← Finset.sum_mul,← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_totalDegree hu) hδ

theorem cube_box_of_sum_squares_le_one {κ : Type*} [Fintype κ] (x : κ → ℝ)
    (hx : (∑ i, x i^2) ≤ 1) (i : κ) : |x i| ≤ 1 := by
  classical
  have h := (Finset.single_le_sum (f := fun j => x j^2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)).trans hx
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x i+1),sq_nonneg (x i-1)]

/-- A sup-norm perturbation within the stated degree/coefficients safety
margin stays in the same positive component, even if the endpoint was
not known in advance to be in the unit ball. -/
theorem rounded_point_stays_positive_cell {κ : Type*} [Fintype κ]
    (P : MvPolynomial κ ℝ) (x y : κ → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hzero : ∀ z : κ → ℝ, (∑ i, z i^2) = 1 → eval z P = 0)
    (hx : (∑ i, x i^2) < 1) (hc : ∀ i, |x i-y i| ≤ δ)
    (hmargin : (P.totalDegree:ℝ)*modelPolynomialL1 P*δ < eval x P) :
    JoinedIn {z | 0 < eval z P} x y := by
  classical
  let z (s : ℝ) (i : κ) := x i + s*(y i-x i)
  let F (s : ℝ) := ∑ i, z s i^2
  have hF : Continuous F := by
    apply continuous_finsetSum
    intro i hi
    exact (continuous_const.add (continuous_id.mul continuous_const)).pow _
  have h0 : F 0 < 1 := by simpa [F,z] using hx
  have hZ (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (i : κ) : |x i-z s i| ≤ δ := by
    change |x i-(x i+s*(y i-x i))| ≤ δ
    rw [show x i-(x i+s*(y i-x i)) = s*(x i-y i) by ring,
      abs_mul,abs_of_nonneg hs.1]
    exact (mul_le_mul_of_nonneg_left (hc i) hs.1).trans (mul_le_of_le_one_left hδ hs.2)
  have hball (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) : F s < 1 := by
    by_contra! hh
    obtain ⟨t,ht,hFt⟩ := intermediate_value_Icc hs.1 hF.continuousOn ⟨h0.le,hh⟩
    have ht' : t ∈ Set.Icc (0:ℝ) 1 := Set.Icc_subset_Icc le_rfl hs.2 ht
    have hhi := modelPolynomial_unitCube_lipschitz P x (z t) δ hδ
      (cube_box_of_sum_squares_le_one x hx.le)
      (cube_box_of_sum_squares_le_one (z t) (show F t ≤ 1 from hFt.le)) (hZ t ht')
    rw [hzero (z t) hFt,sub_zero] at hhi
    exact (not_le_of_gt hmargin) ((le_abs_self _).trans hhi)
  refine ⟨Path.segment x y, ?_⟩
  intro s
  rw [Path.segment_apply,AffineMap.lineMap_apply]
  have hz : (↑s : ℝ) • (y -ᵥ x) +ᵥ x = z s := by
    funext i
    change (s:ℝ)*(y i-x i)+x i = x i+(s:ℝ)*(y i-x i)
    ring
  rw [hz]
  change 0 < eval (z s) P
  have hhi := modelPolynomial_unitCube_lipschitz P x (z s) δ hδ
    (cube_box_of_sum_squares_le_one x hx.le)
    (cube_box_of_sum_squares_le_one (z s) (show F s ≤ 1 from (hball s s.2).le))
    (hZ s s.2)
  linarith [((le_abs_self _).trans hhi).trans_lt hmargin]

end Vienna14
#print axioms Vienna14.modelPolynomial_unitCube_lipschitz

#print axioms Vienna14.rounded_point_stays_positive_cell
