module
public import Vienna14.DecisionCells
public import Vienna14.GramPolynomial
public import Vienna14.PolynomialDensity
public import Mathlib.Topology.Maps.Proper.Basic
@[expose] public section
noncomputable section
namespace Vienna14
open MvPolynomial
open scoped BigOperators Matrix Pointwise
private theorem closed_zero_projection_of_compact {Y X : Type*}
    [TopologicalSpace Y] [TopologicalSpace X] (K : Set X) (hK : IsCompact K)
    (F : Y × X → ℝ) (hF : Continuous F) :
    IsClosed {a : Y | ∃ x ∈ K, F (a,x) = 0} := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let lift : Y × K → Y × X := fun z => (z.1,z.2.1)
  have hlift : Continuous lift :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  let J : Set (Y × K) := {z | F (lift z) = 0}
  have hJ : IsClosed J := isClosed_eq (hF.comp hlift) continuous_const
  have he : Prod.fst '' J = {a : Y | ∃ x ∈ K, F (a,x) = 0} := by
    ext a
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.2.1,z.2.2,hz⟩
    · rintro ⟨x,hx,hFx⟩
      exact ⟨(a,⟨x,hx⟩),hFx,rfl⟩
  rw [← he]
  exact isClosedMap_fst_of_compactSpace J hJ

attribute [local irreducible] decisionNested modelPolynomialValue

private theorem correctsCoordinates_iff_bounded_root (n k e : ℕ) (hk : 0 < k)
    (a : ErrorCoord n e → ℝ) :
    correctsCoordinates n k e a ↔
      ∃ x : FrameCoord n k → ℝ, sixthPenalty x ≤ (k:ℝ) ∧
        modelPolynomialValue (decisionNested n k e) a x = 0 := by
  constructor
  · intro ha
    obtain ⟨X,hX,hC⟩ := ha
    refine ⟨frameCoordinates X,isometry_sixth_penalty_le_rank X hX,?_⟩
    rw [decisionNested_eval,decisionBase_eq_objective,coordinatesToFrame_frameCoordinates,
      objective_zero_iff hk]
    exact ⟨hX,hC⟩
  · rintro ⟨x,_,hx⟩
    exact (decisionNested_root_iff n k e hk a).mp ⟨x,hx⟩

theorem correctsCoordinates_closed (n k e : ℕ) (hk : 0 < k) :
    IsClosed {a : ErrorCoord n e → ℝ | correctsCoordinates n k e a} := by
  let K : Set (FrameCoord n k → ℝ) := {x | sixthPenalty x ≤ (k:ℝ)}
  let F : (ErrorCoord n e → ℝ) × (FrameCoord n k → ℝ) → ℝ :=
    fun z => modelPolynomialValue (decisionNested n k e) z.1 z.2
  have hF : Continuous F := modelPolynomialValue_continuous (decisionNested n k e)
  have hK : IsCompact K := sixthPenalty_sublevel_compact (k:ℝ)
  have hC := closed_zero_projection_of_compact K hK F hF
  have hsets : {a : ErrorCoord n e → ℝ | correctsCoordinates n k e a} =
      {a : ErrorCoord n e → ℝ | ∃ x ∈ K, F (a,x) = 0} := by
    ext a
    exact correctsCoordinates_iff_bounded_root n k e hk a
  exact hsets ▸ hC

theorem coordinatesToErrors_scale {n e : ℕ} (t : ℝ) (a : ErrorCoord n e → ℝ)
    (r : Fin e) :
    coordinatesToErrors (fun i => t*a i) r = (t:ℂ) • coordinatesToErrors a r := by
  ext i j
  apply Complex.ext <;> simp [coordinatesToErrors,Matrix.smul_apply,Complex.mul_re,Complex.mul_im]

theorem correctsCoordinates_scale_iff (n k e : ℕ) (t : ℝ) (ht : t ≠ 0)
    (a : ErrorCoord n e → ℝ) :
    correctsCoordinates n k e (fun i => t*a i) ↔ correctsCoordinates n k e a := by
  have ht' : IsUnit (t:ℂ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast ht)
  have he : Set.range (coordinatesToErrors (fun i => t*a i)) =
      (t:ℂ) • Set.range (coordinatesToErrors a) := by
    ext A
    constructor
    · rintro ⟨r,rfl⟩
      exact ⟨coordinatesToErrors a r,⟨r,rfl⟩,(coordinatesToErrors_scale t a r).symm⟩
    · rintro ⟨B,⟨r,rfl⟩,rfl⟩
      exact ⟨r,coordinatesToErrors_scale t a r⟩
  unfold correctsCoordinates
  rw [he,Submodule.span_smul_eq_of_isUnit _ _ ht']

theorem scale_into_open_unit_ball {κ : Type*} [Fintype κ] (a : κ → ℝ) :
    ∃ t : ℝ, 0 < t ∧ (∑ i, (t*a i)^2) < 1 := by
  let s : ℝ := ∑ i, a i^2
  have hs : 0 ≤ s := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hpos : 0 < 1+s := by linarith
  let t := (1+s)⁻¹
  refine ⟨t,inv_pos.mpr hpos,?_⟩
  simp_rw [mul_pow]
  rw [← Finset.mul_sum]
  change (1+s)⁻¹ ^ 2 * s < 1
  rw [inv_pow,inv_mul_eq_div,div_lt_iff₀ (pow_pos hpos _),one_mul]
  nlinarith [sq_nonneg s]

/-- Any independent model without a KL code can be replaced by one inside
the manuscript's positive set, without changing the feasibility answer. -/
theorem bad_model_hits_decisionPositiveSet (n k e : ℕ) (hk : 0 < k)
    (a : ErrorCoord n e → ℝ) (ha : LinearIndependent ℂ (coordinatesToErrors a))
    (hb : ¬ correctsCoordinates n k e a) :
    ∃ x ∈ decisionPositiveSet n k e (gramPolynomial n e), ¬ correctsCoordinates n k e x := by
  classical
  obtain ⟨t,ht,htb⟩ := scale_into_open_unit_ball a
  let b (i : ErrorCoord n e) := t*a i
  let g := gramPolynomial n e
  let D : Set (ErrorCoord n e → ℝ) :=
    {x | (∑ i, x i^2) < 1 ∧ eval x g ≠ 0 ∧ ¬ correctsCoordinates n k e x}
  have hsc : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hli : LinearIndependent ℂ (coordinatesToErrors b) := by
    have he := ha.units_smul (fun _ => Units.mk0 (t:ℂ) hsc)
    have heq : ((fun _ : Fin e => Units.mk0 (t:ℂ) hsc) • coordinatesToErrors a) = coordinatesToErrors b := by
      funext r
      change (t:ℂ) • coordinatesToErrors a r = coordinatesToErrors b r
      exact (coordinatesToErrors_scale t a r).symm
    exact heq ▸ he
  have hDb : b ∈ D := ⟨htb,(gramPolynomial_ne_zero_iff n e b).mpr hli,
    fun h => hb ((correctsCoordinates_scale_iff n k e t ht.ne' a).mp h)⟩
  have hD : IsOpen D := by
    have hnorm : Continuous (fun x : ErrorCoord n e → ℝ => ∑ i, x i^2) :=
      continuous_finsetSum _ (fun i _ => (continuous_apply i).pow 2)
    exact (isOpen_lt hnorm continuous_const).inter
      ((isOpen_ne_fun (mvPolynomial_real_eval_continuous g) continuous_const).inter
        (correctsCoordinates_closed n k e hk).isOpen_compl)
  have hγ : (decisionGamma n k e).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (decisionGamma_ne_zero n k e)
  obtain ⟨x,⟨hx,hxg,hbad⟩,hxl⟩ := nonzero_polynomial_hits_open _ hγ D hD ⟨b,hDb⟩
  refine ⟨x, ?_, hbad⟩
  change 0 < eval x (decisionCellPolynomial n k e g)
  simp only [decisionCellPolynomial,map_mul,map_sub,map_pow,map_one,map_sum,eval_X]
  exact mul_pos (sub_pos.mpr hx) (sq_pos_of_ne_zero (mul_ne_zero hxg hxl))

end Vienna14
#print axioms Vienna14.bad_model_hits_decisionPositiveSet


