module
public import Vienna14.FiniteDecisionGrid
@[expose] public section
noncomputable section
namespace Vienna14
open MvPolynomial
open scoped BigOperators
def coordinatesDenominator {κ : Type*} [Fintype κ] (a : κ → ℚ) : ℕ := ∏ i, (a i).den

def clearCoordinateDenominators {κ : Type*} [Fintype κ] [DecidableEq κ]
    (a : κ → ℚ) (i : κ) : ℤ :=
  (a i).num * ((∏ j ∈ Finset.univ.erase i, (a j).den : ℕ) : ℤ)

theorem coordinatesDenominator_pos {κ : Type*} [Fintype κ] (a : κ → ℚ) :
    0 < coordinatesDenominator a :=
  Finset.prod_pos (fun i _ => Nat.pos_of_ne_zero (a i).den_ne_zero)

theorem clearCoordinateDenominators_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (a : κ → ℚ) (i : κ) :
    (clearCoordinateDenominators a i : ℝ) = (coordinatesDenominator a : ℝ) * (a i : ℝ) := by
  rw [coordinatesDenominator, ← Finset.mul_prod_erase
    (s := Finset.univ) (f := fun i => (a i).den) (Finset.mem_univ i)]
  unfold clearCoordinateDenominators
  rw [Rat.cast_def]
  push_cast
  have hn : ((a i).den : ℝ) ≠ 0 := by exact_mod_cast (a i).den_ne_zero
  field_simp

theorem rational_point_in_decision_cell (n k e : ℕ) (g : MvPolynomial (ErrorCoord n e) ℝ)
    (a : ErrorCoord n e → ℝ) (ha : a ∈ decisionPositiveSet n k e g) :
    ∃ q : ErrorCoord n e → ℚ, JoinedIn (decisionPositiveSet n k e g) a (fun i => (q i : ℝ)) := by
  have hD : DenseRange (fun q : ErrorCoord n e → ℚ => fun i => (q i : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  exact hD.exists_mem_open ((decisionPositiveSet_open n k e g).pathComponentIn a)
    ⟨a,mem_pathComponentIn_self ha⟩

/-- Exact finite reduction to integral model coordinates, by density within
each sampled cell and common positive denominator clearing; no effective
size bound or Sturm isolator is asserted here. -/
theorem corrects_all_iff_finite_integer_models (n k e : ℕ) (hk : 0 < k) :
    ∃ L : Set (ErrorCoord n e → ℤ), L.Finite ∧
      ((∀ a, LinearIndependent ℂ (coordinatesToErrors a) → correctsCoordinates n k e a) ↔
      (∀ a ∈ L, LinearIndependent ℂ (coordinatesToErrors (fun i => (a i : ℝ))) →
        correctsCoordinates n k e (fun i => (a i : ℝ)))) := by
  classical
  let g := gramPolynomial n e
  let S := decisionPositiveSet n k e g
  obtain ⟨L,hL,hLh⟩ := finite_grid_meets_each_decision_cell n k e g
  let K := L ∩ S
  have hK : K.Finite := hL.subset Set.inter_subset_left
  let f (a : K) := clearCoordinateDenominators
    (Classical.choose (rational_point_in_decision_cell n k e g a.1 a.2.2))
  let _ : Finite K := hK.to_subtype
  refine ⟨Set.range f, Set.finite_range _, ⟨fun h a _ => h _,?_⟩⟩
  intro hall a ha
  by_contra hbad
  obtain ⟨a',ha',hbad'⟩ := bad_model_hits_decisionPositiveSet n k e hk a ha hbad
  obtain ⟨b,hb,hab⟩ := hLh a' ha'
  let b' : K := ⟨b,hb,hab.target_mem⟩
  let q := Classical.choose (rational_point_in_decision_cell n k e g b' b'.2.2)
  have hbq : JoinedIn S b (fun i => (q i : ℝ)) :=
    Classical.choose_spec (rational_point_in_decision_cell n k e g b' b'.2.2)
  have hq : LinearIndependent ℂ (coordinatesToErrors (fun i => (q i : ℝ))) :=
    (gramPolynomial_ne_zero_iff n e _).mp
      (decisionPositiveSet_properties n k e g _ hbq.target_mem).2.1
  let T := coordinatesDenominator q
  have hT : 0 < (T : ℝ) := by exact_mod_cast coordinatesDenominator_pos q
  have heq : (fun i => (f b' i : ℝ)) = fun i => (T:ℝ)*(q i:ℝ) :=
    funext (clearCoordinateDenominators_eq q)
  have hli : LinearIndependent ℂ (coordinatesToErrors (fun i => (f b' i : ℝ))) := by
    rw [heq]
    have hne : ((T:ℝ):ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    have he := hq.units_smul (fun _ => Units.mk0 _ hne)
    have hF : ((fun _ : Fin e => Units.mk0 _ hne) • coordinatesToErrors (fun i => (q i : ℝ))) =
        coordinatesToErrors (fun i => (T:ℝ)*(q i:ℝ)) := by
      funext r
      exact (coordinatesToErrors_scale (T:ℝ) (fun i => (q i : ℝ)) r).symm
    exact hF ▸ he
  have hc := hall (f b') ⟨b',rfl⟩ hli
  rw [heq,correctsCoordinates_scale_iff n k e (T:ℝ) hT.ne'] at hc
  exact hbad' ((decisionPositiveSet_cell_invariant n k e hk g a' _ (hab.trans hbq)).mpr hc)

end Vienna14
#print axioms Vienna14.corrects_all_iff_finite_integer_models

