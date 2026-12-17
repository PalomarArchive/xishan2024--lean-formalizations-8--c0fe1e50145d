module
public import Vienna35.OddCouplingTheorem
public import Vienna35.FifteenRankArithmetic

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Matrix

def groupedTensor {n a b : ℕ} (u : Config n a → ℂ) (v : Config n b → ℂ)
    (x : Config n (a*b)) : ℂ :=
  u ((ungroupConfig a b x).1) * v ((ungroupConfig a b x).2)

theorem groupedTensor_cut {n a b : ℕ} (u : Config n a → ℂ) (v : Config n b → ℂ)
    (S : Finset (Fin n)) (x y : LocalConfig (a*b) S) :
    cutDensity (groupedTensor u v) S x y =
      cutDensity u S (ungroupConfig a b x).1 (ungroupConfig a b y).1 *
      cutDensity v S (ungroupConfig a b x).2 (ungroupConfig a b y).2 := by
  classical
  have hpieces (z : LocalConfig (a*b) S) (t : ComplementConfig (a*b) S) :
      ungroupConfig a b ((cutEquiv S).symm (z,t)) =
      ((cutEquiv S).symm ((ungroupConfig a b z).1,(ungroupConfig a b t).1),
       (cutEquiv S).symm ((ungroupConfig a b z).2,(ungroupConfig a b t).2)) := by
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ S <;>
      simp [cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply, ungroupConfig, hi]
  simp only [cutDensity, reduction, Function.comp_apply, groupedTensor, hpieces, star_mul]
  let fac (t : ComplementConfig a S × ComplementConfig b S) :=
    (u ((cutEquiv S).symm ((ungroupConfig a b x).1,t.1)) *
      star (u ((cutEquiv S).symm ((ungroupConfig a b y).1,t.1)))) *
    (v ((cutEquiv S).symm ((ungroupConfig a b x).2,t.2)) *
      star (v ((cutEquiv S).symm ((ungroupConfig a b y).2,t.2))))
  rw [Fintype.sum_mul_sum]
  change _ = ∑ z, ∑ t, fac (z,t)
  rw [← Fintype.sum_prod_type fac, ← Equiv.sum_comp (ungroupConfig a b) fac]
  apply Finset.sum_congr rfl
  intro t _
  unfold fac
  ring

theorem groupedTensor_ame {n a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {u : Config n a → ℂ} {v : Config n b → ℂ} (hu : AME u) (hv : AME v) :
    AME (groupedTensor u v) := by
  classical
  have hcut (S : Finset (Fin n)) (hS : S.card = n/2) :
      cutDensity (groupedTensor u v) S = ((((a*b)^S.card : ℕ) : ℂ)⁻¹) • 1 := by
    ext x y
    rw [groupedTensor_cut, hu.2 S hS, hv.2 S hS]
    have hsub : (ungroupConfig a b x).1 = (ungroupConfig a b y).1 ∧
        (ungroupConfig a b x).2 = (ungroupConfig a b y).2 ↔ x = y :=
      Prod.ext_iff.symm.trans (ungroupConfig a b).apply_eq_iff_eq
    by_cases h : x = y
    · subst y
      simp [mul_pow, mul_comm]
    · by_cases h1 : (ungroupConfig a b x).1 = (ungroupConfig a b y).1
      · have h2 : (ungroupConfig a b x).2 ≠ (ungroupConfig a b y).2 :=
          fun h2 => h (hsub.mp ⟨h1,h2⟩)
        simp [h,h1,h2]
      · simp [h,h1,Matrix.one_apply]
  obtain ⟨S,hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (n := n/2) (by simp; omega)
  exact ⟨unit_of_cutDensity (Nat.mul_pos ha hb) _ S (hcut S hS.2),hcut⟩

namespace Fifteen

/-- Range assembly once the specific finite-dimensional mixtures and mother
states are available. The pure extra factors are tensored after coupling. -/
theorem exists_at_fifteen_cutoff_from_data {a b q r d : ℕ}
    (h : (a,r) ∈ rankRows) (hbcap : b ≤ pureCap a)
    (ha : 0 < a) (hb : 0 < b) (hq : 0 < q)
    (hd : d = b*a*q) (hlarge : 26671 ≤ d)
    (u : Fin r → Config 15 a → ℂ) (w : Fin r → ℂ) (hu : CouplingEnsemble u w)
    (hmother : ∃ v : Config 16 q → ℂ, AME v)
    (hpure : ∃ z : Config 15 b → ℂ, AME z) :
    ∃ v : Config 15 d → ℂ, AME v := by
  have hqr := enough_mother_dimension h hbcap hd hlarge
  obtain ⟨v,hv⟩ := exists_ame_of_uniform_ensemble (n := 15) (by decide) ha hq hqr u w hu hmother
  obtain ⟨z,hz⟩ := hpure
  rw [hd, Nat.mul_assoc]
  exact ⟨groupedTensor z v, groupedTensor_ame hb (Nat.mul_pos ha hq) hz hv⟩

#print axioms Vienna35.groupedTensor_ame
#print axioms Vienna35.Fifteen.exists_at_fifteen_cutoff_from_data
end Fifteen
end
end Vienna35
