module
public import Vienna35.OddCoupling

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical Matrix

def siteProduct {n a q : ℕ} (u : Config n a → ℂ) (v : Config n q → ℂ) :
    Config n (a*q) → ℂ :=
  fun x => u ((ungroupConfig a q x).1) * v ((ungroupConfig a q x).2)

theorem siteProduct_cut {n a q : ℕ} (u : Config n a → ℂ) (v : Config n q → ℂ)
    (S : Finset (Fin n)) (x y : LocalConfig (a*q) S) :
    cutDensity (siteProduct u v) S x y =
      cutDensity u S (ungroupConfig a q x).1 (ungroupConfig a q y).1 *
      cutDensity v S (ungroupConfig a q x).2 (ungroupConfig a q y).2 := by
  let A := @ungroupConfig (↥S) a q
  let U := u ∘ (cutEquiv S).symm
  let V := v ∘ (cutEquiv S).symm
  have hf (l : LocalConfig (a*q) S) (r : ComplementConfig (a*q) S) :
      siteProduct u v ((cutEquiv S).symm (l,r)) =
        coupledVector (J := Unit) (fun _ => 1) (fun _ => U) (fun _ => V)
          (ungroupConfig a q l,ungroupConfig a q r) := by
    have hh :
        ungroupConfig a q ((cutEquiv S).symm (l,r)) =
        ((cutEquiv S).symm ((ungroupConfig a q l).1,(ungroupConfig a q r).1),
          (cutEquiv S).symm ((ungroupConfig a q l).2,(ungroupConfig a q r).2)) := by
      apply Prod.ext <;> funext i <;> by_cases hi : i ∈ S <;>
        simp [cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply, ungroupConfig, hi]
    simp [siteProduct, coupledVector, U,V,hh]
  simp only [cutDensity, reduction, Function.comp_apply, hf]
  rw [Equiv.sum_comp (ungroupConfig a q) (fun b =>
    coupledVector (J := Unit) (fun _ => 1) (fun _ => U) (fun _ => V) (A x,b) *
      star (coupledVector (J := Unit) (fun _ => 1) (fun _ => U) (fun _ => V) (A y,b)))]
  change crossReduction
     (coupledVector (J := Unit) (fun _ => 1) (fun _ => U) (fun _ => V))
     (coupledVector (J := Unit) (fun _ => 1) (fun _ => U) (fun _ => V))
       (A x) (A y) = _
  rw [crossReduction_coupledVector]
  simp [U,V,A,crossReduction]

theorem siteProduct_ame {n a q : ℕ} (ha : 0 < a) (hq : 0 < q)
    {u : Config n a → ℂ} {v : Config n q → ℂ} (hu : AME u) (hv : AME v) :
    AME (siteProduct u v) := by
  have hc (S : Finset (Fin n)) (hS : S.card = n/2) :
      cutDensity (siteProduct u v) S = ((((a*q)^S.card : ℕ) : ℂ)⁻¹) • 1 := by
    ext x y
    rw [siteProduct_cut, hu.2 S hS, hv.2 S hS]
    let i := ungroupConfig a q x
    let j := ungroupConfig a q y
    change _ = ((((a*q)^S.card : ℕ) : ℂ)⁻¹ • (1 : Matrix (LocalConfig (a*q) S) _ ℂ)) x y
    by_cases h : x=y
    · subst y
      simp [mul_pow, mul_comm]
    · have h' : i ≠ j := fun e => h ((ungroupConfig a q).injective e)
      by_cases h1 : i.1 = j.1
      · have h2 : i.2 ≠ j.2 := fun e => h' (Prod.ext h1 e)
        simp [show (ungroupConfig a q x).2 ≠ (ungroupConfig a q y).2 from h2, h,Matrix.one_apply]
      · simp [show (ungroupConfig a q x).1 ≠ (ungroupConfig a q y).1 from h1, h,Matrix.one_apply]
  have hne : 0 < ((Finset.univ : Finset (Fin n)).powersetCard (n/2)).card := by
    rw [Finset.card_powersetCard]
    exact Nat.choose_pos (by simp; omega)
  obtain ⟨S,hS⟩ := Finset.card_pos.mp hne
  exact ⟨unit_of_cutDensity (Nat.mul_pos ha hq) _ S (hc S (Finset.mem_powersetCard.mp hS).2), hc⟩

#print axioms Vienna35.siteProduct_ame
end
end Vienna35
