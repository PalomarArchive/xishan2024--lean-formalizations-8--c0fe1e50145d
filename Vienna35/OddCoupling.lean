module
public import Vienna35.OddMotherSlice
public import Vienna35.AME

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical Matrix

def ungroupConfig {I : Type*} (a q : ℕ) :
    (I → Fin (a*q)) ≃ (I → Fin a) × (I → Fin q) where
  toFun x := (fun i => (finProdFinEquiv.symm (x i)).1, fun i => (finProdFinEquiv.symm (x i)).2)
  invFun x i := finProdFinEquiv (x.1 i,x.2 i)
  left_inv x := by funext i; exact finProdFinEquiv.apply_symm_apply (x i)
  right_inv x := by simp

def cutCross {n d : ℕ} (u v : Config n d → ℂ) (S : Finset (Fin n))
    (x y : LocalConfig d S) : ℂ :=
  crossReduction (u ∘ (cutEquiv S).symm) (v ∘ (cutEquiv S).symm) x y

/-- The actual cut of the mother state retains the physical cut and last site. -/
def lastSiteCut {n q : ℕ} (φ : Config n q × Fin q → ℂ) (S : Finset (Fin n)) :
    (LocalConfig q S × Fin q) × ComplementConfig q S → ℂ :=
  fun x => φ ((cutEquiv S).symm (x.1.1,x.2),x.1.2)

def LastSiteUniform {n q : ℕ} (φ : Config n q × Fin q → ℂ) : Prop :=
  ∀ S : Finset (Fin n), S.card = n/2 → ∀ x y,
    crossReduction (lastSiteCut φ S) (lastSiteCut φ S) x y =
      if x = y then (((q : ℝ)^(n/2) * q : ℝ) : ℂ)⁻¹ else 0

def CouplingEnsemble {J : Type*} [Fintype J] {n a : ℕ}
    (u : J → Config n a → ℂ) (w : J → ℂ) : Prop :=
  ∀ S : Finset (Fin n), S.card = n/2 → ∀ x y,
    (∑ j, w j * star (w j) * cutCross (u j) (u j) S x y) =
      if x = y then (((a ^ (n/2) : ℕ) : ℂ))⁻¹ else 0

def groupedCoupling {J : Type*} [Fintype J] {n a q : ℕ} (φ : Config n q × Fin q → ℂ)
    (e : J ↪ Fin q) (u : J → Config n a → ℂ) (w : J → ℂ) (x : Config n (a*q)) : ℂ :=
  ∑ j, w j * u j ((ungroupConfig a q x).1) *
    ((Real.sqrt (q : ℝ) : ℂ) * φ ((ungroupConfig a q x).2,e j))

theorem groupedCoupling_cut {J : Type*} [Fintype J] {n a q : ℕ}
    (hq : 0 < q) (φ : Config n q × Fin q → ℂ) (hφ : LastSiteUniform φ)
    (e : J ↪ Fin q) (u : J → Config n a → ℂ) (w : J → ℂ)
    (hu : CouplingEnsemble u w) (S : Finset (Fin n)) (hS : S.card = n/2) :
    cutDensity (groupedCoupling φ e u w) S = ((((a*q)^S.card : ℕ) : ℂ)⁻¹) • 1 := by
  ext x y
  let i := ungroupConfig a q x
  let i' := ungroupConfig a q y
  let U (j : J) := u j ∘ (cutEquiv S).symm
  let V (j : J) := motherSlice (q : ℝ) (lastSiteCut φ S) (e j)
  have hV (j k : J) (b b' : LocalConfig q S) :
      crossReduction (V j) (V k) b b' = if j = k then
        (if b=b' then (((q : ℝ)^(n/2) : ℝ) : ℂ)⁻¹ else 0) else 0 := by
    rw [show (V j) = motherSlice (q : ℝ) (lastSiteCut φ S) (e j) by rfl,
      show (V k) = motherSlice (q : ℝ) (lastSiteCut φ S) (e k) by rfl]
    rw [motherSlice_crossReduction (q : ℝ) (by exact_mod_cast hq) ((q : ℝ)^(n/2)) _
      (fun x y => by by_cases hh : x = y <;> simpa [hh] using hφ S hS x y)]
    simp [e.injective.eq_iff]
  have hf (z : LocalConfig (a*q) S) (b : ComplementConfig (a*q) S) :
      groupedCoupling φ e u w ((cutEquiv S).symm (z,b)) =
        coupledVector w U V (ungroupConfig a q z,ungroupConfig a q b) := by
    unfold groupedCoupling coupledVector U V motherSlice lastSiteCut
    congr 1
    funext j
    have hpieces :
        ungroupConfig a q ((cutEquiv S).symm (z,b)) =
        ((cutEquiv S).symm ((ungroupConfig a q z).1,(ungroupConfig a q b).1),
          (cutEquiv S).symm ((ungroupConfig a q z).2,(ungroupConfig a q b).2)) := by
      apply Prod.ext <;> funext l <;> by_cases hl : l ∈ S <;>
        simp [cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply, ungroupConfig, hl]
    rw [hpieces]
    rfl
  simp only [cutDensity, reduction, Function.comp_apply, hf]
  rw [Equiv.sum_comp (ungroupConfig a q) (fun b =>
    coupledVector w U V (i,b) * star (coupledVector w U V (i',b)))]
  change crossReduction (coupledVector w U V) (coupledVector w U V) i i' = _
  rw [crossReduction_coupling_eliminate _ _ _ _ hV]
  rw [show (∑ j, w j * star (w j) * crossReduction (U j) (U j) i.1 i'.1) =
      (∑ j, w j * star (w j) * cutCross (u j) (u j) S i.1 i'.1) by rfl]
  rw [hu S hS]
  have he : i = i' ↔ x = y := (ungroupConfig a q).apply_eq_iff_eq
  have hsub : i.1 = i'.1 ∧ i.2 = i'.2 ↔ x = y := Prod.ext_iff.symm.trans he
  by_cases h : x = y
  · subst y
    simp [i,i', hS, Matrix.one_apply, mul_pow, mul_inv, mul_comm]
  · by_cases h1 : i.1 = i'.1
    · have h2 : i.2 ≠ i'.2 := fun h2 => h (hsub.mp ⟨h1,h2⟩)
      simp [h,h1,h2,Matrix.one_apply]
    · simp [h,h1,Matrix.one_apply]


/-- Any exact maximally mixed cut already forces unit normalization. -/
theorem unit_of_cutDensity {n d : ℕ} (hd : 0 < d) (v : Config n d → ℂ) (S : Finset (Fin n))
    (h : cutDensity v S = ((((d^S.card : ℕ) : ℂ)⁻¹)) • 1) : IsUnitState v := by
  have htrace := congrArg Matrix.trace h
  rw [cutDensity, trace_reduction, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
    localConfig_card] at htrace
  simp only [Function.comp_apply] at htrace
  rw [Equiv.sum_comp (cutEquiv S).symm (fun x => (Complex.normSq (v x) : ℂ))] at htrace
  have hq : (((d ^ S.card : ℕ) : ℂ)) ≠ 0 := by
    exact_mod_cast pow_ne_zero S.card hd.ne'
  rw [inv_mul_cancel₀ hq] at htrace
  exact_mod_cast htrace

/-- The constructive coupling lemma. The mother's retained-last-site
marginals are hypothesis data, not an asserted existence theorem. -/
theorem groupedCoupling_ame {J : Type*} [Fintype J] {n a q : ℕ}
    (ha : 0 < a) (hq : 0 < q) (φ : Config n q × Fin q → ℂ) (hφ : LastSiteUniform φ)
    (e : J ↪ Fin q) (u : J → Config n a → ℂ) (w : J → ℂ)
    (hu : CouplingEnsemble u w) : AME (groupedCoupling φ e u w) := by
  have hcut := groupedCoupling_cut hq φ hφ e u w hu
  have hcards : 0 < (Finset.univ.powersetCard (n/2) : Finset (Finset (Fin n))).card := by
    rw [Finset.card_powersetCard]
    exact Nat.choose_pos (by simp; omega)
  obtain ⟨S,hS⟩ := Finset.card_pos.mp hcards
  exact ⟨unit_of_cutDensity (Nat.mul_pos ha hq) _ S (hcut S (Finset.mem_powersetCard.mp hS).2), hcut⟩

#print axioms Vienna35.groupedCoupling_ame
end
end Vienna35
