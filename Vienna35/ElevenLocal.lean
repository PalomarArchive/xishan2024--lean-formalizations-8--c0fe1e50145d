module
public import Vienna35.ElevenLabels
public import Vienna35.ElevenUniform

@[expose] public section
namespace Vienna35.Eleven
noncomputable section
open scoped BigOperators Classical
open Matrix
set_option maxHeartbeats 1500000
local instance elevenLocalFin6DecEq : DecidableEq (Fin 6) := Classical.decEq _
local instance elevenLocalFin5DecEq : DecidableEq (Fin 5) := Classical.decEq _

def zmodPairEquivF4 : ZMod 2 × ZMod 2 ≃ F4 := {
    toFun x := ⟨x.1,x.2⟩
    invFun x := (x.re,x.im)
    left_inv := fun x => by cases x; rfl
    right_inv := fun x => by cases x; rfl }

instance : Fintype F4 := Fintype.ofEquiv _ zmodPairEquivF4

theorem card_F4 : Fintype.card F4 = 4 := by
  rw [Fintype.card_congr zmodPairEquivF4.symm, Fintype.card_prod, ZMod.card]

def splitTernary (A : List (Fin 11)) : (Fin 6 → F3) →+ (Fin 5 → F3) where
  toFun := (ma A).mulVec
  map_zero' := Matrix.mulVec_zero _
  map_add' := fun x y => Matrix.mulVec_add _ x y

def graphQuadratic {m : Nat} (index : Fin m → Fin 11) (x : Fin m → F4) : F4 :=
  ∑ i, ∑ j, if index i < index j then quaternaryG (index i) (index j) * x i * x j else 0

def localGraph (P : FieldPhase F4) (A : List (Fin 11)) (t : Fin 6 → F3) :
    (Fin 5 → F4) × (Fin 6 → F4) → ℂ :=
  splitGraphVector P ((2:ℂ)^11)⁻¹
    (fun x => graphQuadratic (retained A) x + dotProduct (beta t ∘ retained A) x)
    (graphQuadratic (traced A)) (fun x => (graphBlock A)ᵀ *ᵥ x) (beta t ∘ traced A)

def localState (P : FieldPhase F4) (A : List (Fin 11)) :
    ((Fin 5 → F3) × (Fin 5 → F4)) × ((Fin 6 → F3) × (Fin 6 → F4)) → ℂ :=
  coupledVector (fun _ => ((3:ℂ)^3)⁻¹)
    (fun t => basisBranch (splitTernary A t, mb A *ᵥ t)) (localGraph P A)

theorem localState_uniform_of_checks (P : FieldPhase F4) {A : List (Fin 11)}
    (hA : Function.Surjective (ma A).mulVec)
    (hG : Function.Injective (graphBlock A)ᵀ.mulVec)
    (hX : ∀ t s : Fin 6 → F3, t ≠ s → mb A *ᵥ t = mb A *ᵥ s →
      ∃ w : Fin 6 → F4, graphBlock A *ᵥ w = 0 ∧
        dotProduct (beta t ∘ traced A - beta s ∘ traced A) w ≠ 0)
    (a a' : (Fin 5 → F3) × (Fin 5 → F4)) :
    crossReduction (localState P A) (localState P A) a a' =
      if a = a' then (((12:ℂ)^5))⁻¹ else 0 := by
  have hdiag (t : Fin 6 → F3) (c c' : Fin 5 → F4) :
      crossReduction (localGraph P A t) (localGraph P A t) c c' =
        @ite ℂ (c = c') (Classical.propDecidable _) (((4:ℂ)^5))⁻¹ 0 := by
    unfold localGraph
    rw [graph_diagonal_of_injective _ _ _ _ _ _ hG]
    congr 1
    rw [Fintype.card_fun, Fintype.card_fin, card_F4]
    norm_num [star_inv₀, star_pow]
  have hzero (t s : Fin 6 → F3) (hne : t ≠ s) (he : mb A *ᵥ t = mb A *ᵥ s)
      (c c' : Fin 5 → F4) : crossReduction (localGraph P A t) (localGraph P A s) c c' = 0 := by
    obtain ⟨w,hw,hd⟩ := hX t s hne he
    exact graph_cross_zero_of_kernel _ _ _ _ _ _ _ _ w hw hd c c'
  unfold localState
  rw [balanced_graph_superposition (splitTernary A) hA _ _ _ _ hdiag hzero]
  · by_cases h : a = a' <;> simp [h,Fintype.card_fin,ZMod.card] <;> norm_num
  · rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    norm_num [star_inv₀, star_pow]

theorem localState_uniform (P : FieldPhase F4) {A : List (Fin 11)}
    (hc : checkCut A = true) (a a' : (Fin 5 → F3) × (Fin 5 → F4)) :
    crossReduction (localState P A) (localState P A) a a' =
      if a = a' then (((12:ℂ)^5))⁻¹ else 0 := by
  obtain ⟨hA,hG⟩ := checkCut_sound hc
  apply localState_uniform_of_checks P hA hG _ a a'
  intro t s hne he
  unfold checkCut at hc
  simp only [Bool.and_eq_true] at hc
  exact checkBranches_separates hc.2 hne he

#print axioms Vienna35.Eleven.localState_uniform
end
end Vienna35.Eleven
