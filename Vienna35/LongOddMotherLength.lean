module
public import Vienna35.LongOddMotherRetained
public import Vienna35.LongOddMotherCoordinates
public import Vienna35.LongOddMotherAntipodal
public import Vienna35.FiniteFieldPhase
public import Vienna35.GeneralOddRangeReduction

@[expose] public section
namespace Vienna35.LongOddMother
noncomputable section
open Matrix
open scoped BigOperators Matrix Classical

variable (K : Type) [Field K] [Fintype K] [DecidableEq K]

abbrev BorderedSite := Unit ⊕ Kˣ

def antipodalSites (D : Finset Kˣ) : Finset (BorderedSite K) :=
  D.map ⟨Sum.inr,Sum.inr_injective⟩

@[simp] theorem antipodalSites_card (D : Finset Kˣ) : (antipodalSites K D).card = D.card := by
  simp [antipodalSites]

@[simp] theorem antipodalSites_mem (D : Finset Kˣ) (x : Kˣ) :
    Sum.inr x ∈ antipodalSites K D ↔ x ∈ D := by simp [antipodalSites]

theorem antipodalSites_disjoint {D : Finset Kˣ} (hd : Disjoint D (D.image Neg.neg)) :
    Disjoint (antipodalSites K D) (antipodalSites K (D.image Neg.neg)) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  rcases i with ⟨⟩|i
  · simp [antipodalSites] at hi
  · exact Finset.disjoint_left.mp hd ((antipodalSites_mem K D i).mp hi)
      ((antipodalSites_mem K _ i).mp hj)

theorem card_borderedSites :
    Fintype.card (BorderedSite K) = Fintype.card K := by
  rw [Fintype.card_sum,Fintype.card_unit,Fintype.card_units]
  have hp : 0 < Fintype.card K := Fintype.card_pos
  omega

theorem field_two_ne_zero (hodd : ringChar K ≠ 2) : (2 : K) ≠ 0 := by
  intro h
  have hd : ringChar K ∣ 2 := (CharP.cast_eq_zero_iff K (ringChar K) 2).mp h
  exact hodd ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp hd |>.resolve_left
    (CharP.char_ne_one K (ringChar K)))

/-- S5.2 distance in the exact chart used by the physical code: only left
systematic antipodal positions are deleted. -/
def QuadraticDistance : Prop :=
  ∀ (α : K) [Fact (¬ IsSquare α)] (P : OddParentParameters K (OddParentQuadratic α)),
    P.α = α → ∀ D : Finset Kˣ, Disjoint D (D.image Neg.neg) →
    ∀ u : (BorderedSite K) → OddParentQuadratic α, u ≠ 0 →
    (∀ x ∈ D, parentFrob (K:=K) (u (.inr x)) = -u (.inr x)) →
    (∀ x ∈ D, parentFrob (K:=K) (u (.inr (-x))) = u (.inr (-x))) →
    Fintype.card K - D.card <
      (Finset.univ.filter (fun i : BorderedSite K =>
        i ∉ (antipodalSites K D ∪ antipodalSites K (D.image Neg.neg)) ∧ u i ≠ 0)).card +
      (Finset.univ.filter (fun j : BorderedSite K => (u ᵥ* P.matrix) j ≠ 0)).card

theorem frob_of_coordinate_one_zero {α : K} [Fact (¬ IsSquare α)]
    (hodd : ringChar K ≠ 2) (x : OddParentQuadratic α) (h : (oddParentCoordinates α x).1 = 0) :
    parentFrob (K := K) x = -x := by
  have hx : x = algebraMap K _ (oddParentCoordinates α x).2 * oddParentTheta α := by
    apply (oddParentCoordinates α).injective
    rw [oddParentCoordinates_theta]
    exact Prod.ext h rfl
  rw [hx,map_mul,parentFrob_fixed,oddParentTheta_frob α hodd,mul_neg]

theorem frob_of_coordinate_two_zero {α : K} [Fact (¬ IsSquare α)]
    (x : OddParentQuadratic α) (h : (oddParentCoordinates α x).2 = 0) :
    parentFrob (K := K) x = x := by
  have hx : x = algebraMap K _ (oddParentCoordinates α x).1 := by
    apply (oddParentCoordinates α).injective
    rw [oddParentCoordinates_scalar]
    exact Prod.ext rfl h
  rw [hx,parentFrob_fixed]

theorem long_length_from_quadratic_distance (hodd : ringChar K ≠ 2)
    (Pχ : FieldPhase K) (hdistance : QuadraticDistance K)
    (k : ℕ) (hlo : Fintype.card K+1 < 2*k) (hhi : k ≤ Fintype.card K) :
    ∃ v : Config (2*k) (Fintype.card K) → ℂ, AME v := by
  letI : DecidableEq (Unit ⊕ Kˣ) := fun a b => Classical.propDecidable (a=b)
  obtain ⟨α,hα⟩ := FiniteField.exists_nonsquare (F := K) hodd
  letI : Fact (¬ IsSquare α) := ⟨hα⟩
  obtain ⟨P,hP,_,_,hA⟩ := exists_oddParentQuadratic_parameters α hodd
  let r := Fintype.card K-k
  have hr : r ≤ (Fintype.card K-1)/2 := by dsimp [r]; omega
  obtain ⟨D,hD,hd⟩ := exists_antipodal_subset hodd r hr
  let Dp := antipodalSites K D
  let Dm := antipodalSites K (D.image Neg.neg)
  have hdm : Dm.card = r := by
    rw [show Dm = antipodalSites K (D.image Neg.neg) from rfl,antipodalSites_card,
      Finset.card_image_of_injective _ antipodal_neg_injective,hD]
  have hdp : Dp.card = r := (antipodalSites_card K D).trans hD
  have hdis : Disjoint Dp Dm := antipodalSites_disjoint K hd
  have hn : (surviving (Dp ∪ Dm)).card = 2*k := by
    rw [surviving_card,card_borderedSites,Finset.card_union_of_disjoint hdis,hdp,hdm]
    dsimp [r]
    omega
  let ι : Fin (2*k) ≃ ↥(surviving (Dp ∪ Dm)) :=
    (Fintype.equivFinOfCardEq (by simpa using hn)).symm
  have hA' : P.matrix * (P.matrix.map (parentFrob (K:=K)))ᵀ = -1 := by
    convert hA using 1
    ext i j
    by_cases hi : i = j <;> simp [Matrix.one_apply,hi]
  apply retained_code_ame (Fintype.card_pos : 0 < Fintype.card K)
    (Fintype.equivFin K).symm Pχ (field_two_ne_zero K hodd)
    (parentFrob (K := K)) P.matrix hA' (oddParentCoordinates α) (oddParentPairing α)
    (oddParentPairing_formula α hodd) Dp Dm hdis ι
  intro u hu
  have hu0 : u.val ≠ 0 := fun hz => hu (Subtype.ext hz)
  have hpos (x : Kˣ) (hx : x ∈ D) : parentFrob (K:=K) (u.val (.inr x)) = -u.val (.inr x) :=
    frob_of_coordinate_one_zero K hodd _ (constrainedInput_plus u ((antipodalSites_mem K D x).mpr hx))
  have hneg (x : Kˣ) (hx : x ∈ D) : parentFrob (K:=K) (u.val (.inr (-x))) = u.val (.inr (-x)) := by
    apply frob_of_coordinate_two_zero K
    apply constrainedInput_minus u
    · exact (antipodalSites_mem K _ _).mpr (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
    · intro hx'
      exact Finset.disjoint_left.mp hd ((antipodalSites_mem K _ _).mp hx')
        (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
  have H := hdistance α P hP D hd u.val hu0 hpos hneg
  rw [hD] at H
  have hk : (2*k)/2 = Fintype.card K-r := by dsimp [r]; omega
  rw [hk]
  convert H using 2 <;> try rfl
  all_goals first
    | apply congrArg Finset.card; ext i; simp [Dp,Dm]
    | congr 1 <;> apply congrArg Finset.card <;> ext i <;> simp [Dp,Dm]

theorem oddMotherDeep_of_distance
    (hD : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
      ringChar F ≠ 2 → QuadraticDistance F) : OddMotherDeep := by
  intro p e k hp hp2 he hk hlo hhi
  letI : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p e
  letI : Fintype F := Fintype.ofFinite _
  letI : DecidableEq F := Classical.decEq _
  have hc : Fintype.card F = p^e := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p e he.ne'
  have hodd : ringChar F ≠ 2 := by rwa [ringChar.eq F p]
  letI : Algebra (ZMod (ringChar F)) F := by
    rw [ringChar.eq F p]
    unfold F
    infer_instance
  rw [← hc] at hlo hhi ⊢
  exact long_length_from_quadratic_distance F hodd (finiteFieldPhase F) (hD F hodd) k hlo hhi

#print axioms long_length_from_quadratic_distance
#print axioms oddMotherDeep_of_distance
end
end Vienna35.LongOddMother
