module
public import Vienna35.LongOddMotherParent
public import Vienna35.LongOddMotherAntipodal

@[expose] public section
namespace Vienna35.LongOddMother
open Finset

variable {K E : Type*} [Field K] [Fintype K] [DecidableEq K] [Field E]
  [DecidableEq E] [Algebra K E]

def embeddedUnit (x : Kˣ) : E := algebraMap K E (x : K)

theorem embeddedUnit_injective : Function.Injective (embeddedUnit (K:=K) (E:=E)) :=
  fun _ _ h => Units.ext ((algebraMap K E).injective h)

@[simp] theorem embeddedUnit_neg (x : Kˣ) :
    embeddedUnit (E:=E) (-x) = -embeddedUnit x := by simp [embeddedUnit]

theorem embeddedUnit_ne_zero (x : Kˣ) : embeddedUnit (E:=E) x ≠ 0 :=
  (map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).mpr (Units.ne_zero x)

def embeddedBaseUnits : Finset E := (univ : Finset Kˣ).image (embeddedUnit (E:=E))

@[simp] theorem embeddedUnit_mem (x : Kˣ) : embeddedUnit (E:=E) x ∈ embeddedBaseUnits (K:=K) :=
  mem_image.mpr ⟨x,mem_univ _,rfl⟩

noncomputable def embeddedUnitChart : Kˣ ≃ ↥(embeddedBaseUnits (K:=K) (E:=E)) :=
  Equiv.ofBijective (fun x => ⟨embeddedUnit x,embeddedUnit_mem x⟩)
    ⟨fun _ _ h => embeddedUnit_injective (congrArg Subtype.val h), by
      rintro ⟨x,hx⟩
      obtain ⟨u,_,hu⟩ := mem_image.mp hx
      exact ⟨u,Subtype.ext hu⟩⟩

@[simp] theorem embeddedUnitChart_val (x : Kˣ) :
    (embeddedUnitChart (E:=E) x).val = algebraMap K E (x : K) := rfl

def embeddedBaseNeg (x : ↥(embeddedBaseUnits (K:=K) (E:=E))) :
    ↥(embeddedBaseUnits (K:=K) (E:=E)) :=
  ⟨-x.val, by
    obtain ⟨u,hu⟩ := (embeddedUnitChart (K:=K) (E:=E)).surjective x
    rw [← hu]
    change -embeddedUnit (E:=E) u ∈ embeddedBaseUnits (K:=K)
    rw [← embeddedUnit_neg]
    exact embeddedUnit_mem (-u)⟩

@[simp] theorem embeddedUnitChart_neg (x : Kˣ) :
    embeddedUnitChart (E:=E) (-x) = embeddedBaseNeg (embeddedUnitChart x) :=
  Subtype.ext (show embeddedUnit (E:=E) (-x) = -embeddedUnit x from embeddedUnit_neg x)

theorem embeddedBaseUnits_ne_zero (x : ↥(embeddedBaseUnits (K:=K) (E:=E))) : x.val ≠ 0 := by
  obtain ⟨u,hu⟩ := (embeddedUnitChart (K:=K) (E:=E)).surjective x
  rw [← hu]
  exact embeddedUnit_ne_zero u

theorem embeddedBaseUnits_fixed [Fintype E] (x : ↥(embeddedBaseUnits (K:=K) (E:=E))) :
    parentFrob (K:=K) x.val = x.val := by
  obtain ⟨u,hu⟩ := (embeddedUnitChart (K:=K) (E:=E)).surjective x
  rw [← hu,embeddedUnitChart_val]
  exact parentFrob_fixed (u:K)

noncomputable def embeddedParentChart :
    (Unit ⊕ Kˣ) ≃ Option ↥(embeddedBaseUnits (K:=K) (E:=E)) where
  toFun
    | .inl _ => none
    | .inr x => some (embeddedUnitChart x)
  invFun
    | none => .inl ()
    | some y => .inr (embeddedUnitChart.symm y)
  left_inv := by
    rintro (⟨⟩|x) <;> simp
  right_inv := by
    rintro (_|x)
    · rfl
    · simp

@[simp] theorem embeddedParentChart_border (u : Unit) :
    embeddedParentChart (K:=K) (E:=E) (.inl u) = none := rfl

@[simp] theorem embeddedParentChart_core (x : Kˣ) :
    embeddedParentChart (E:=E) (.inr x) = some (embeddedUnitChart x) := rfl

@[simp] theorem mem_embeddedUnit_image (D : Finset Kˣ) (x : Kˣ) :
    embeddedUnit (E:=E) x ∈ D.image (embeddedUnit (E:=E)) ↔ x ∈ D := by
  simp [mem_image,embeddedUnit_injective.eq_iff]

@[simp] theorem mem_embedded_antipodal_support (D : Finset Kˣ) (x : Kˣ) :
    (embeddedUnitChart (E:=E) x).val ∈ (antipodalSupport D).image (embeddedUnit (E:=E)) ↔
      x ∈ D ∨ -x ∈ D :=
  (mem_embeddedUnit_image (E:=E) _ _).trans (mem_antipodalSupport D x)

#print axioms embeddedUnitChart
#print axioms embeddedUnitChart_neg
#print axioms embeddedBaseUnits_fixed
#print axioms embeddedParentChart
#print axioms mem_embedded_antipodal_support
end Vienna35.LongOddMother