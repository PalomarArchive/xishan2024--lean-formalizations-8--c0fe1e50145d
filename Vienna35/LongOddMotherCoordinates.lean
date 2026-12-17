module
public import Vienna35.LongOddMotherQuadratic

@[expose] public section
namespace Vienna35.LongOddMother
open scoped Matrix BigOperators

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable (α : K) [hα : Fact (¬ IsSquare α)]
local notation "E" => OddParentQuadratic α
local notation "ι" => algebraMap K E
local notation "θ" => oddParentTheta α

theorem oddParentTheta_not_in_base : ∀ a : K, θ ≠ ι a := by
  intro a ha
  have h := oddParentTheta_square α
  rw [ha,← map_pow] at h
  exact hα.out ⟨a,by simpa [pow_two] using ((algebraMap K E).injective h).symm⟩

noncomputable def oddParentCompose : K × K →+ E where
  toFun v := ι v.1 + ι v.2 * θ
  map_zero' := by simp
  map_add' := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    change ι (a+c) + ι (b+d)*θ = (ι a + ι b*θ) + (ι c + ι d*θ)
    simp only [map_add]
    ring

@[simp] theorem oddParentCompose_apply (x y : K) : oddParentCompose α (x,y) = ι x + ι y*θ := rfl

theorem oddParentCompose_inj : Function.Injective (oddParentCompose α) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  rw [oddParentCompose_apply,oddParentCompose_apply] at h
  by_cases he : b=d
  · subst d
    have hinj := (algebraMap K E).injective (add_right_cancel h)
    subst c
    rfl
  · exfalso
    apply oddParentTheta_not_in_base α ((c-a)/(b-d))
    have hbd : (ι (b-d) : E) ≠ 0 :=
      (map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).mpr (sub_ne_zero.mpr he)
    rw [map_div₀]
    apply (eq_div_iff hbd).mpr
    simp only [map_sub]
    linear_combination h

theorem oddParentCompose_bij : Function.Bijective (oddParentCompose α) := by
  have hc : Fintype.card E = Fintype.card K ^ 2 := by
    rw [Module.card_eq_pow_finrank (K:=K),oddParentQuadratic_finrank]
  have hcard : Fintype.card (K × K) = Fintype.card E := by
    rw [Fintype.card_prod,hc,pow_two]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨oddParentCompose_inj α,hcard⟩

noncomputable def oddParentCoordinates : E ≃+ (K × K) :=
  (AddEquiv.ofBijective (oddParentCompose α) (oddParentCompose_bij α)).symm

noncomputable def oddParentPairing : E →+ K where
  toFun x := -(oddParentCoordinates α x).2
  map_zero' := by rw [map_zero]; simp
  map_add' := by
    intro x y; rw [map_add]; exact neg_add _ _

@[simp] theorem oddParentCoordinates_compose (a : K × K) :
    oddParentCoordinates α (oddParentCompose α a) = a :=
  (oddParentCoordinates α).apply_symm_apply a

@[simp] theorem oddParentCompose_coordinates (a : E) :
    oddParentCompose α (oddParentCoordinates α a) = a :=
  (oddParentCoordinates α).symm_apply_apply a

@[simp] theorem oddParentCoordinates_scalar (x : K) :
    oddParentCoordinates α (ι x) = (x,0) := by
  simpa using oddParentCoordinates_compose α (x,0)

@[simp] theorem oddParentCoordinates_theta (y : K) :
    oddParentCoordinates α (ι y * θ) = (0,y) := by
  simpa using oddParentCoordinates_compose α (0,y)

theorem oddParentPairing_formula (hodd : ringChar K ≠ 2) (x y : E) :
    oddParentPairing α (x * parentFrob (K:=K) y) =
    (oddParentCoordinates α y).2 * (oddParentCoordinates α x).1 -
      (oddParentCoordinates α x).2 * (oddParentCoordinates α y).1 := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (oddParentCompose_bij α).surjective x
  obtain ⟨⟨c,d⟩,rfl⟩ := (oddParentCompose_bij α).surjective y
  have he :
      oddParentCompose α (a,b) * parentFrob (K:=K) (oddParentCompose α (c,d)) =
        oddParentCompose α (a*c-α*(b*d), b*c-a*d) := by
    simp only [oddParentCompose_apply,map_add,map_mul,map_sub,parentFrob_fixed,oddParentTheta_frob α hodd]
    calc
      _ = ι a*ι c - (θ^2)*(ι b*ι d) + (ι b*ι c-ι a*ι d)*θ := by ring
      _ = _ := by rw [oddParentTheta_square α]
  rw [he]
  simp only [oddParentPairing,AddMonoidHom.coe_mk,ZeroHom.coe_mk,oddParentCoordinates_compose]
  ring

#print axioms oddParentCoordinates
#print axioms oddParentPairing_formula
end Vienna35.LongOddMother