module
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace Vienna35.LongOddMother
open Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

theorem antipodal_unit_ne (hodd : ringChar K ≠ 2) (x : Kˣ) : x ≠ -x := by
  intro h
  have hc : (x : K) = -(x : K) :=
    congrArg (fun u : Kˣ => (u : K)) h
  have hz : (2 : K) * (x : K) = 0 := by
    rw [two_mul]
    conv_lhs => arg 1; rw [hc]
    simp
  have h2 : (2 : K) ≠ 0 := fun h => hodd (CharP.ringChar_of_prime_eq_zero Nat.prime_two h)
  exact (mul_ne_zero h2 (Units.ne_zero x)) hz

theorem antipodal_neg_injective : Function.Injective (fun x : Kˣ => -x) :=
  fun _ _ h => neg_injective h

theorem antipodal_half_set (hodd : ringChar K ≠ 2) :
    ∃ D : Finset Kˣ, D.card = (Fintype.card K - 1)/2 ∧
      Disjoint D (D.image Neg.neg) ∧ D ∪ D.image Neg.neg = univ := by
  classical
  let e := Fintype.equivFin Kˣ
  let P : Kˣ → Prop := fun x => e x < e (-x)
  let D : Finset Kˣ := univ.filter P
  have hm (x : Kˣ) : x ∈ D ↔ e x < e (-x) := by simp [D,P]
  have hd : Disjoint D (D.image Neg.neg) := by
    rw [Finset.disjoint_left]
    intro x hx hn
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hn
    have hp := (hm _).mp hx
    have hq := (hm _).mp hy
    exact (lt_asymm hq) (by simpa using hp)
  have hu : D ∪ D.image Neg.neg = univ := by
    ext x
    simp only [mem_union,mem_univ,iff_true]
    rcases lt_or_gt_of_ne (e.injective.ne (antipodal_unit_ne hodd x)) with h | h
    · exact Or.inl ((hm _).mpr h)
    · exact Or.inr (mem_image.mpr ⟨-x,(hm _).mpr (by simpa using h),neg_neg x⟩)
  have hc := card_union_of_disjoint hd
  rw [hu,card_univ,card_image_of_injective _ antipodal_neg_injective,Fintype.card_units] at hc
  exact ⟨D,by omega,hd,hu⟩

theorem exists_antipodal_subset (hodd : ringChar K ≠ 2) (r : ℕ)
    (hr : r ≤ (Fintype.card K-1)/2) :
    ∃ D : Finset Kˣ, D.card = r ∧ Disjoint D (D.image Neg.neg) := by
  classical
  obtain ⟨S,hS,hd,_⟩ := antipodal_half_set hodd
  obtain ⟨D,hDS,hD⟩ := exists_subset_card_eq (s:=S) (hS ▸ hr)
  exact ⟨D,hD,Disjoint.mono hDS (image_subset_image hDS) hd⟩

def antipodalSupport (D : Finset Kˣ) : Finset Kˣ := D ∪ D.image Neg.neg

@[simp] theorem mem_antipodalSupport (D : Finset Kˣ) (x : Kˣ) :
    x ∈ antipodalSupport D ↔ x ∈ D ∨ -x ∈ D := by
  simp only [antipodalSupport,mem_union,mem_image]
  constructor
  · rintro (h|⟨y,hy,rfl⟩)
    · exact Or.inl h
    · exact Or.inr (by simpa using hy)
  · rintro (h|h)
    · exact Or.inl h
    · exact Or.inr ⟨-x,h,neg_neg x⟩

theorem antipodalSupport_card (D : Finset Kˣ) (hd : Disjoint D (D.image Neg.neg)) :
    (antipodalSupport D).card = 2*D.card := by
  unfold antipodalSupport
  rw [card_union_of_disjoint hd,card_image_of_injective _ antipodal_neg_injective,two_mul]

def antipodalToSupport (D : Finset Kˣ) (v : Bool × ↥D) : ↥(antipodalSupport D) :=
  ⟨if v.1 then -v.2.val else v.2.val, by
    apply (mem_antipodalSupport _ _).mpr
    cases v.1 <;> simpa using v.2.property⟩

theorem antipodalToSupport_bijective (D : Finset Kˣ) (hd : Disjoint D (D.image Neg.neg)) :
    Function.Bijective (antipodalToSupport D) := by
  constructor
  · rintro ⟨p,u⟩ ⟨q,v⟩ h
    have h0 := congrArg Subtype.val h
    have hx (x : ↥D) : -(x : Kˣ) ∈ D.image Neg.neg := mem_image.mpr ⟨x,x.property,rfl⟩
    have H := Finset.disjoint_left.mp hd
    cases p <;> cases q
    · have he : u = v := Subtype.ext h0
      simp [he]
    · have he : (u : Kˣ) = -(v : Kˣ) := h0
      exact False.elim (H u.property (he ▸ hx v))
    · have he : -(u : Kˣ) = (v : Kˣ) := h0
      exact False.elim (H v.property (he ▸ hx u))
    · have he : u = v := Subtype.ext (neg_injective h0)
      simp [he]
  · rintro ⟨x,hx⟩
    rcases (mem_antipodalSupport D x).mp hx with h | h
    · exact ⟨(false,⟨x,h⟩),rfl⟩
    · exact ⟨(true,⟨-x,h⟩),Subtype.ext (neg_neg x)⟩

noncomputable def antipodalChart (D : Finset Kˣ) (hd : Disjoint D (D.image Neg.neg)) :
    Bool × ↥D ≃ ↥(antipodalSupport D) :=
  Equiv.ofBijective _ (antipodalToSupport_bijective D hd)

@[simp] theorem antipodalChart_apply_false (D : Finset Kˣ) (hd : Disjoint D (D.image Neg.neg)) (x : ↥D) :
    ((antipodalChart D hd (false,x)) : Kˣ) = x := rfl

@[simp] theorem antipodalChart_apply_true (D : Finset Kˣ) (hd : Disjoint D (D.image Neg.neg)) (x : ↥D) :
    ((antipodalChart D hd (true,x)) : Kˣ) = -x := rfl

#print axioms exists_antipodal_subset
#print axioms antipodalChart
end Vienna35.LongOddMother