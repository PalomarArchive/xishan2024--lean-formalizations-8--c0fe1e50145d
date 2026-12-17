module
public import Vienna14.RationalSignBisection
public import Vienna14.SimpleRootBrackets
public import Mathlib.Data.Finset.Powerset

@[expose] public section
namespace Vienna14
open Polynomial

/-- Numerator and positive denominator both have magnitude at most B. -/
def rootSearchRationals (B : ℕ) : Finset ℚ :=
  ((Finset.Icc (-(B:ℤ)) B).product (Finset.Icc (1:ℕ) B)).image
    (fun a => (a.1:ℚ)/(a.2:ℚ))

def RootSearchBracket := ℚ × ℚ

/-- Enumerate strict sign brackets of prescribed maximum width. -/
def rootSearchBrackets (p : ℚ[X]) (ε : ℚ) (B : ℕ) : Finset (ℚ × ℚ) :=
  ((rootSearchRationals B).product (rootSearchRationals B)).filter
    (fun q => q.1 ≤ q.2 ∧ q.2-q.1 ≤ ε ∧ p.eval q.1 * p.eval q.2 < 0)

/-- Finite search over mutually disjoint certificates of the given size. -/
def rootSearchFamilies (p : ℚ[X]) (r : ℕ) (ε : ℚ) (B : ℕ) :
    Finset (Finset (ℚ × ℚ)) :=
  ((rootSearchBrackets p ε B).powersetCard r).filter (fun F =>
    ∀ a ∈ F, ∀ b ∈ F, a = b ∨ a.2 < b.1 ∨ b.2 < a.1)

theorem rootSearchRationals_mem {q : ℚ} {B : ℕ}
    (hn : q.num.natAbs ≤ B) (hd : q.den ≤ B) : q ∈ rootSearchRationals B := by
  unfold rootSearchRationals
  refine Finset.mem_image.mpr ⟨(q.num,q.den), Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩
  · rw [Finset.mem_Icc]
    have H : (q.num.natAbs : ℤ) ≤ B := by exact_mod_cast hn
    exact ⟨by omega,by omega⟩
  · exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero q.den_ne_zero,hd⟩
  · exact Rat.num_div_den q

theorem rootSearchFamily_sound (p : ℚ[X]) (r : ℕ) (ε : ℚ) (B : ℕ)
    (F : Finset (ℚ × ℚ)) (hF : F ∈ rootSearchFamilies p r ε B)
    [Fintype {x : ℝ // (p.map (Rat.castHom ℝ)).eval x = 0}]
    (hr : r = Fintype.card {x : ℝ // (p.map (Rat.castHom ℝ)).eval x = 0}) :
    ∀ x : ℝ, (p.map (Rat.castHom ℝ)).eval x = 0 →
      ∃! q : F, x ∈ Set.Icc (q.1.1 : ℝ) (q.1.2 : ℝ) := by
  have hdata := Finset.mem_filter.mp hF
  have hcard := Finset.mem_powersetCard.mp hdata.1
  have H (q : F) := Finset.mem_filter.mp (hcard.1 q.2)
  have hl (q : F) : q.1.1 ≤ q.1.2 := (H q).2.1
  have hs (q : F) :
      (p.map (Rat.castHom ℝ)).eval (q.1.1 : ℝ) *
        (p.map (Rat.castHom ℝ)).eval (q.1.2 : ℝ) < 0 := by
    have evalCast (a : ℚ) : (p.map (Rat.castHom ℝ)).eval (a:ℝ) = ((p.eval a : ℚ) : ℝ) :=
      Polynomial.eval_map_apply (p := p) (Rat.castHom ℝ) a
    rw [evalCast,evalCast]
    exact_mod_cast (H q).2.2.2
  have hd : Pairwise (fun i j : F =>
      Disjoint (Set.Icc (i.1.1 : ℝ) (i.1.2 : ℝ)) (Set.Icc (j.1.1 : ℝ) (j.1.2 : ℝ))) := by
    intro i j hij
    rcases hdata.2 i.1 i.2 j.1 j.2 with h|h|h
    · exact False.elim (hij (Subtype.ext h))
    · apply Set.disjoint_left.mpr
      intro x h1 h2
      have hs : (i.1.2 : ℝ) < (j.1.1 : ℝ) := by exact_mod_cast h
      exact (not_le_of_gt hs) (h2.1.trans h1.2)
    · apply Set.disjoint_left.mpr
      intro x h1 h2
      have hs : (j.1.2 : ℝ) < (i.1.1 : ℝ) := by exact_mod_cast h
      exact (not_le_of_gt hs) (h1.1.trans h2.2)
  have hc : Fintype.card F = Fintype.card {x : ℝ // (p.map (Rat.castHom ℝ)).eval x = 0} := by
    rw [Fintype.card_coe,hcard.2,hr]
  exact sign_brackets_certify_all_roots_of_exact_card _ (fun i : F => i.val.1)
    (fun i : F => i.val.2) hl hs hd hc


theorem rootSearchFamilies_eventually_succeeds (p : ℚ[X]) (ε : ℚ) (hε : 0 < ε)
    (hsep : (p.map (Rat.castHom ℝ)).Separable)
    [Fintype {x : ℝ // (p.map (Rat.castHom ℝ)).eval x = 0}] :
    let S := {x : ℝ // (p.map (Rat.castHom ℝ)).eval x = 0}
    ∃ B : ℕ, ∀ B' ≥ B, (rootSearchFamilies p (Fintype.card S) ε B').Nonempty := by
  classical
  intro S
  let P := p.map (Rat.castHom ℝ)
  obtain ⟨l,r,H,hd⟩ := separable_roots_have_rational_sign_brackets P hsep
    (ε:ℝ) (by exact_mod_cast hε)
  let f : S → ℚ × ℚ := fun x => (l x,r x)
  let F := Finset.univ.image f
  let sz (q : ℚ) := q.num.natAbs + q.den
  let B := ∑ x : S, (sz (l x) + sz (r x))
  have hm (x : S) : sz (l x) + sz (r x) ≤ B :=
    Finset.single_le_sum (f := fun i => sz (l i) + sz (r i)) (fun i _ => Nat.zero_le _) (Finset.mem_univ x)
  have hfi : Function.Injective f := by
    intro i j hij
    by_contra hn
    have H1 := H i
    have H2 := H j
    have hl : l i = l j := congrArg Prod.fst hij
    have hr : r i = r j := congrArg Prod.snd hij
    exact (Set.disjoint_left.mp (hd hn) ⟨H1.1.le,H1.2.1.le⟩)
      ⟨by rw [← hl]; exact H1.1.le,by rw [← hr]; exact H1.2.1.le⟩
  refine ⟨B,fun B' hBB => ⟨F, Finset.mem_filter.mpr ⟨?_,?_⟩⟩⟩
  · apply Finset.mem_powersetCard.mpr
    refine ⟨?_,by rw [Finset.card_image_of_injective _ hfi,Finset.card_univ]⟩
    intro q hq
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hq
    have hn := (hm x).trans hBB
    dsimp [sz] at hn
    have HF := H x
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩
    · exact rootSearchRationals_mem (q := l x) (by omega) (by omega)
    · exact rootSearchRationals_mem (q := r x) (by omega) (by omega)
    · have hlr : (l x : ℝ) ≤ (r x : ℝ) := (HF.1.trans HF.2.1).le
      have hw : (r x : ℝ) - (l x : ℝ) ≤ (ε:ℝ) := HF.2.2.1.le
      have hs : P.eval (l x : ℝ) * P.eval (r x : ℝ) < 0 := HF.2.2.2
      have E (a : ℚ) : P.eval (a:ℝ) = ((p.eval a : ℚ) : ℝ) :=
        Polynomial.eval_map_apply (p := p) (Rat.castHom ℝ) a
      rw [E,E] at hs
      exact ⟨by exact_mod_cast hlr,by exact_mod_cast hw,by exact_mod_cast hs⟩
  · intro u hu v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    by_cases e : i=j
    · exact Or.inl (congrArg f e)
    · right
      have HI := H i
      have HJ := H j
      by_contra! h
      have hl : (l j : ℝ) ≤ (r i : ℝ) := by exact_mod_cast h.1
      have hr : (l i : ℝ) ≤ (r j : ℝ) := by exact_mod_cast h.2
      have hi : (l i : ℝ) ≤ (r i : ℝ) := (HI.1.trans HI.2.1).le
      have hj : (l j : ℝ) ≤ (r j : ℝ) := (HJ.1.trans HJ.2.1).le
      exact (Set.disjoint_left.mp (hd e)
        (show max (l i : ℝ) (l j : ℝ) ∈ Set.Icc (l i : ℝ) (r i : ℝ) from
          ⟨le_max_left _ _,max_le hi hl⟩))
        (show max (l i : ℝ) (l j : ℝ) ∈ Set.Icc (l j : ℝ) (r j : ℝ) from
          ⟨le_max_right _ _,max_le hr hj⟩)

end Vienna14
