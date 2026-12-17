module
public import Vienna14.OrderedRationalRootScan
@[expose] public section
namespace Vienna14
open Polynomial

theorem computable_gridCell_sound (p : ℚ[X]) (d : ℚ) (hd : 0 < d)
    (N : ℕ) (k : ℤ) (z : ℚ × ℚ) (hz : gridCellBracket p d N k = some z) :
    ∃ x : ℝ, x ∈ Set.Icc (z.1:ℝ) (z.2:ℝ) ∧ (p.map (Rat.castHom ℝ)).eval x = 0 := by
  let P := p.map (Rat.castHom ℝ)
  let a := (k:ℚ)*d
  let b := ((k:ℚ)+1)*d
  have ev (x : ℚ) : P.eval (x:ℝ) = (p.eval x:ℚ) := Polynomial.eval_map_apply (Rat.castHom ℝ) _
  change (if p.eval a = 0 then some (a,a)
    else if k < (N:ℤ) ∧ p.eval a*p.eval b < 0 then some (a,b) else none) = some z at hz
  split at hz
  · rename_i ha
    obtain rfl := (Option.some.inj hz).symm
    exact ⟨a,⟨le_rfl,le_rfl⟩,by rw [ev,ha]; norm_num⟩
  · split at hz
    · rename_i hsgn
      obtain rfl := (Option.some.inj hz).symm
      have hab : (a:ℝ) ≤ (b:ℝ) := by
        have hh : a ≤ b := by unfold a b; gcongr; linarith
        exact_mod_cast hh
      have hs : P.eval (a:ℝ)*P.eval (b:ℝ) < 0 := by rw [ev,ev]; exact_mod_cast hsgn.2
      rcases mul_neg_iff.mp hs with h|h
      · obtain ⟨x,hx,hzero⟩ := intermediate_value_Icc' hab P.continuous.continuousOn ⟨h.2.le,h.1.le⟩
        exact ⟨x,hx,hzero⟩
      · exact intermediate_value_Icc hab P.continuous.continuousOn ⟨h.1.le,h.2.le⟩
    · contradiction

theorem computable_gridCell_root_floor (p : ℚ[X]) (d : ℚ) (hd : 0 < d)
    (N : ℕ) (k : ℤ) (z : ℚ × ℚ) (hz : gridCellBracket p d N k = some z)
    (x : ℝ) (hx : x ∈ Set.Icc (z.1:ℝ) (z.2:ℝ))
    (hroot : (p.map (Rat.castHom ℝ)).eval x = 0) :
    ⌊x/(d:ℝ)⌋ = k := by
  let P := p.map (Rat.castHom ℝ)
  let a := (k:ℚ)*d
  let b := ((k:ℚ)+1)*d
  have ev (x : ℚ) : P.eval (x:ℝ) = (p.eval x:ℚ) := Polynomial.eval_map_apply (Rat.castHom ℝ) _
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have ha' : (a:ℝ) = (k:ℝ)*(d:ℝ) := by unfold a; push_cast; rfl
  have hb' : (b:ℝ) = ((k:ℝ)+1)*(d:ℝ) := by unfold b; push_cast; rfl
  change (if p.eval a = 0 then some (a,a)
    else if k < (N:ℤ) ∧ p.eval a*p.eval b < 0 then some (a,b) else none) = some z at hz
  split at hz
  · obtain rfl := (Option.some.inj hz).symm
    have he : x = (a:ℝ) := le_antisymm hx.2 hx.1
    rw [he,ha',mul_div_cancel_right₀ _ hd'.ne',Int.floor_intCast]
  · split at hz
    · rename_i hsgn
      obtain rfl := (Option.some.inj hz).symm
      have hxlt : x < (b:ℝ) := by
        apply lt_of_le_of_ne hx.2
        intro he
        rw [he,ev] at hroot
        have hz' : p.eval b = 0 := by exact_mod_cast hroot
        rw [hz',mul_zero] at hsgn
        exact (lt_irrefl _ hsgn.2)
      apply Int.floor_eq_iff.mpr
      refine ⟨(le_div_iff₀ hd').mpr (ha' ▸ hx.1),?_⟩
      apply (div_lt_iff₀ hd').mpr
      rw [← hb']
      exact hxlt
    · contradiction

def IsGridRoot (p : ℚ[X]) (b : ℚ × ℚ) (x : ℝ) : Prop :=
  x ∈ Set.Icc (b.1:ℝ) (b.2:ℝ) ∧ (p.map (Rat.castHom ℝ)).eval x = 0

theorem orderedGridScan_sound (p : ℚ[X]) (d : ℚ) (hd : 0 < d) (N : ℕ) :
    ∀ b ∈ orderedGridScan p d N, ∃ x, IsGridRoot p b x := by
  intro b hb
  unfold orderedGridScan at hb
  obtain ⟨k,_,hk⟩ := List.mem_filterMap.mp hb
  exact computable_gridCell_sound p d hd N _ b hk

theorem orderedGridScan_roots_strictly_in_order (p : ℚ[X]) (d : ℚ) (hd : 0 < d) (N : ℕ) :
    (orderedGridScan p d N).Pairwise
      (fun b c => ∀ x y, IsGridRoot p b x → IsGridRoot p c y → x < y) := by
  unfold orderedGridScan
  apply List.pairwise_filterMap.mpr
  apply List.pairwise_map.mpr
  have H : (List.range (2*N+1)).Pairwise (fun i j => i < j) := List.pairwise_lt_range
  apply H.imp
  intro i j hij b hb c hc x y hx hy
  have he₁ := computable_gridCell_root_floor p d hd N _ b hb x hx.1 hx.2
  have he₂ := computable_gridCell_root_floor p d hd N _ c hc y hy.1 hy.2
  by_contra! hxy
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hf := Int.floor_mono (div_le_div_of_nonneg_right hxy hd'.le)
  rw [he₁,he₂] at hf
  change (j:ℤ)-(N:ℤ) ≤ (i:ℤ)-(N:ℤ) at hf
  omega

theorem executableSingleGridStep_pos (p : ℚ[X]) (hp : p.Separable) (ε : ℚ) (hε : 0 < ε) :
    0 < executableSingleGridStep p hp ε := by
  obtain ⟨S,B,_,he⟩ := executableSingleGridStep_spec p hp ε
  rw [he]
  unfold rationalBezoutStep rationalBezoutGap
  apply lt_min hε
  have ha : 0 ≤ rationalMonicRadius p := by unfold rationalMonicRadius rationalPolyBound; positivity
  unfold rationalPolyBound rationalSecondDerivativeBound
  positivity

theorem executableOrderedRootIsolation_sound (p : ℚ[X]) (hp : p.Separable)
    (ε : ℚ) (hε : 0 < ε) :
    ∀ b ∈ executableOrderedRootIsolation p hp ε, ∃ x, IsGridRoot p b x :=
  orderedGridScan_sound p _ (executableSingleGridStep_pos p hp ε hε) _

theorem executableOrderedRootIsolation_roots_strictly_in_order (p : ℚ[X]) (hp : p.Separable)
    (ε : ℚ) (hε : 0 < ε) :
    (executableOrderedRootIsolation p hp ε).Pairwise
      (fun b c => ∀ x y, IsGridRoot p b x → IsGridRoot p c y → x < y) :=
  orderedGridScan_roots_strictly_in_order p _ (executableSingleGridStep_pos p hp ε hε) _

theorem executableOrderedRootIsolation_length (p : ℚ[X]) (hp : p.Separable)
    (ε : ℚ) (hε : 0 < ε) :
    (executableOrderedRootIsolation p hp ε).length ≤ p.natDegree := by
  classical
  let P := p.map (Rat.castHom ℝ)
  let L := executableOrderedRootIsolation p hp ε
  have hp0 := hp.map (f := Rat.castHom ℝ)
  have hs := executableOrderedRootIsolation_sound p hp ε hε
  have ho := executableOrderedRootIsolation_roots_strictly_in_order p hp ε hε
  let x (i : Fin L.length) := Classical.choose (hs L[i] (List.getElem_mem i.isLt))
  have hx (i : Fin L.length) : IsGridRoot p L[i] (x i) :=
    Classical.choose_spec (hs L[i] (List.getElem_mem i.isLt))
  let F (i : Fin L.length) : P.roots.toFinset :=
    ⟨x i,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0.ne_zero).mpr (hx i).2)⟩
  have hF : Function.Injective F := by
    intro i j he
    by_contra hn
    have he' := congrArg Subtype.val he
    have aux (i j : Fin L.length) (h : i < j) : x i < x j :=
      List.pairwise_iff_getElem.mp ho i j _ _ h _ _ (hx i) (hx j)
    rcases lt_or_gt_of_ne hn with h|h
    · exact (ne_of_lt (aux i j h)) he'
    · exact (ne_of_lt (aux j i h)) he'.symm
  have h := Fintype.card_le_of_injective F hF
  change L.length ≤ p.natDegree
  apply ((show L.length ≤ P.roots.toFinset.card by simpa using h).trans
    ((Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P))).trans
  exact (Polynomial.natDegree_map_eq_of_injective (Rat.castHom ℝ).injective p).le

#print axioms executableOrderedRootIsolation_length
#print axioms executableOrderedRootIsolation_sound
#print axioms executableOrderedRootIsolation_roots_strictly_in_order
end Vienna14
