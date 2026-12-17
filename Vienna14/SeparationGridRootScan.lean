module
public import Vienna14.RationalBracketSearch
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section
namespace Vienna14
open Polynomial

/-- Count-free executable rational grid scan. Grid vertices that are exact
roots are emitted as point brackets, while only strict sign changes emit
nondegenerate intervals. -/
def separationGridScan (p : ℚ[X]) (d : ℚ) (N : ℕ) : Finset (ℚ × ℚ) :=
  (((Finset.Icc (-(N:ℤ)) N).filter (fun (k : ℤ) => p.eval ((k:ℚ)*d) = 0)).image
    (fun (k : ℤ) => ((k:ℚ)*d,(k:ℚ)*d))) ∪
  (((Finset.Icc (-(N:ℤ)) ((N:ℤ)-1)).filter
    (fun (k : ℤ) => p.eval ((k:ℚ)*d)*p.eval (((k:ℚ)+1)*d)<0)).image
    (fun (k : ℤ) => ((k:ℚ)*d,((k:ℚ)+1)*d)))

/-- A certified separation bound replaces the exact number of real roots:
the scan covers every root and each emitted interval isolates one. -/
theorem separationGridScan_covers (p : ℚ[X]) (d : ℚ) (N : ℕ)
    (hd : 0 < d) (hsep : (p.map (Rat.castHom ℝ)).Separable) (δ : ℝ)
    (hδ : (d:ℝ) < δ)
    (hbound : ∀ x : ℝ, (p.map (Rat.castHom ℝ)).eval x = 0 → |x| ≤ (N:ℝ)*(d:ℝ))
    (hdist : ∀ x y : ℝ, (p.map (Rat.castHom ℝ)).eval x = 0 →
      (p.map (Rat.castHom ℝ)).eval y = 0 → x ≠ y → δ ≤ |x-y|) :
    ∀ x : ℝ, (p.map (Rat.castHom ℝ)).eval x = 0 →
      ∃ q ∈ separationGridScan p d N, x ∈ Set.Icc (q.1:ℝ) (q.2:ℝ) ∧
        ∀ y ∈ Set.Icc (q.1:ℝ) (q.2:ℝ), (p.map (Rat.castHom ℝ)).eval y = 0 → y=x := by
  let P := p.map (Rat.castHom ℝ)
  intro x hx
  let q := x/(d:ℝ)
  let k : ℤ := ⌊q⌋
  let a : ℚ := k*d
  let b : ℚ := ((k:ℚ)+1)*d
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hqlo : -(N:ℝ) ≤ q := by
    apply (le_div_iff₀ hd').mpr
    simpa only [neg_mul] using (abs_le.mp (hbound x hx)).1
  have hqhi : q ≤ (N:ℝ) :=
    (div_le_iff₀ hd').mpr (abs_le.mp (hbound x hx)).2
  have hklo : -(N:ℤ) ≤ k := by
    apply Int.le_floor.mpr
    push_cast
    exact hqlo
  have hav : (a:ℝ) = (k:ℝ)*(d:ℝ) := by push_cast [a]; rfl
  have hbv : (b:ℝ) = ((k:ℝ)+1)*(d:ℝ) := by push_cast [b]; rfl
  have Hlo : (a:ℝ) ≤ x := by
    rw [hav]
    exact (le_div_iff₀ hd').mp (Int.floor_le q)
  have Hhi : x < (b:ℝ) := by
    rw [hbv]
    exact (div_lt_iff₀ hd').mp (Int.lt_floor_add_one q)
  have ev (s : ℚ) : P.eval (s:ℝ) = ((p.eval s : ℚ):ℝ) :=
    Polynomial.eval_map_apply (p := p) (Rat.castHom ℝ) s
  rcases Hlo.eq_or_lt with Heq|Hlt
  · have hkhi : k ≤ N := by exact_mod_cast (Int.floor_le q).trans hqhi
    have hzero : p.eval a = 0 := by
      have HH : P.eval (a:ℝ) = 0 := Heq ▸ hx
      rw [ev] at HH
      exact_mod_cast HH
    refine ⟨(a,a),?_,⟨Heq.le,Heq.ge⟩,?_⟩
    · apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hklo,hkhi⟩,hzero⟩,rfl⟩
    · intro y hy _
      exact (le_antisymm hy.2 hy.1).trans Heq
  · have hkhi : k ≤ (N:ℤ)-1 := by
      have H : (k:ℝ) < N := by
        have HH := (lt_div_iff₀ hd').mpr (by rwa [hav] at Hlt)
        exact HH.trans_le hqhi
      have H' : k < N := by exact_mod_cast H
      omega
    have hunique : ∀ y ∈ Set.Icc (a:ℝ) (b:ℝ), P.eval y = 0 → y = x := by
      intro y hy hy'
      by_contra hn
      have Hwidth : (b:ℝ)-(a:ℝ) = d := by rw [hav,hbv]; ring
      have Hdistance : |y-x| ≤ (b:ℝ)-(a:ℝ) := by
        exact abs_le.mpr ⟨by linarith [hy.1,hy.2],by linarith [hy.1,hy.2]⟩
      exact (not_le_of_gt hδ) ((hdist y x hy' hx hn).trans (Hdistance.trans_eq Hwidth))
    have Hsign := simple_root_interval_opposite_signs P hsep x (a:ℝ) (b:ℝ) Hlt Hhi hx hunique
    rw [ev,ev] at Hsign
    have Hsign' : p.eval a * p.eval b < 0 := by exact_mod_cast Hsign
    refine ⟨(a,b),?_,⟨Hlt.le,Hhi.le⟩,hunique⟩
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hklo,hkhi⟩,Hsign'⟩,rfl⟩

end Vienna14
