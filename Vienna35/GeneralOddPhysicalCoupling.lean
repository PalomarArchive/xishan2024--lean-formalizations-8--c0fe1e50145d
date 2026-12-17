module
public import Vienna35.GeneralOddGraphPhysical

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical
open Matrix

variable {I : Type} [Fintype I] {F : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (F i)]
variable {n a : ℕ}

theorem graphBalanced_diag_scalar {J : Type} (e : Fin a ≃ ∀ i,F i)
    (P : ∀ i, FieldPhase (F i)) (G : ∀ i, Fin n → Fin n → F i)
    (z : J → GraphLabels n F) (S : GraphBalancedCut n) :
    (∏ i, ((graphBalancedState P G z S i).norm * star (graphBalancedState P G z S i).norm *
      (Fintype.card ({j : Fin n // j ∉ S.val} → F i) : ℂ))) = (a : ℂ)^(n-S.val.card) := by
  have hC : Fintype.card {j : Fin n // j ∉ S.val} = n-S.val.card := by
    simp [Fintype.card_subtype_compl]
  have he : ∏ i, Fintype.card (F i) = a := by
    simpa only [Fintype.card_fin,Fintype.card_pi] using (Fintype.card_congr e).symm
  simp only [graphBalancedState,star_one,one_mul,Fintype.card_fun,hC, Nat.cast_pow]
  rw [Finset.prod_pow, ← Nat.cast_prod, he]

theorem graphCompressedCoupling (ha : 0 < a) (e : Fin a ≃ ∀ i,F i)
    (P : ∀ i, FieldPhase (F i)) (G : ∀ i, Fin n → Fin n → F i)
    (hG : ∀ i s t, G i s t = G i t s) :
    ∃ R ≤ (∑ S : GraphBalancedCut n,
        ((∏ i, Fintype.card (CutKer (graphBalancedMatrix G S i))) - 1)) + 1,
      ∃ (u : Fin R → Config n a → ℂ) (W : Fin R → ℂ), CouplingEnsemble u W := by
  obtain ⟨R,hR,f,w,hpos,htot,hphase⟩ := compressed_graph_labels (graphBalancedMatrix G) P
  let N : ℝ := (a : ℝ)^n
  let W (j : Fin R) : ℂ := sqrtMass (w j / N)
  let v (j : Fin R) := graphPhysicalProduct e P G (f j)
  have hN : 0 < N := by dsimp [N]; positivity
  refine ⟨R,hR,v,W,?_⟩
  intro S hS x y
  let T : GraphBalancedCut n := ⟨S,hS⟩
  let D := graphBalancedState P G f T
  have htot' : ∑ j, (w j : ℂ) = 1 := by exact_mod_cast htot
  have hc (d : ∀ i, ↥T.val → F i) (hd : ∀ i, (D i).cut *ᵥ d i = 0)
      (hne : ∃ i, d i ≠ 0) :
      (∑ j, (w j : ℂ) * ∏ i, (D i).phase.χ (dotProduct ((D i).za j) (d i))) = 0 :=
    hphase T (fun i => ⟨d i,hd i⟩) hne
  have hweight (j : Fin R) : W j * star (W j) = (N : ℂ)⁻¹ * (w j : ℂ) := by
    dsimp only [W]
    rw [sqrtMass_sq _ (div_nonneg (hpos j).le hN.le),Complex.ofReal_div,div_eq_mul_inv,mul_comm]
  have hphysical (j : Fin R) :
      cutCross (v j) (v j) S x y =
      ∏ i, crossReduction ((D i).state j) ((D i).state j) ((graphSiteChart e x) i) ((graphSiteChart e y) i) :=
    graphPhysicalProduct_cross e P G hG f j T x y
  have hsum := graphPi_uniform_decEq D (fun j => (w j : ℂ)) htot' hc (graphSiteChart e x) (graphSiteChart e y)
  have hdia := graphBalanced_diag_scalar e P G f T
  change (∏ i, ((D i).norm * star (D i).norm * (Fintype.card ({j : Fin n // j ∉ S} → F i) : ℂ))) =
    (a : ℂ)^(n-S.card) at hdia
  rw [hdia] at hsum
  calc
    _ = (N : ℂ)⁻¹ * ∑ j, (w j : ℂ) * ∏ i,
        crossReduction ((D i).state j) ((D i).state j) ((graphSiteChart e x) i) ((graphSiteChart e y) i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hweight,hphysical,mul_assoc]
    _ = _ := by
      rw [hsum]
      by_cases he : x = y
      · subst y
        simp only [ite_true,N,Complex.ofReal_pow,Complex.ofReal_natCast,Nat.cast_pow]
        have hn : n = n-S.card + n/2 := by omega
        have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
        have hh : (a : ℂ)^n = (a : ℂ)^(n-S.card) * (a : ℂ)^(n/2) := by
          conv_lhs => rw [hn,pow_add]
        rw [hh]
        field_simp
      · rw [ite_eq_right he,ite_eq_right (fun h => he ((graphSiteChart e).injective h)),mul_zero]

#print axioms graphBalanced_diag_scalar
#print axioms graphCompressedCoupling
end
end Vienna35
