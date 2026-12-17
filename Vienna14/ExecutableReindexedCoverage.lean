module
public import Vienna14.ExecutableOuterParameter
public import Vienna14.WeightedRationalSampling
public import Vienna14.ExactManuscriptHeight
import all Vienna14.WeightedSamplingCover
@[expose] public section
namespace Vienna14
open MvPolynomial Polynomial
set_option maxHeartbeats 1200000

/-- For an exact rational presentation of the decision polynomial, the
first squarefree specialization above any sufficiently large start value
supplies a root and an executable isolation bracket in every decision cell.
The start threshold is quantitative; certified rational characteristic
and integer height coefficients are supplied as inputs. -/
theorem manuscript_first_outer_parameter_hits_every_reindexed_cell (n k e : ℕ)
    (E : ErrorCoord n e ≃ Fin (Fintype.card (ErrorCoord n e)))
    (g : MvPolynomial (ErrorCoord n e) ℝ) (ε : ℚ) (hε : 0 < ε)
    (A0 : Polynomial ℤ) (hA0 : A0 ≠ 0) (den : ℝ)
    (hA : A0.map (Int.castRingHom ℝ) = Polynomial.C den *
      (outerHeightPolynomial (decisionCellPolynomial n k e g) (manuscriptOuterDegree n k e g)
        (decisionCellPolynomial_lt_manuscriptOuterDegree n k e g)).leadingCoeff)
    (q : ℕ → ℚ[X])
    (hq : let H := rename E (decisionCellPolynomial n k e g)
      let d := manuscriptOuterDegree n k e g
      let hd := (totalDegree_rename_le E _).trans_lt
        (decisionCellPolynomial_lt_manuscriptOuterDegree n k e g)
      ∀ u, (q u).map (Rat.castHom ℝ) =
        (outerWeightedCharpoly H d hd).map (Polynomial.evalRingHom (u:ℝ))) :
    let M := Fintype.card (ErrorCoord n e)
    let H := rename E (decisionCellPolynomial n k e g)
    let d := manuscriptOuterDegree n k e g
    let hd := (totalDegree_rename_le E _).trans_lt
        (decisionCellPolynomial_lt_manuscriptOuterDegree n k e g)
    let η := (1 + polynomialL1 (A0.map (Int.castRingHom ℝ)))⁻¹
    let maxR := (M:ℝ)*((d:ℝ)+1)
    ∀ (start : ℕ), 8*maxR/η < (start:ℝ) →
      ∃ U : ℕ, firstOuterParameter (M := M) d start q = some U ∧ start ≤ U ∧
      U ≤ start + 2*((d-1)^M)^2*(M*(d-1)+1) ∧
      ∃ hsep : ((outerWeightedCharpoly H d hd).map
          (Polynomial.evalRingHom (U:ℝ))).Separable, ∃ hqsep : (q U).Separable,
      ∀ a ∈ decisionPositiveSet n k e g, ∃ α : ℝ,
        ((q U).map (Rat.castHom ℝ)).eval α = 0 ∧
        JoinedIn (decisionPositiveSet n k e g) a
          (fun i => (outerCoordinatePolynomial H d hd (U:ℝ) hsep
             (E i)).eval α) ∧
        η/2 < MvPolynomial.eval (fun i => (outerCoordinatePolynomial H d hd (U:ℝ) hsep
             (E i)).eval α) (decisionCellPolynomial n k e g) ∧
        ∃ b ∈ executableRationalRootIsolation (q U) hqsep ε, α ∈ Set.Icc (b.1:ℝ) (b.2:ℝ) ∧
          b.2-b.1 ≤ ε := by
  intro M H d hd η maxR start hstart
  obtain ⟨U,hscan,hlo,hhi,hsep,_⟩ := firstOuterParameter_exact H d hd start q hq
  have hrel : 8*maxR/η < (U:ℝ) := hstart.trans_le (by exact_mod_cast hlo)
  have hqsep : (q U).Separable := (Polynomial.separable_map (Rat.castHom ℝ)).mp (hq U ▸ hsep)
  have hqmonic : (q U).Monic := Polynomial.monic_map_iff.mp
    (by rw [hq U]; exact (outerWeightedCharpoly_monic H d hd).map _)
  refine ⟨U,hscan,hlo,hhi,hsep,hqsep,fun a ha => ?_⟩
  obtain ⟨x,hx,hmargin,hcritical⟩ := exact_manuscript_height_cell_margin n k e g A0 hA0 den hA U hrel a ha
  let y : Fin M → ℝ := x ∘ E.symm
  have hy (i : Fin M) : y i^(d-1) = MvPolynomial.eval y (outerCriticalRealRelations H d (U:ℝ) i) := by
    obtain ⟨j,rfl⟩ := E.surjective i
    change (x (E.symm (E j))) ^ (d-1) = _
    rw [Equiv.symm_apply_apply]
    rw [show MvPolynomial.eval y (outerCriticalRealRelations H d (U:ℝ) (E j)) =
      MvPolynomial.eval x (outerCriticalRealRelations (decisionCellPolynomial n k e g) d (U:ℝ) j)
      by
        unfold H
        rw [outerCriticalRealRelations,outerCriticalRealRelations,pderiv_rename E.injective]
        simp only [map_add,map_one,map_mul,MvPolynomial.eval_C,eval_rename]
        rw [show y ∘ E = x by funext t; simp [y,Function.comp_apply]] ]
    exact hcritical j
  obtain ⟨α,hα,hcoords⟩ := (outer_critical_points_iff_weighted_roots H d hd U hsep y).mp hy
  have hαq : ((q U).map (Rat.castHom ℝ)).eval α = 0 := congrArg (fun p : ℝ[X] => p.eval α) (hq U) |>.trans hα
  have eq : (fun i => (outerCoordinatePolynomial H d hd (U:ℝ) hsep (E i)).eval α) = x := by
    funext j
    have hj := hcoords (E j)
    simpa only [y,Function.comp_apply,Equiv.symm_apply_apply] using hj.symm
  obtain ⟨b,hb,hmem,hlen,_⟩ :=
    executableRationalRootIsolation_covers (q U) hqsep hqmonic ε hε α hαq
  refine ⟨α,hαq,?_,?_,b,hb,hmem,hlen⟩
  · change JoinedIn (decisionPositiveSet n k e g) a
      (fun i => (outerCoordinatePolynomial H d hd (U:ℝ) hsep (E i)).eval α)
    rw [eq]
    exact hx
  · change η/2 < MvPolynomial.eval (fun i => (outerCoordinatePolynomial H d hd
      (U:ℝ) hsep (E i)).eval α) (decisionCellPolynomial n k e g)
    rw [eq]
    exact hmargin

#print axioms manuscript_first_outer_parameter_hits_every_reindexed_cell
end Vienna14
