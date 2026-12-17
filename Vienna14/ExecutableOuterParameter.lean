module
public import Vienna14.ExecutableParameterScan
public import Vienna14.OuterExactParameterWindow
@[expose] public section
namespace Vienna14
open Polynomial

def rationalSylvesterEntry (p : ℚ[X]) (a b : ℕ) (i j : Fin b ⊕ Fin a) : ℚ :=
  let t := (finSumFinEquiv j).val
  match i with
  | Sum.inl r => if r.val ≤ t then p.coeff (t-r.val) else 0
  | Sum.inr r => if r.val ≤ t then (t-r.val+1 : ℕ) * p.coeff (t-r.val+1) else 0

theorem rationalSylvesterEntry_eq (p : ℚ[X]) (a b : ℕ) (i j : Fin b ⊕ Fin a) :
    rationalSylvesterEntry p a b i j = sylvesterMatrix a b p p.derivative i j := by
  cases i <;>
    simp only [rationalSylvesterEntry,sylvesterMatrix,sylvesterRow,Sum.elim_inl,Sum.elim_inr,
      Polynomial.coeff_X_pow_mul',Polynomial.coeff_derivative]
  split <;> simp_all [Nat.cast_add, mul_comm]

def rationalSquarefreeCheck (p : ℚ[X]) : Bool :=
  let a := p.natDegree
  let b := a-1
  let e : Fin b ⊕ Fin a ≃ Fin (b+a) := finSumFinEquiv
  decide (rationalDet (b+a) (fun i j => rationalSylvesterEntry p a b (e.symm i) (e.symm j)) ≠ 0)

theorem rationalSquarefreeCheck_det (p : ℚ[X]) :
    rationalSquarefreeCheck p = true ↔
      (sylvesterMatrix p.natDegree p.derivative.natDegree p p.derivative).det ≠ 0 := by
  unfold rationalSquarefreeCheck
  rw [decide_eq_true_eq,Polynomial.natDegree_derivative]
  let a := p.natDegree
  let b := a-1
  let e : Fin b ⊕ Fin a ≃ Fin (b+a) := finSumFinEquiv
  change rationalDet (b+a) (fun i j => rationalSylvesterEntry p a b (e.symm i) (e.symm j)) ≠ 0 ↔ _
  simp_rw [rationalSylvesterEntry_eq]
  change rationalDet (b+a) ((sylvesterMatrix a b p p.derivative).submatrix e.symm e.symm) ≠ 0 ↔ _
  rw [rationalDet_eq (b+a) ((sylvesterMatrix a b p p.derivative).submatrix e.symm e.symm),
    Matrix.det_submatrix_equiv_self]

theorem rationalSquarefreeCheck_spec (P : Polynomial (Polynomial ℝ)) (hm : P.Monic)
    (hp : 0 < P.natDegree) (u : ℕ) (p : ℚ[X])
    (hmap : p.map (Rat.castHom ℝ) = P.map (Polynomial.evalRingHom (u:ℝ))) :
    rationalSquarefreeCheck p = true ↔ (P.map (Polynomial.evalRingHom (u:ℝ))).Separable := by
  let f := Rat.castHom ℝ
  have hcast (x : ℚ) : x ≠ 0 ↔ f x ≠ 0 := by
    rw [← f.map_zero]
    exact not_congr f.injective.eq_iff.symm
  rw [rationalSquarefreeCheck_det, hcast, RingHom.map_det]
  change ((sylvesterMatrix p.natDegree p.derivative.natDegree p p.derivative).map f).det ≠ 0 ↔ _
  rw [sylvesterMatrix_map,
    ← Polynomial.derivative_map, ← Polynomial.natDegree_map_eq_of_injective f.injective
      (p := p.derivative), ← Polynomial.derivative_map,
    ← Polynomial.natDegree_map_eq_of_injective f.injective (p := p)]
  change (sylvesterMatrix (p.map f).natDegree (p.map f).derivative.natDegree (p.map f)
    (p.map f).derivative).det ≠ 0 ↔ _
  rw [show p.map f = _ from hmap]
  constructor
  · intro h
    apply separable_of_nonzero_parameterDiscriminant P hm hp
    rwa [parameterDiscriminant_eval P hm]
  · intro h
    exact sylvesterMatrix_det_ne_zero_of_coprime _ _ (hm.map _).ne_zero h

/-- Bounded first squarefree specialization. The rational polynomials are
inputs and the scanner does not use an oracle for separability. -/
def firstOuterParameter {M : ℕ} (d start : ℕ) (q : ℕ → ℚ[X]) : Option ℕ :=
  firstParameter (fun u => rationalSquarefreeCheck (q u)) start
    (2*((d-1)^M)^2*(M*(d-1)+1))

theorem firstOuterParameter_exact {M : ℕ} (H : MvPolynomial (Fin M) ℝ)
    (d : ℕ) (hd : H.totalDegree < d-1) (start : ℕ) (q : ℕ → ℚ[X])
    (hq : ∀ u, (q u).map (Rat.castHom ℝ) =
      (outerWeightedCharpoly H d hd).map (Polynomial.evalRingHom (u:ℝ))) :
    ∃ u, firstOuterParameter (M := M) d start q = some u ∧
      start ≤ u ∧ u ≤ start + 2*((d-1)^M)^2*(M*(d-1)+1) ∧
      ((outerWeightedCharpoly H d hd).map (Polynomial.evalRingHom (u:ℝ))).Separable ∧
      ∀ v, start ≤ v → v < u →
        ¬ ((outerWeightedCharpoly H d hd).map (Polynomial.evalRingHom (v:ℝ))).Separable := by
  let P := outerWeightedCharpoly H d hd
  have hp : 0 < P.natDegree := by
    rw [outerWeightedCharpoly_natDegree H d hd]
    exact pow_pos (by omega) _
  have htest (u : ℕ) := rationalSquarefreeCheck_spec P (outerWeightedCharpoly_monic H d hd)
    hp u (q u) (hq u)
  obtain ⟨v,hvlo,hvhi,hv⟩ := outerWeightedCharpoly_in_exact_window H d hd start
  obtain ⟨u,hu⟩ := firstParameter_some_of_exists (fun u => rationalSquarefreeCheck (q u)) start
    _ ⟨v,hvlo,hvhi,(htest v).mpr hv⟩
  obtain ⟨hlo,hhi,hs,hmin⟩ := (firstParameter_spec _ _ _ _).mp hu
  refine ⟨u,hu,hlo,hhi,(htest u).mp hs,?_⟩
  intro v hvlo hvu hvsep
  have := (htest v).mpr hvsep
  rw [hmin v hvlo hvu] at this
  contradiction

#print axioms rationalSquarefreeCheck_spec
#print axioms firstOuterParameter_exact
end Vienna14
