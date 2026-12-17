module
public import Vienna14.BezoutRootSeparation
public import Vienna14.SeparationGridRootScan

@[expose] public section
namespace Vienna14
open scoped BigOperators
open Polynomial

def rationalPolyBound (p : ℚ[X]) (A : ℚ) : ℚ :=
  ∑ j ∈ Finset.range (p.natDegree+1), |p.coeff j| * A^j

theorem rationalPolyBound_cast (p : ℚ[X]) (A : ℚ) :
    (rationalPolyBound p A : ℝ) = polynomialValueBound (p.map (Rat.castHom ℝ)) (A:ℝ) := by
  unfold rationalPolyBound polynomialValueBound
  push_cast
  have hn : (p.map (Rat.castHom ℝ)).natDegree = p.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (f := Rat.castHom ℝ) Rat.cast_injective p
  simp [hn]

def rationalMonicRadius (p : ℚ[X]) : ℚ := 1+rationalPolyBound p 1

/-- Coefficients of P'' evaluated without constructing a polynomial via a
noncomputable generic semiring instance. Extra summands are zero. -/
def rationalSecondDerivativeBound (p : ℚ[X]) (A : ℚ) : ℚ :=
  ∑ j ∈ Finset.range (p.natDegree+1),
    |p.coeff (j+1+1) * (j+1+1:ℚ) * (j+1:ℚ)| * A^j

theorem rationalSecondDerivativeBound_cast (p : ℚ[X]) (A : ℚ) :
    (rationalSecondDerivativeBound p A : ℝ) =
      polynomialValueBound (p.map (Rat.castHom ℝ)).derivative.derivative (A:ℝ) := by
  let P := p.map (Rat.castHom ℝ)
  let Q := P.derivative.derivative
  have hd : P.natDegree = p.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (f := Rat.castHom ℝ) Rat.cast_injective p
  have hn : Q.natDegree ≤ p.natDegree :=
    (Polynomial.natDegree_derivative_le P.derivative).trans
      ((Nat.sub_le _ _).trans ((Polynomial.natDegree_derivative_le P).trans
        ((Nat.sub_le _ _).trans hd.le)))
  unfold rationalSecondDerivativeBound polynomialValueBound
  change _ = ∑ i ∈ Finset.range (Q.natDegree+1), |Q.coeff i| * (A:ℝ)^i
  trans ∑ i ∈ Finset.range (p.natDegree+1), |Q.coeff i| * (A:ℝ)^i
  · push_cast
    apply Finset.sum_congr rfl
    intro j _
    simp [Q,P,Polynomial.coeff_derivative]
  · symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i hi hnot
    have H : Q.natDegree < i := by simp at hnot; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt H,abs_zero,zero_mul]

def rationalBezoutGap (p B : ℚ[X]) (A : ℚ) : ℚ :=
  1/((1+rationalPolyBound B A)*(1+rationalSecondDerivativeBound p A))

def rationalBezoutStep (p B : ℚ[X]) (ε : ℚ) : ℚ :=
  min ε (rationalBezoutGap p B (rationalMonicRadius p)/2)

def rationalBezoutGridSize (p B : ℚ[X]) (ε : ℚ) : ℕ :=
  (⌈rationalMonicRadius p / rationalBezoutStep p B ε⌉ : ℤ).toNat

def rationalBezoutRootScan (p B : ℚ[X]) (ε : ℚ) : Finset (ℚ × ℚ) :=
  separationGridScan p (rationalBezoutStep p B ε) (rationalBezoutGridSize p B ε)

theorem rationalBezoutRootScan_covers (p S B : ℚ[X]) (ε : ℚ) (hε : 0 < ε)
    (hm : p.Monic) (hsep : (p.map (Rat.castHom ℝ)).Separable)
    (hBez : S*p+B*p.derivative=1) :
    ∀ x : ℝ, (p.map (Rat.castHom ℝ)).eval x = 0 →
      ∃ q ∈ rationalBezoutRootScan p B ε, x ∈ Set.Icc (q.1:ℝ) (q.2:ℝ) ∧ q.2-q.1 ≤ ε ∧
        ∀ y ∈ Set.Icc (q.1:ℝ) (q.2:ℝ), (p.map (Rat.castHom ℝ)).eval y = 0 → y=x := by
  let P := p.map (Rat.castHom ℝ)
  let T := S.map (Rat.castHom ℝ)
  let C := B.map (Rat.castHom ℝ)
  let A := rationalMonicRadius p
  let d := rationalBezoutStep p B ε
  let N := rationalBezoutGridSize p B ε
  let δ := rationalBezoutGap p B A
  have hP : P.Monic := hm.map _
  have hAr : (A:ℝ) = 1+polynomialL1 P := by
    unfold A rationalMonicRadius polynomialL1
    push_cast
    rw [rationalPolyBound_cast]
    norm_num [P,polynomialValueBound,polynomialL1]
  have hA : 0 ≤ A := by
    have H : 0 ≤ polynomialL1 P := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have H' : 0 ≤ (A:ℝ) := by linarith
    exact_mod_cast H'
  have hBz : T*P+C*P.derivative=1 := by
    have H := congrArg (Polynomial.map (Rat.castHom ℝ)) hBez
    simpa [P,T,C,Polynomial.derivative_map] using H
  have hδv : (δ:ℝ) = bezoutRootSeparation P C A := by
    unfold δ rationalBezoutGap bezoutRootSeparation
    push_cast
    rw [rationalPolyBound_cast,rationalSecondDerivativeBound_cast]
  have hδ' : 0 < (δ:ℝ) := by
    rw [hδv]
    unfold bezoutRootSeparation
    exact one_div_pos.mpr (mul_pos (by linarith [polynomialValueBound_nonneg_arg C (show (0:ℝ) ≤ A by exact_mod_cast hA)])
      (by linarith [polynomialValueBound_nonneg_arg P.derivative.derivative (show (0:ℝ) ≤ A by exact_mod_cast hA)]))
  have hδ : 0 < δ := by exact_mod_cast hδ'
  have hd : 0 < d := lt_min hε (by positivity)
  have hdε : d ≤ ε := min_le_left _ _
  have hdδ : (d:ℝ) < (δ:ℝ) := by
    exact_mod_cast (min_le_right ε (δ/2)).trans_lt (show δ/2<δ by linarith)
  have hroot (x : ℝ) (hx : P.eval x=0) : |x|≤(A:ℝ) :=
    hAr.symm ▸ monic_root_abs_le P hP x hx
  have hN : A ≤ (N:ℚ)*d := by
    apply (div_le_iff₀ hd).mp
    let k : ℤ := ⌈A/d⌉
    have H : A/d ≤ (k:ℚ) := Int.le_ceil _
    have hk : 0 ≤ k := by
      have H' : 0 ≤ (k:ℚ) := (div_nonneg hA hd.le).trans H
      exact_mod_cast H'
    change A/d ≤ (k.toNat:ℚ)
    have Hcast : (k.toNat:ℚ) = (k:ℚ) := by exact_mod_cast Int.toNat_of_nonneg hk
    rwa [Hcast]
  have hh (x y : ℝ) (hx : P.eval x=0) (hy : P.eval y=0) (hn : x≠y) :
      (δ:ℝ) ≤ |x-y| := hδv.symm ▸
    (bezout_root_separation_bound P T C (A:ℝ) x y hBz hx hy hn (hroot x hx) (hroot y hy)).2
  intro x hx
  obtain ⟨q,hq,hmem,huniq⟩ := separationGridScan_covers p d N hd hsep (δ:ℝ) hdδ
    (fun x hx => (hroot x hx).trans (by exact_mod_cast hN)) hh x hx
  refine ⟨q,hq,hmem,?_,huniq⟩
  rcases Finset.mem_union.mp hq with h|h <;> obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
  · simpa using hε.le
  · change ((k:ℚ)+1)*d-(k:ℚ)*d ≤ ε
    linarith

end Vienna14
