module
public import Vienna35.ManuscriptDetHeight

@[expose] public section
namespace Vienna35
noncomputable section
open MvPolynomial

abbrev PairPoly (N : ℕ) := QuarticData N × QuarticData N

def pairMul {N : ℕ} (p q : PairPoly N) : PairPoly N :=
  (p.1 * q.1 + -(p.2 * q.2), p.1 * q.2 + p.2 * q.1)

def pairHeight {N : ℕ} (p : PairPoly N) : ℝ :=
  mvL1 integerAbsSeminorm p.1 + mvL1 integerAbsSeminorm p.2

theorem pairHeight_mul {N : ℕ} (p q : PairPoly N) :
    pairHeight (pairMul p q) ≤ pairHeight p * pairHeight q := by
  unfold pairHeight pairMul
  simp only [Prod.fst, Prod.snd]
  have h₁ := mvL1_add_le integerAbsSeminorm (p.1 * q.1) (-(p.2 * q.2))
  have h₂ := mvL1_add_le integerAbsSeminorm (p.1 * q.2) (p.2 * q.1)
  rw [mvL1_neg] at h₁
  have h₃ := mvL1_mul_le integerAbsSeminorm p.1 q.1
  have h₄ := mvL1_mul_le integerAbsSeminorm p.2 q.2
  have h₅ := mvL1_mul_le integerAbsSeminorm p.1 q.2
  have h₆ := mvL1_mul_le integerAbsSeminorm p.2 q.1
  linarith [mul_add (mvL1 integerAbsSeminorm p.1 + mvL1 integerAbsSeminorm p.2)
    (mvL1 integerAbsSeminorm q.1) (mvL1 integerAbsSeminorm q.2),
    add_mul (mvL1 integerAbsSeminorm p.1) (mvL1 integerAbsSeminorm p.2)
      (mvL1 integerAbsSeminorm q.1),
    add_mul (mvL1 integerAbsSeminorm p.1) (mvL1 integerAbsSeminorm p.2)
      (mvL1 integerAbsSeminorm q.2)]

def coordPair {N : ℕ} (a b : Fin N) (conj : Bool) : PairPoly N :=
   (X a, if conj then -(X b) else X b)

theorem variableHeight {N : ℕ} (i : Fin N) :
    mvL1 integerAbsSeminorm (X i : QuarticData N) = 1 := by
  rw [show (X i : QuarticData N) = monomial (Finsupp.single i 1) 1 from rfl, mvL1_monomial]
  change |((1 : ℤ) : ℝ)| = 1
  norm_num

theorem coordPair_height {N : ℕ} (a b : Fin N) (s : Bool) :
    pairHeight (coordPair a b s) = 2 := by
  cases s <;> norm_num [pairHeight, coordPair, mvL1_neg, variableHeight]

theorem pairMul_homogeneous {N j k : ℕ} (p q : PairPoly N)
    (hp : p.1.IsHomogeneous j ∧ p.2.IsHomogeneous j)
    (hq : q.1.IsHomogeneous k ∧ q.2.IsHomogeneous k) :
    (pairMul p q).1.IsHomogeneous (j+k) ∧ (pairMul p q).2.IsHomogeneous (j+k) :=
  ⟨(hp.1.mul hq.1).add (hp.2.mul hq.2).neg, (hp.1.mul hq.2).add (hp.2.mul hq.1)⟩

theorem coordPair_homogeneous {N : ℕ} (a b : Fin N) (s : Bool) :
    (coordPair a b s).1.IsHomogeneous 1 ∧ (coordPair a b s).2.IsHomogeneous 1 := by
  cases s <;> simp [coordPair, isHomogeneous_X, (isHomogeneous_X (R := ℤ) b).neg]

#print axioms Vienna35.pairHeight_mul
end
end Vienna35
