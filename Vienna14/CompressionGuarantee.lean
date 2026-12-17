module
public import Vienna14.CompressionTheorem
public import Mathlib.Data.Nat.Sqrt

@[expose] public section
namespace Vienna14
open Matrix
open scoped Matrix BigOperators

theorem hReal_hermitian {n : ℕ} (M : Square n) : (hReal M)ᴴ = hReal M := by
  rw [hReal, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose, add_comm Mᴴ M]
  change (starRingEnd ℂ) ((2 : ℂ)⁻¹) • _ = _
  rw [map_inv₀]
  congr 2
  exact map_natCast (starRingEnd ℂ) 2

theorem hImag_hermitian {n : ℕ} (M : Square n) : (hImag M)ᴴ = hImag M := by
  rw [hImag, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose]
  change (starRingEnd ℂ) ((2 * Complex.I : ℂ)⁻¹) • _ = _
  rw [map_inv₀, map_mul, Complex.conj_I, mul_neg, inv_neg, neg_smul, ← smul_neg, neg_sub]
  congr 3
  exact map_natCast (starRingEnd ℂ) 2

/-- One Hermitian coordinate for each ordered pair: diagonal, or the real
and imaginary components of one upper triangular pair. -/
noncomputable def hermitianErrorCoordinates {n e : ℕ} (A : Fin e → Square n)
    (i j : Fin e) : Square n :=
  if i = j then (A i)ᴴ * A i
  else if i < j then hReal ((A i)ᴴ * A j)
  else hImag ((A j)ᴴ * A i)

theorem hermitianErrorCoordinates_hermitian {n e : ℕ} (A : Fin e → Square n) (i j : Fin e) :
    (hermitianErrorCoordinates A i j)ᴴ = hermitianErrorCoordinates A i j := by
  unfold hermitianErrorCoordinates
  split
  · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · split
    · exact hReal_hermitian _
    · exact hImag_hermitian _

/-- The exact direct code guarantee, using e² Hermitian constraints, not
2e² complex constraints. No independence is needed for this sufficiency. -/
theorem guaranteed_knill_laflamme_code {n e k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (A : Fin e → Square n)
    (hbound : let h := (e*e+1)*k-n; let b := min h k; b*(2*h-b) ≤ e*e) :
    ∃ X : Frame n k, Isometry X ∧ Corrects X (Submodule.span ℂ (Set.range A)) := by
  let E : Fin e × Fin e ≃ Fin (e*e) := finProdFinEquiv
  let H (t : Fin (e*e)) := hermitianErrorCoordinates A (E.symm t).1 (E.symm t).2
  obtain ⟨X,hX,hS⟩ := common_scalar_compression hk hkn H
    (fun t => hermitianErrorCoordinates_hermitian A _ _) hbound
  have hpair (i j : Fin e) : IsScalar (compress X (hermitianErrorCoordinates A i j)) := by
    simpa [H] using hS (E (i,j))
  refine ⟨X,hX,(corrects_iff_diagonal_and_offDiagonal_parts X A).mpr ⟨?_,?_⟩⟩
  · intro i
    simpa [hermitianErrorCoordinates] using hpair i i
  · intro i j hij
    refine ⟨?_,?_⟩
    · simpa [hermitianErrorCoordinates, hij, hij.ne] using hpair i j
    · simpa [hermitianErrorCoordinates, not_lt_of_ge hij.le, hij.ne.symm] using hpair j i

theorem compression_bound_of_sqrt {n m k : ℕ}
    (h : (m+1)*k - Nat.sqrt m ≤ n) :
    let d := (m+1)*k-n; let b := min d k; b*(2*d-b) ≤ m := by
  let d := (m+1)*k-n
  let b := min d k
  change b*(2*d-b) ≤ m
  have hd : d ≤ Nat.sqrt m := by dsimp [d]; omega
  have hb : b ≤ d := min_le_left _ _
  have hb' : b ≤ 2*d := by omega
  have hquad : b*(2*d-b) ≤ d*d := by
    zify [hb']
    nlinarith [sq_nonneg ((d : ℤ) - b)]
  exact hquad.trans ((Nat.mul_le_mul hd hd).trans (Nat.sqrt_le m))

theorem guaranteed_code_sqrt_threshold {n e k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (A : Fin e → Square n) (hn : (e*e+1)*k-e ≤ n) :
    ∃ X : Frame n k, Isometry X ∧ Corrects X (Submodule.span ℂ (Set.range A)) := by
  have h1 : e ≤ Nat.sqrt (e*e) := Nat.le_sqrt.mpr le_rfl
  have h2 : Nat.sqrt (e*e) ≤ e := by
    by_contra! he
    have hb := Nat.sqrt_le (e*e)
    nlinarith
  have he : Nat.sqrt (e*e) = e := le_antisymm h2 h1
  exact guaranteed_knill_laflamme_code hk hkn A (compression_bound_of_sqrt (by rwa [he]))

end Vienna14
#print axioms Vienna14.guaranteed_knill_laflamme_code
#print axioms Vienna14.guaranteed_code_sqrt_threshold

