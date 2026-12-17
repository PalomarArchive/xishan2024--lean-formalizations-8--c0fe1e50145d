module
public import Vienna35.ExtendedEvaluation
public import Vienna35.InformationSetCut

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical

def extendedCode {F I : Type*} [Field F] (k : ℕ)
    (points : I → Option F) (a : Fin k → F) : I → F :=
  fun i => extendedEvaluation k (coefficientPolynomial a) (points i)

theorem informationSet_bijective {F I : Type*} [Field F] [Fintype F] [Fintype I]
    {k : ℕ} (hk : 0 < k) (hcard : Fintype.card I = k)
    {points : I → Option F} (hp : Function.Injective points) :
    Function.Bijective (extendedCode k points) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp [hcard]⟩
  let e := Fintype.equivFinOfCardEq hcard
  intro a b h
  apply extendedEvaluation_injective hk (points ∘ e.symm) (hp.comp e.symm.injective)
  exact congrArg (fun y : I → F => y ∘ e.symm) h

/-- Given actual distinct extended evaluation positions, every balanced cut
has exactly the maximally mixed marginal of the normalized code superposition. -/
theorem extendedCode_cut {F A B : Type*} [Field F] [Fintype F] [Fintype A] [Fintype B]
    {k : ℕ} (hk : 0 < k) (hA : Fintype.card A = k) (hB : Fintype.card B = k)
    (points : A ⊕ B ↪ Option F) (i j : A → F) :
    let x := fun u : Fin k → F =>
      (extendedCode k (points ∘ Sum.inl) u, extendedCode k (points ∘ Sum.inr) u)
    let q : ℝ := ((Fintype.card F : ℕ) : ℝ)^k
    let w : ℂ := ((Real.sqrt q)⁻¹ : ℝ)
    crossReduction (codeVector x w) (codeVector x w) i j =
      if i = j then ((q : ℝ) : ℂ)⁻¹ else 0 := by
  dsimp
  let ea := Equiv.ofBijective _ (informationSet_bijective hk hA
    (points.injective.comp Sum.inl_injective))
  let eb := Equiv.ofBijective _ (informationSet_bijective hk hB
    (points.injective.comp Sum.inr_injective))
  rw [show (fun u => (extendedCode k (points ∘ Sum.inl) u,
      extendedCode k (points ∘ Sum.inr) u)) = fun u => (ea u, eb u) from rfl]
  rw [informationSetCut_reduction]
  congr 1
  have hs : (Fintype.card F : ℝ)^k ≥ 0 := by positivity
  rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_inv]
  congr 1
  calc
    _ = (Real.sqrt ((Fintype.card F : ℝ)^k) * Real.sqrt ((Fintype.card F : ℝ)^k))⁻¹ := by field_simp
    _ = _ := by rw [Real.mul_self_sqrt hs]

#print axioms Vienna35.extendedCode_cut
end
end Vienna35
