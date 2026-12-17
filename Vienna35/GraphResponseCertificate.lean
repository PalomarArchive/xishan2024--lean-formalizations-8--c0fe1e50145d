module
public import Vienna35.ElevenCertificates
public import Vienna35.GraphJointCancellation
public import Vienna35.GraphEnsembleUniform

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical
open Matrix

/-- The precise linear observable associated with a graph cut's null generator. -/
def cutResponse {F A K : Type*} [Field F] [Fintype A]
    (labels : Matrix K A F) (w : A → F) : K → F := labels *ᵥ w

theorem label_pairing_of_kernel_multiple {F A K : Type*} [Field F] [Fintype A] [Fintype K]
    (labels : Matrix K A F) (w : A → F) (x : K → F) (u : F) :
    dotProduct (labelsᵀ *ᵥ x) (u • w) = u * dotProduct (cutResponse labels w) x := by
  rw [dotProduct_smul, dotProduct_comm, dotProduct_mulVec, vecMul_transpose,
    cutResponse, smul_eq_mul]

/-- A rank-deficient graph component needs uniformity only of its scalar
response, not of its full labels. The kernel-line hypothesis can be certified
by the explicit augmented inverse checker. -/
theorem graphEnsemble_uniform_of_scalarResponse {F A B J K : Type} [Field F] [Fintype F]
    [Fintype A] [Fintype B] [Fintype J] [Fintype K]
    (P : FieldPhase F) (c : ℂ) (qa : (A → F) → F) (qb : (B → F) → F)
    (M : Matrix B A F) (L : Matrix K A F) (T : Matrix K B F) (z : J → K → F)
    (p : J → ℝ) (hp : (∑ j, p j) = 1) (w : A → F)
    (hker : ∀ d : A → F, M *ᵥ d = 0 → ∃ u : F, d = u • w)
    (hunif : ∀ f, recordWeight (V := fun _ : Unit => F)
      (fun j _ => dotProduct (cutResponse L w) (z j)) p () f = (Fintype.card F : ℝ)⁻¹)
    (a a' : A → F) :
    let V j := splitGraphVector P c (fun x => qa x + dotProduct (Lᵀ *ᵥ z j) x) qb
      (fun x => M *ᵥ x) (Tᵀ *ᵥ z j)
    (∑ j, (p j : ℂ) * crossReduction (V j) (V j) a a') =
      if a = a' then c * star c * (Fintype.card (B → F) : ℂ) else 0 := by
  apply graphEnsemble_uniform_of_kernelCancellation
  · exact_mod_cast hp
  · intro d hne hz
    obtain ⟨u,rfl⟩ := hker d hz
    have hu : u ≠ 0 := by
      intro h
      exact hne (by simp [h])
    simp_rw [label_pairing_of_kernel_multiple]
    exact zero_branch_phase_of_uniform_record (V := fun _ : Unit => F)
      (fun j _ => dotProduct (cutResponse L w) (z j)) p () hunif
      (fun f => P.χ (u*f)) (fieldPhase_mul_sum P hu)

#print axioms Vienna35.graphEnsemble_uniform_of_scalarResponse
end
end Vienna35
