module
public import Vienna35.FifteenProjectionAlgebra

@[expose] public section
namespace Vienna35.Fifteen
noncomputable section
open scoped BigOperators Matrix
open Matrix

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Product of actual spectral projections onto the +1 spaces. -/
def stabilizerProjector (G : List (Matrix X X ℂ)) : Matrix X X ℂ :=
  (G.map plusProjection).prod

def stabilizerWords : List (Matrix X X ℂ) → List (Matrix X X ℂ)
  | [] => [1]
  | g::G => let w := stabilizerWords G; w ++ w.map (g * ·)

theorem stabilizerWords_length (G : List (Matrix X X ℂ)) :
    (stabilizerWords G).length = 2^G.length := by
  induction G with
  | nil => rfl
  | cons g G h =>
    simp only [stabilizerWords, List.length_append,List.length_map,List.length_cons,h,pow_succ]
    omega

theorem stabilizerProjector_expand (G : List (Matrix X X ℂ)) :
    stabilizerProjector G = ((1/2 : ℂ)^G.length) • (stabilizerWords G).sum := by
  induction G with
  | nil => simp [stabilizerProjector,stabilizerWords]
  | cons g G h =>
    simp only [stabilizerProjector,List.map_cons,List.prod_cons] at h ⊢
    rw [h,plusProjection, Matrix.smul_mul, Matrix.mul_smul,smul_smul,add_mul,one_mul]
    simp only [stabilizerWords,List.length_cons,List.sum_append,pow_succ]
    congr 1
    · ring
    · congr 1
      induction stabilizerWords G with
      | nil => simp
      | cons u l ih => simp [mul_add,ih]

theorem stabilizerProjector_comm (G : List (Matrix X X ℂ)) (p : Matrix X X ℂ)
    (h : ∀ g ∈ G, Commute p g) :
    Commute p (stabilizerProjector G) := by
  unfold stabilizerProjector
  apply Commute.list_prod_right
  intro u hu
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hu
  exact plusProjection_comm _ _ (h g hg).eq

theorem stabilizerProjector_is_projection (G : List (Matrix X X ℂ))
    (hC : G.Pairwise Commute)
    (hI : ∀ g ∈ G, g.IsHermitian ∧ g*g=1) :
    let Q := stabilizerProjector G
    Q.IsHermitian ∧ Q*Q=Q := by
  induction G with
  | nil => simp [stabilizerProjector]
  | cons g G ih =>
    obtain ⟨hcg,hcG⟩ := List.pairwise_cons.mp hC
    obtain ⟨hgH,hgI⟩ := hI g (by simp)
    obtain ⟨hGH,hGI⟩ := ih hcG (fun u hu => hI u (by simp [hu]))
    have hc := stabilizerProjector_comm G g hcg
    have hcomm := (plusProjection_comm (stabilizerProjector G) g hc.symm.eq).symm
    change (plusProjection g * stabilizerProjector G).IsHermitian ∧
      (plusProjection g * stabilizerProjector G) * (plusProjection g * stabilizerProjector G)
      = plusProjection g * stabilizerProjector G
    exact ⟨hermitian_mul_of_comm _ _ (plusProjection_hermitian _ hgH) hGH hcomm,
      idem_mul_of_comm _ _ (plusProjection_idem _ hgI) hGI hcomm⟩

#print axioms Vienna35.Fifteen.stabilizerProjector_is_projection
#print axioms Vienna35.Fifteen.stabilizerProjector_expand
end
end Vienna35.Fifteen
