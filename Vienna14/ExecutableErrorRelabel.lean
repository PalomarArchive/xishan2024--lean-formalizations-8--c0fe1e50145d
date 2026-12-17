module
public import Vienna14.ExecutableOuterHeightData
@[expose] public section
namespace Vienna14
open MvPolynomial Polynomial

/-- Fully executable indexing of the four finite error axes. -/
def executableErrorIndex (n e : ℕ) : ErrorCoord n e ≃ Fin (Fintype.card (ErrorCoord n e)) :=
  let A : Fin n × Bool ≃ Fin (n*2) :=
    (Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv
  let B : Fin n × (Fin n × Bool) ≃ Fin (n*(n*2)) :=
    (Equiv.prodCongr (Equiv.refl _) A).trans finProdFinEquiv
  let C : ErrorCoord n e ≃ Fin (e*(n*(n*2))) :=
    (Equiv.prodCongr (Equiv.refl _) B).trans finProdFinEquiv
  C.trans (finCongr (by simp [ErrorCoord]))

def executableRelabelExponent {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (E : ι ≃ κ) (u : ι →₀ ℕ) : κ →₀ ℕ :=
  executableExponent fun i => u (E.symm i)

theorem executableRelabelExponent_eq {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (E : ι ≃ κ) (u : ι →₀ ℕ) :
    executableRelabelExponent E u = Finsupp.mapDomain E u := by
  ext i
  exact (Finsupp.mapDomain_equiv_apply u i).symm

def executableRelabelTable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (E : ι ≃ κ) (H : RatMvTable ι) : RatMvTable κ :=
  ⟨H.support.image (executableRelabelExponent E),fun u => H.coeff (executableRelabelExponent E.symm u)⟩

theorem executableRelabelTable_agrees {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (E : ι ≃ κ) {H : RatMvTable ι} {P : MvPolynomial ι ℚ[X]} (hH : H.Agrees P) :
    (executableRelabelTable E H).Agrees (rename E P) := by
  constructor
  · simp only [executableRelabelTable,executableRelabelExponent_eq,hH.1,
      MvPolynomial.support_rename_of_injective E.injective]
    rw [show executableRelabelExponent E = Finsupp.mapDomain E from
      funext (executableRelabelExponent_eq E)]
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    have he : executableRelabelExponent E.symm (executableRelabelExponent E v) = v := by
      ext j
      change v (E.symm (E.symm.symm j)) = v j
      simp
    unfold executableRelabelTable
    dsimp only
    rw [he,hH.2 v hv,executableRelabelExponent_eq,MvPolynomial.coeff_rename_mapDomain _ E.injective]

theorem executableRelabelTable_actualH (n k e : ℕ) {H : RatMvTable (ErrorCoord n e)}
    (hH : H.Agrees (MvPolynomial.map Polynomial.C (rationalDecisionCell n k e))) :
    (executableRelabelTable (executableErrorIndex n e) H).Agrees
      (MvPolynomial.map Polynomial.C (rename (executableErrorIndex n e) (rationalDecisionCell n k e))) := by
  rw [map_rename]
  exact executableRelabelTable_agrees _ hH

#print axioms executableRelabelTable_actualH
end Vienna14
