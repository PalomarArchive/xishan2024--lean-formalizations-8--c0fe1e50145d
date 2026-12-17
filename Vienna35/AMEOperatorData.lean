module
public import Vienna35.PairWitness

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical
local instance (priority := 10000) instLocalAMEOperatorDataFin {n : ℕ} : DecidableEq (Fin n) := Classical.decEq _
local instance (priority := 10000) instLocalAMEOperatorDataReplica {s : ℕ} : DecidableEq (Fin s × Bool) := Classical.decEq _

def AMEoperator (n d s : ℕ) :
    Matrix (Fin n → Replica s → Fin d) (Fin n → Replica s → Fin d) ℂ :=
  orderedProduct s (fun j : Fin s =>
    (((localDim n d / (cutCount n * (localDim n d - 1))) : ℝ) : ℂ) •
    blockMatrix (A := Fin d) (cutCount n : ℂ) (j,false) (j,true)
      (fun (T : halfCuts n) i => i ∈ T.1))

def AMEnumeration (n d s : ℕ) : ℂ :=
  momentPermSum (A := Fin d) s (cutCount n : ℂ)
    (fun j => (j,false)) (fun j => (j,true)) (fun (T : halfCuts n) i => i ∈ T.1)

def AMEtrace (n d s : ℕ) : ℂ :=
  ((symmetricMatrix : Matrix (Fin n → Replica s → Fin d) (Fin n → Replica s → Fin d) ℂ) *
    AMEoperator n d s).trace

end
end Vienna35
