module
public import Vienna35.ThirteenCutData

@[expose] public section
namespace Vienna35.Thirteen

structure CutTriple where
  binary : CutWitness
  ternary : CutWitness
  pair : CutWitness
  deriving Inhabited

def checkTriple (p : List (Fin 13) × CutTriple) : Bool :=
  let a := p.1
  let w := p.2
  let r := (w.binary.response, w.ternary.response)
  check (singleCut a binaryGraph) (singleLabels a binaryLabels) w.binary &&
  check (singleCut a ternaryGraph) (singleLabels a ternaryLabels) w.ternary &&
  check (pairCut a) (pairLabels a) w.pair &&
  (decide (r.1 = 0 ∨ r.2 = 0 ∨ r = (15,4) ∨ r = (11,4) ∨ r = (7,7))) &&
  (decide (w.pair.response = 0 ∨ r.2 = 0))

end Vienna35.Thirteen
