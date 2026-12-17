module
public import Vienna35.SmallMotherCertificateOps
@[expose] public section
namespace Vienna35.PureCuts.Mother14Q9
def E : FieldEncoding (MotherF9) := f9Encoding
def rawRows : List ℕ := [2566934074854, 18659448669177, 8041482877612, 1341298088060, 15415900942463, 8539316245478, 11601804496933, 9976639922886, 19111473160962, 18692705398438, 8067298371604, 865377953802, 12808334654352, 1425637997569]
def G (i j : Fin 14) : ℕ := digitsAt 9 (rawRows[i.val]?.getD 0) j.val
theorem G_symm : ∀ i j, G i j = G j i := by decide +kernel
def checkCut (p : List (Fin 14) × ℕ) : Bool := check 9 7 E.add E.mul G p.1 p.2
end Vienna35.PureCuts.Mother14Q9
