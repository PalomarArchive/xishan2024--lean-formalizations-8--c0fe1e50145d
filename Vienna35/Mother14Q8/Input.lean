module
public import Vienna35.SmallMotherCertificateOps
@[expose] public section
namespace Vienna35.PureCuts.Mother14Q8
def E : FieldEncoding (MotherF8) := f8Encoding
def rawRows : List ℕ := [1205053943432, 1695955290625, 2584455898626, 1527803064559, 2264883070854, 142441456519, 3598809412899, 2216389296950, 3181772099954, 1221955334106, 3625273154970, 2206309315372, 1653798407489, 247322920218]
def G (i j : Fin 14) : ℕ := digitsAt 8 (rawRows[i.val]?.getD 0) j.val
theorem G_symm : ∀ i j, G i j = G j i := by decide +kernel
def checkCut (p : List (Fin 14) × ℕ) : Bool := check 8 7 E.add E.mul G p.1 p.2
end Vienna35.PureCuts.Mother14Q8
