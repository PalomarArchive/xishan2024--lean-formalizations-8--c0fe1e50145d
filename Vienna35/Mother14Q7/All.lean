module
public import Vienna35.PureCutCoverage
public import Vienna35.Mother14Q7.Batch000
public import Vienna35.Mother14Q7.Batch001
public import Vienna35.Mother14Q7.Batch002
public import Vienna35.Mother14Q7.Batch003
public import Vienna35.Mother14Q7.Batch004
public import Vienna35.Mother14Q7.Batch005
public import Vienna35.Mother14Q7.Batch006
public import Vienna35.Mother14Q7.Batch007
public import Vienna35.Mother14Q7.Batch008
public import Vienna35.Mother14Q7.Batch009
public import Vienna35.Mother14Q7.Batch010
public import Vienna35.Mother14Q7.Batch011
public import Vienna35.Mother14Q7.Batch012
public import Vienna35.Mother14Q7.Batch013
public import Vienna35.Mother14Q7.Batch014
public import Vienna35.Mother14Q7.Batch015
public import Vienna35.Mother14Q7.Batch016
public import Vienna35.Mother14Q7.Batch017
public import Vienna35.Mother14Q7.Batch018
public import Vienna35.Mother14Q7.Batch019
public import Vienna35.Mother14Q7.Batch020
public import Vienna35.Mother14Q7.Batch021
public import Vienna35.Mother14Q7.Batch022
public import Vienna35.Mother14Q7.Batch023
public import Vienna35.Mother14Q7.Batch024
public import Vienna35.Mother14Q7.Batch025
public import Vienna35.Mother14Q7.Batch026
public import Vienna35.Mother14Q7.Batch027
public import Vienna35.Mother14Q7.Batch028
public import Vienna35.Mother14Q7.Batch029
public import Vienna35.Mother14Q7.Batch030
public import Vienna35.Mother14Q7.Batch031
public import Vienna35.Mother14Q7.Batch032
public import Vienna35.Mother14Q7.Batch033
public import Vienna35.Mother14Q7.Batch034
public import Vienna35.Mother14Q7.Batch035
public import Vienna35.Mother14Q7.Batch036
public import Vienna35.Mother14Q7.Batch037
public import Vienna35.Mother14Q7.Batch038
public import Vienna35.Mother14Q7.Batch039
public import Vienna35.Mother14Q7.Batch040
public import Vienna35.Mother14Q7.Batch041
public import Vienna35.Mother14Q7.Batch042
public import Vienna35.Mother14Q7.Batch043
public import Vienna35.Mother14Q7.Batch044
public import Vienna35.Mother14Q7.Batch045
public import Vienna35.Mother14Q7.Batch046
public import Vienna35.Mother14Q7.Batch047
public import Vienna35.Mother14Q7.Batch048
public import Vienna35.Mother14Q7.Batch049
public import Vienna35.Mother14Q7.Batch050
public import Vienna35.Mother14Q7.Batch051
public import Vienna35.Mother14Q7.Batch052
public import Vienna35.Mother14Q7.Batch053
@[expose] public section
namespace Vienna35.PureCuts.Mother14Q7
set_option maxRecDepth 32000
set_option maxHeartbeats 25000000
set_option Elab.async false
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
theorem lengthHalfCuts : (halfCuts 14 7).length = 1716 := by decide +kernel
def batchWitnesses : Fin 54 → List ℕ := ![witnesses000,witnesses001,witnesses002,witnesses003,witnesses004,witnesses005,witnesses006,witnesses007,witnesses008,witnesses009,witnesses010,witnesses011,witnesses012,witnesses013,witnesses014,witnesses015,witnesses016,witnesses017,witnesses018,witnesses019,witnesses020,witnesses021,witnesses022,witnesses023,witnesses024,witnesses025,witnesses026,witnesses027,witnesses028,witnesses029,witnesses030,witnesses031,witnesses032,witnesses033,witnesses034,witnesses035,witnesses036,witnesses037,witnesses038,witnesses039,witnesses040,witnesses041,witnesses042,witnesses043,witnesses044,witnesses045,witnesses046,witnesses047,witnesses048,witnesses049,witnesses050,witnesses051,witnesses052,witnesses053]
theorem batchWitnesses_length (b : Fin 54) :
    (halfBatch 14 7 b 32).length ≤ (batchWitnesses b).length := by
  simp only [halfBatch, List.length_take, List.length_drop, lengthHalfCuts]
  fin_cases b <;> decide +kernel
theorem batchWitnesses_checked (b : Fin 54) :
    ((halfBatch 14 7 b 32).zip (batchWitnesses b)).all checkCut = true := by
  fin_cases b
  · exact witnesses000_checked
  · exact witnesses001_checked
  · exact witnesses002_checked
  · exact witnesses003_checked
  · exact witnesses004_checked
  · exact witnesses005_checked
  · exact witnesses006_checked
  · exact witnesses007_checked
  · exact witnesses008_checked
  · exact witnesses009_checked
  · exact witnesses010_checked
  · exact witnesses011_checked
  · exact witnesses012_checked
  · exact witnesses013_checked
  · exact witnesses014_checked
  · exact witnesses015_checked
  · exact witnesses016_checked
  · exact witnesses017_checked
  · exact witnesses018_checked
  · exact witnesses019_checked
  · exact witnesses020_checked
  · exact witnesses021_checked
  · exact witnesses022_checked
  · exact witnesses023_checked
  · exact witnesses024_checked
  · exact witnesses025_checked
  · exact witnesses026_checked
  · exact witnesses027_checked
  · exact witnesses028_checked
  · exact witnesses029_checked
  · exact witnesses030_checked
  · exact witnesses031_checked
  · exact witnesses032_checked
  · exact witnesses033_checked
  · exact witnesses034_checked
  · exact witnesses035_checked
  · exact witnesses036_checked
  · exact witnesses037_checked
  · exact witnesses038_checked
  · exact witnesses039_checked
  · exact witnesses040_checked
  · exact witnesses041_checked
  · exact witnesses042_checked
  · exact witnesses043_checked
  · exact witnesses044_checked
  · exact witnesses045_checked
  · exact witnesses046_checked
  · exact witnesses047_checked
  · exact witnesses048_checked
  · exact witnesses049_checked
  · exact witnesses050_checked
  · exact witnesses051_checked
  · exact witnesses052_checked
  · exact witnesses053_checked
theorem ame_14_7 : ∃ v : Config 14 7 → ℂ, AME v := by
  apply ame_of_all_inverse_certificates E (k := 7) (by decide) (by decide)
    (ZMod.finEquiv 7).toEquiv (Thirteen.primePhase 7) G G_symm
  exact fun A hA => halfCoverage (w := 32) (count := 54) (by decide)
    (by rw [lengthHalfCuts]; decide) batchWitnesses batchWitnesses_length batchWitnesses_checked hA
#print axioms ame_14_7
end Vienna35.PureCuts.Mother14Q7
