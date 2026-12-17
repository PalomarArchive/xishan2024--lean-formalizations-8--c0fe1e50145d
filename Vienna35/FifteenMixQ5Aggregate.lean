module
public import Vienna35.FifteenMixQ5Full00
public import Vienna35.FifteenMixQ5Full01
public import Vienna35.FifteenMixQ5Full02
public import Vienna35.FifteenMixQ5Full03
public import Vienna35.FifteenMixQ5Full04
public import Vienna35.FifteenMixQ5Deficient00
public import Vienna35.FifteenMixQ5Deficient01

@[expose] public section
namespace Vienna35.Fifteen

def allQ5Full := certQ5Full000 ++ certQ5Full001 ++ certQ5Full002 ++ certQ5Full003 ++ certQ5Full004 ++ certQ5Full005 ++ certQ5Full006 ++ certQ5Full007 ++ certQ5Full008 ++ certQ5Full009 ++ certQ5Full010 ++ certQ5Full011 ++ certQ5Full012 ++ certQ5Full013 ++ certQ5Full014 ++ certQ5Full015 ++ certQ5Full016 ++ certQ5Full017 ++ certQ5Full018 ++ certQ5Full019 ++ certQ5Full020 ++ certQ5Full021 ++ certQ5Full022 ++ certQ5Full023 ++ certQ5Full024 ++ certQ5Full025 ++ certQ5Full026 ++ certQ5Full027 ++ certQ5Full028 ++ certQ5Full029 ++ certQ5Full030 ++ certQ5Full031 ++ certQ5Full032 ++ certQ5Full033 ++ certQ5Full034 ++ certQ5Full035 ++ certQ5Full036 ++ certQ5Full037 ++ certQ5Full038 ++ certQ5Full039 ++ certQ5Full040 ++ certQ5Full041 ++ certQ5Full042
theorem allQ5Full_ok : allQ5Full.all checkQ5 = true := by
  simp only [allQ5Full,List.all_append,certQ5Full000_ok, certQ5Full001_ok, certQ5Full002_ok, certQ5Full003_ok, certQ5Full004_ok, certQ5Full005_ok, certQ5Full006_ok, certQ5Full007_ok, certQ5Full008_ok, certQ5Full009_ok, certQ5Full010_ok, certQ5Full011_ok, certQ5Full012_ok, certQ5Full013_ok, certQ5Full014_ok, certQ5Full015_ok, certQ5Full016_ok, certQ5Full017_ok, certQ5Full018_ok, certQ5Full019_ok, certQ5Full020_ok, certQ5Full021_ok, certQ5Full022_ok, certQ5Full023_ok, certQ5Full024_ok, certQ5Full025_ok, certQ5Full026_ok, certQ5Full027_ok, certQ5Full028_ok, certQ5Full029_ok, certQ5Full030_ok, certQ5Full031_ok, certQ5Full032_ok, certQ5Full033_ok, certQ5Full034_ok, certQ5Full035_ok, certQ5Full036_ok, certQ5Full037_ok, certQ5Full038_ok, certQ5Full039_ok, certQ5Full040_ok, certQ5Full041_ok, certQ5Full042_ok,Bool.and_self]

def allQ5Deficient := certQ5Deficient000 ++ certQ5Deficient001 ++ certQ5Deficient002 ++ certQ5Deficient003 ++ certQ5Deficient004 ++ certQ5Deficient005 ++ certQ5Deficient006 ++ certQ5Deficient007 ++ certQ5Deficient008 ++ certQ5Deficient009 ++ certQ5Deficient010 ++ certQ5Deficient011
theorem allQ5Deficient_ok : allQ5Deficient.all checkQ5 = true := by
  simp only [allQ5Deficient,List.all_append,certQ5Deficient000_ok, certQ5Deficient001_ok, certQ5Deficient002_ok, certQ5Deficient003_ok, certQ5Deficient004_ok, certQ5Deficient005_ok, certQ5Deficient006_ok, certQ5Deficient007_ok, certQ5Deficient008_ok, certQ5Deficient009_ok, certQ5Deficient010_ok, certQ5Deficient011_ok,Bool.and_self]

end Vienna35.Fifteen
