module
public import Vienna35.FifteenMixQ4Full00
public import Vienna35.FifteenMixQ4Full01
public import Vienna35.FifteenMixQ4Full02
public import Vienna35.FifteenMixQ4Full03
public import Vienna35.FifteenMixQ4Full04
public import Vienna35.FifteenMixQ4Deficient00
public import Vienna35.FifteenMixQ4Deficient01
public import Vienna35.FifteenMixQ4Deficient02
public import Vienna35.FifteenMixQ4Deficient03

@[expose] public section
namespace Vienna35.Fifteen

def allQ4Full := certQ4Full000 ++ certQ4Full001 ++ certQ4Full002 ++ certQ4Full003 ++ certQ4Full004 ++ certQ4Full005 ++ certQ4Full006 ++ certQ4Full007 ++ certQ4Full008 ++ certQ4Full009 ++ certQ4Full010 ++ certQ4Full011 ++ certQ4Full012 ++ certQ4Full013 ++ certQ4Full014 ++ certQ4Full015 ++ certQ4Full016 ++ certQ4Full017 ++ certQ4Full018 ++ certQ4Full019 ++ certQ4Full020 ++ certQ4Full021 ++ certQ4Full022 ++ certQ4Full023 ++ certQ4Full024 ++ certQ4Full025 ++ certQ4Full026 ++ certQ4Full027 ++ certQ4Full028 ++ certQ4Full029 ++ certQ4Full030 ++ certQ4Full031 ++ certQ4Full032 ++ certQ4Full033 ++ certQ4Full034 ++ certQ4Full035 ++ certQ4Full036 ++ certQ4Full037 ++ certQ4Full038 ++ certQ4Full039 ++ certQ4Full040
theorem allQ4Full_ok : allQ4Full.all checkQ4 = true := by
  simp only [allQ4Full,List.all_append,certQ4Full000_ok, certQ4Full001_ok, certQ4Full002_ok, certQ4Full003_ok, certQ4Full004_ok, certQ4Full005_ok, certQ4Full006_ok, certQ4Full007_ok, certQ4Full008_ok, certQ4Full009_ok, certQ4Full010_ok, certQ4Full011_ok, certQ4Full012_ok, certQ4Full013_ok, certQ4Full014_ok, certQ4Full015_ok, certQ4Full016_ok, certQ4Full017_ok, certQ4Full018_ok, certQ4Full019_ok, certQ4Full020_ok, certQ4Full021_ok, certQ4Full022_ok, certQ4Full023_ok, certQ4Full024_ok, certQ4Full025_ok, certQ4Full026_ok, certQ4Full027_ok, certQ4Full028_ok, certQ4Full029_ok, certQ4Full030_ok, certQ4Full031_ok, certQ4Full032_ok, certQ4Full033_ok, certQ4Full034_ok, certQ4Full035_ok, certQ4Full036_ok, certQ4Full037_ok, certQ4Full038_ok, certQ4Full039_ok, certQ4Full040_ok,Bool.and_self]

def allQ4Deficient := certQ4Deficient000 ++ certQ4Deficient001 ++ certQ4Deficient002 ++ certQ4Deficient003 ++ certQ4Deficient004 ++ certQ4Deficient005 ++ certQ4Deficient006 ++ certQ4Deficient007 ++ certQ4Deficient008 ++ certQ4Deficient009 ++ certQ4Deficient010 ++ certQ4Deficient011 ++ certQ4Deficient012 ++ certQ4Deficient013 ++ certQ4Deficient014 ++ certQ4Deficient015 ++ certQ4Deficient016 ++ certQ4Deficient017 ++ certQ4Deficient018 ++ certQ4Deficient019 ++ certQ4Deficient020 ++ certQ4Deficient021 ++ certQ4Deficient022 ++ certQ4Deficient023 ++ certQ4Deficient024 ++ certQ4Deficient025 ++ certQ4Deficient026 ++ certQ4Deficient027 ++ certQ4Deficient028 ++ certQ4Deficient029 ++ certQ4Deficient030 ++ certQ4Deficient031 ++ certQ4Deficient032 ++ certQ4Deficient033 ++ certQ4Deficient034 ++ certQ4Deficient035 ++ certQ4Deficient036 ++ certQ4Deficient037
theorem allQ4Deficient_ok : allQ4Deficient.all checkQ4 = true := by
  simp only [allQ4Deficient,List.all_append,certQ4Deficient000_ok, certQ4Deficient001_ok, certQ4Deficient002_ok, certQ4Deficient003_ok, certQ4Deficient004_ok, certQ4Deficient005_ok, certQ4Deficient006_ok, certQ4Deficient007_ok, certQ4Deficient008_ok, certQ4Deficient009_ok, certQ4Deficient010_ok, certQ4Deficient011_ok, certQ4Deficient012_ok, certQ4Deficient013_ok, certQ4Deficient014_ok, certQ4Deficient015_ok, certQ4Deficient016_ok, certQ4Deficient017_ok, certQ4Deficient018_ok, certQ4Deficient019_ok, certQ4Deficient020_ok, certQ4Deficient021_ok, certQ4Deficient022_ok, certQ4Deficient023_ok, certQ4Deficient024_ok, certQ4Deficient025_ok, certQ4Deficient026_ok, certQ4Deficient027_ok, certQ4Deficient028_ok, certQ4Deficient029_ok, certQ4Deficient030_ok, certQ4Deficient031_ok, certQ4Deficient032_ok, certQ4Deficient033_ok, certQ4Deficient034_ok, certQ4Deficient035_ok, certQ4Deficient036_ok, certQ4Deficient037_ok,Bool.and_self]

end Vienna35.Fifteen
