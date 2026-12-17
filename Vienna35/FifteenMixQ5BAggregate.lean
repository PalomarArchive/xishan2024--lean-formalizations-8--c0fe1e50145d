module
public import Vienna35.FifteenMixQ5BFull00
public import Vienna35.FifteenMixQ5BFull01
public import Vienna35.FifteenMixQ5BFull02
public import Vienna35.FifteenMixQ5BFull03
public import Vienna35.FifteenMixQ5BFull04
public import Vienna35.FifteenMixQ5BDeficient00
public import Vienna35.FifteenMixQ5BDeficient01

@[expose] public section
namespace Vienna35.Fifteen

def allQ5BFull := certQ5BFull000 ++ certQ5BFull001 ++ certQ5BFull002 ++ certQ5BFull003 ++ certQ5BFull004 ++ certQ5BFull005 ++ certQ5BFull006 ++ certQ5BFull007 ++ certQ5BFull008 ++ certQ5BFull009 ++ certQ5BFull010 ++ certQ5BFull011 ++ certQ5BFull012 ++ certQ5BFull013 ++ certQ5BFull014 ++ certQ5BFull015 ++ certQ5BFull016 ++ certQ5BFull017 ++ certQ5BFull018 ++ certQ5BFull019 ++ certQ5BFull020 ++ certQ5BFull021 ++ certQ5BFull022 ++ certQ5BFull023 ++ certQ5BFull024 ++ certQ5BFull025 ++ certQ5BFull026 ++ certQ5BFull027 ++ certQ5BFull028 ++ certQ5BFull029 ++ certQ5BFull030 ++ certQ5BFull031 ++ certQ5BFull032 ++ certQ5BFull033 ++ certQ5BFull034 ++ certQ5BFull035 ++ certQ5BFull036 ++ certQ5BFull037 ++ certQ5BFull038 ++ certQ5BFull039 ++ certQ5BFull040 ++ certQ5BFull041
theorem allQ5BFull_ok : allQ5BFull.all checkQ5B = true := by
  simp only [allQ5BFull,List.all_append,certQ5BFull000_ok, certQ5BFull001_ok, certQ5BFull002_ok, certQ5BFull003_ok, certQ5BFull004_ok, certQ5BFull005_ok, certQ5BFull006_ok, certQ5BFull007_ok, certQ5BFull008_ok, certQ5BFull009_ok, certQ5BFull010_ok, certQ5BFull011_ok, certQ5BFull012_ok, certQ5BFull013_ok, certQ5BFull014_ok, certQ5BFull015_ok, certQ5BFull016_ok, certQ5BFull017_ok, certQ5BFull018_ok, certQ5BFull019_ok, certQ5BFull020_ok, certQ5BFull021_ok, certQ5BFull022_ok, certQ5BFull023_ok, certQ5BFull024_ok, certQ5BFull025_ok, certQ5BFull026_ok, certQ5BFull027_ok, certQ5BFull028_ok, certQ5BFull029_ok, certQ5BFull030_ok, certQ5BFull031_ok, certQ5BFull032_ok, certQ5BFull033_ok, certQ5BFull034_ok, certQ5BFull035_ok, certQ5BFull036_ok, certQ5BFull037_ok, certQ5BFull038_ok, certQ5BFull039_ok, certQ5BFull040_ok, certQ5BFull041_ok,Bool.and_self]

def allQ5BDeficient := certQ5BDeficient000 ++ certQ5BDeficient001 ++ certQ5BDeficient002 ++ certQ5BDeficient003 ++ certQ5BDeficient004 ++ certQ5BDeficient005 ++ certQ5BDeficient006 ++ certQ5BDeficient007 ++ certQ5BDeficient008 ++ certQ5BDeficient009 ++ certQ5BDeficient010 ++ certQ5BDeficient011 ++ certQ5BDeficient012 ++ certQ5BDeficient013
theorem allQ5BDeficient_ok : allQ5BDeficient.all checkQ5B = true := by
  simp only [allQ5BDeficient,List.all_append,certQ5BDeficient000_ok, certQ5BDeficient001_ok, certQ5BDeficient002_ok, certQ5BDeficient003_ok, certQ5BDeficient004_ok, certQ5BDeficient005_ok, certQ5BDeficient006_ok, certQ5BDeficient007_ok, certQ5BDeficient008_ok, certQ5BDeficient009_ok, certQ5BDeficient010_ok, certQ5BDeficient011_ok, certQ5BDeficient012_ok, certQ5BDeficient013_ok,Bool.and_self]

end Vienna35.Fifteen
