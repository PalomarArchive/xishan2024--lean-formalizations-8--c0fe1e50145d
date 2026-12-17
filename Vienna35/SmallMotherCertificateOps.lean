module
public import Vienna35.PureCutCertificate
public import Vienna35.SmallMotherFields

@[expose] public section
namespace Vienna35.PureCuts

def f8Encoding : FieldEncoding MotherF8 where
  decode := motherF8Decode
  add := motherF8Add
  mul := motherF8Mul
  zero := motherF8_decode_zero
  one := motherF8_decode_one
  map_add := motherF8_decode_add
  map_mul := motherF8_decode_mul

def f9Encoding : FieldEncoding MotherF9 where
  decode := motherF9Decode
  add := motherF9Add
  mul := motherF9Mul
  zero := motherF9_decode_zero
  one := motherF9_decode_one
  map_add := motherF9_decode_add
  map_mul := motherF9_decode_mul

end Vienna35.PureCuts
