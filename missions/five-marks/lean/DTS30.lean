import Lengths

namespace Rulers

def rows30 : List Row := [
  ⟨7, 162, 272, 298⟩,
  ⟨1, 118, 281, 297⟩,
  ⟨18, 100, 260, 295⟩,
  ⟨8, 182, 247, 294⟩,
  ⟨24, 171, 254, 293⟩,
  ⟨4, 143, 221, 288⟩,
  ⟨2, 150, 234, 287⟩,
  ⟨31, 169, 250, 283⟩,
  ⟨29, 92, 233, 282⟩,
  ⟨17, 128, 231, 279⟩,
  ⟨20, 166, 225, 275⟩,
  ⟨6, 131, 222, 264⟩,
  ⟨9, 168, 257, 270⟩,
  ⟨44, 96, 228, 289⟩,
  ⟨40, 164, 241, 299⟩,
  ⟨51, 120, 236, 300⟩,
  ⟨15, 173, 196, 266⟩,
  ⟨5, 71, 213, 223⟩,
  ⟨14, 104, 202, 290⟩,
  ⟨12, 107, 212, 268⟩,
  ⟨34, 121, 206, 278⟩,
  ⟨3, 130, 229, 274⟩,
  ⟨28, 134, 220, 263⟩,
  ⟨32, 94, 207, 243⟩,
  ⟨11, 108, 187, 209⟩,
  ⟨54, 177, 237, 292⟩,
  ⟨21, 191, 210, 267⟩,
  ⟨46, 119, 199, 273⟩,
  ⟨25, 165, 203, 240⟩,
  ⟨27, 68, 194, 224⟩]

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem optimum30 : optimal 30 300 rows30 := by
  constructor
  · decide +kernel
  · intro l other v
    exact lower_scope v

theorem lengths30 : (rows30.map Row.d).sum = 8203 := by
  decide +kernel

#print axioms optimum30
#print axioms lengths30
end Rulers
