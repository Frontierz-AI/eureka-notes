import Lengths

namespace Rulers

def rows28 : List Row := [
  ⟨7, 140, 252, 278⟩,
  ⟨1, 86, 261, 277⟩,
  ⟨18, 160, 240, 275⟩,
  ⟨8, 131, 227, 274⟩,
  ⟨24, 116, 234, 273⟩,
  ⟨19, 109, 226, 272⟩,
  ⟨4, 139, 201, 268⟩,
  ⟨2, 146, 214, 267⟩,
  ⟨31, 141, 230, 263⟩,
  ⟨29, 100, 213, 262⟩,
  ⟨17, 166, 211, 259⟩,
  ⟨20, 173, 205, 255⟩,
  ⟨11, 178, 200, 254⟩,
  ⟨28, 156, 215, 251⟩,
  ⟨27, 174, 217, 247⟩,
  ⟨6, 136, 202, 244⟩,
  ⟨9, 159, 237, 250⟩,
  ⟨44, 170, 208, 269⟩,
  ⟨21, 127, 179, 204⟩,
  ⟨40, 134, 221, 279⟩,
  ⟨51, 132, 216, 280⟩,
  ⟨15, 75, 176, 246⟩,
  ⟨5, 79, 193, 203⟩,
  ⟨14, 119, 182, 270⟩,
  ⟨12, 137, 192, 248⟩,
  ⟨34, 103, 186, 258⟩,
  ⟨23, 120, 177, 218⟩,
  ⟨3, 107, 172, 209⟩]

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem optimum28 : optimal 28 280 rows28 := by
  constructor
  · decide +kernel
  · intro l other v
    exact lower_scope v

theorem lengths28 : (rows28.map Row.d).sum = 7153 := by
  decide +kernel

#print axioms optimum28
#print axioms lengths28
end Rulers
