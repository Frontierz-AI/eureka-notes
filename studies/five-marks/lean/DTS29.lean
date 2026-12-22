import Lengths

namespace Rulers

def rows29 : List Row := [
  ⟨7, 151, 263, 289⟩,
  ⟨1, 111, 272, 288⟩,
  ⟨18, 173, 251, 286⟩,
  ⟨8, 103, 238, 285⟩,
  ⟨24, 130, 245, 284⟩,
  ⟨19, 152, 237, 283⟩,
  ⟨4, 121, 212, 279⟩,
  ⟨2, 170, 225, 278⟩,
  ⟨31, 94, 241, 274⟩,
  ⟨29, 186, 224, 273⟩,
  ⟨17, 136, 222, 270⟩,
  ⟨20, 162, 216, 266⟩,
  ⟨27, 153, 228, 258⟩,
  ⟨6, 156, 213, 255⟩,
  ⟨9, 77, 248, 261⟩,
  ⟨44, 160, 219, 280⟩,
  ⟨21, 114, 190, 215⟩,
  ⟨40, 109, 232, 290⟩,
  ⟨51, 148, 227, 291⟩,
  ⟨15, 98, 187, 257⟩,
  ⟨5, 65, 204, 214⟩,
  ⟨14, 141, 193, 281⟩,
  ⟨12, 74, 203, 259⟩,
  ⟨34, 124, 197, 269⟩,
  ⟨23, 107, 188, 229⟩,
  ⟨3, 128, 220, 265⟩,
  ⟨28, 174, 211, 254⟩,
  ⟨32, 132, 198, 234⟩,
  ⟨11, 82, 178, 200⟩]

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem optimum29 : optimal 29 291 rows29 := by
  constructor
  · decide +kernel
  · intro l other v
    exact lower_scope v

theorem lengths29 : (rows29.map Row.d).sum = 7667 := by
  decide +kernel

theorem hole29 : 164 ∉ rows29.flatMap Row.diffs := by
  decide +kernel

#print axioms optimum29
#print axioms lengths29
#print axioms hole29
end Rulers
