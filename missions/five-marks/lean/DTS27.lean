import Lengths

namespace Rulers

def rows27 : List Row := [
  ⟨7, 178, 241, 267⟩,
  ⟨1, 130, 250, 266⟩,
  ⟨18, 84, 229, 264⟩,
  ⟨8, 156, 216, 263⟩,
  ⟨24, 111, 223, 262⟩,
  ⟨19, 122, 215, 261⟩,
  ⟨4, 108, 190, 257⟩,
  ⟨2, 162, 203, 256⟩,
  ⟨31, 164, 219, 252⟩,
  ⟨29, 119, 202, 251⟩,
  ⟨17, 138, 200, 248⟩,
  ⟨32, 101, 207, 245⟩,
  ⟨20, 85, 194, 244⟩,
  ⟨28, 99, 204, 240⟩,
  ⟨27, 161, 206, 236⟩,
  ⟨3, 98, 184, 198⟩,
  ⟨6, 137, 191, 233⟩,
  ⟨9, 167, 226, 239⟩,
  ⟨44, 118, 197, 258⟩,
  ⟨21, 77, 168, 193⟩,
  ⟨40, 113, 210, 268⟩,
  ⟨51, 127, 205, 269⟩,
  ⟨15, 143, 165, 235⟩,
  ⟨5, 57, 182, 192⟩,
  ⟨12, 169, 237, 271⟩,
  ⟨23, 146, 189, 270⟩,
  ⟨11, 126, 163, 243⟩]

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem optimum27 : optimal 27 271 rows27 := by
  constructor
  · decide +kernel
  · intro l other v
    exact lower_scope v

theorem lengths27 : (rows27.map Row.d).sum = 6681 := by
  decide +kernel

theorem hole27 : 114 ∉ rows27.flatMap Row.diffs := by
  decide +kernel

#print axioms optimum27
#print axioms lengths27
#print axioms hole27
end Rulers
