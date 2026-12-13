import Lengths

namespace Rulers

def rows23 : List Row := [
  ⟨10, 66, 191, 231⟩,
  ⟨7, 113, 204, 230⟩,
  ⟨1, 80, 213, 229⟩,
  ⟨18, 123, 192, 227⟩,
  ⟨8, 128, 179, 226⟩,
  ⟨24, 124, 186, 225⟩,
  ⟨19, 153, 178, 224⟩,
  ⟨12, 114, 200, 222⟩,
  ⟨2, 76, 166, 219⟩,
  ⟨31, 94, 182, 215⟩,
  ⟨17, 129, 163, 211⟩,
  ⟨32, 109, 170, 208⟩,
  ⟨20, 115, 157, 207⟩,
  ⟨11, 84, 152, 206⟩,
  ⟨28, 49, 167, 203⟩,
  ⟨15, 111, 155, 198⟩,
  ⟨5, 57, 150, 173⟩,
  ⟨27, 72, 169, 199⟩,
  ⟨3, 58, 147, 161⟩,
  ⟨9, 119, 189, 202⟩,
  ⟨29, 136, 177, 214⟩,
  ⟨6, 65, 132, 196⟩,
  ⟨4, 85, 160, 220⟩]

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem optimum23 : optimal 23 231 rows23 := by
  constructor
  · decide +kernel
  · intro l other v
    exact lower_scope v

theorem lengths23 : (rows23.map Row.d).sum = 4846 := by
  decide +kernel

theorem hole23 : 130 ∉ rows23.flatMap Row.diffs := by
  decide +kernel

#print axioms optimum23
#print axioms lengths23
#print axioms hole23
end Rulers
