import Lengths

namespace Rulers

def rows25 : List Row := [
  ⟨7, 153, 225, 251⟩,
  ⟨1, 142, 234, 250⟩,
  ⟨18, 84, 213, 248⟩,
  ⟨8, 114, 200, 247⟩,
  ⟨24, 103, 207, 246⟩,
  ⟨19, 140, 199, 245⟩,
  ⟨12, 109, 221, 243⟩,
  ⟨4, 91, 174, 241⟩,
  ⟨2, 117, 187, 240⟩,
  ⟨31, 147, 203, 236⟩,
  ⟨29, 124, 186, 235⟩,
  ⟨17, 102, 184, 232⟩,
  ⟨32, 154, 191, 229⟩,
  ⟨20, 77, 178, 228⟩,
  ⟨11, 139, 173, 227⟩,
  ⟨28, 69, 188, 224⟩,
  ⟨15, 125, 176, 219⟩,
  ⟨5, 45, 171, 194⟩,
  ⟨27, 100, 190, 220⟩,
  ⟨3, 55, 168, 182⟩,
  ⟨6, 99, 175, 217⟩,
  ⟨9, 145, 210, 223⟩,
  ⟨44, 107, 181, 242⟩,
  ⟨21, 81, 152, 177⟩,
  ⟨10, 68, 148, 212⟩]

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem optimum25 : optimal 25 251 rows25 := by
  constructor
  · decide +kernel
  · intro l other v
    exact lower_scope v

theorem lengths25 : (rows25.map Row.d).sum = 5708 := by
  decide +kernel

theorem hole25 : 132 ∉ rows25.flatMap Row.diffs := by
  decide +kernel

#print axioms optimum25
#print axioms lengths25
#print axioms hole25
end Rulers
