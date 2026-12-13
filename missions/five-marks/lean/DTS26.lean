import Lengths

namespace Rulers

def rows26 : List Row := [
  ⟨7, 133, 232, 258⟩,
  ⟨1, 86, 241, 257⟩,
  ⟨18, 108, 220, 255⟩,
  ⟨8, 104, 207, 254⟩,
  ⟨24, 93, 214, 253⟩,
  ⟨19, 117, 206, 252⟩,
  ⟨12, 92, 228, 250⟩,
  ⟨4, 118, 181, 248⟩,
  ⟨2, 142, 194, 247⟩,
  ⟨31, 128, 210, 243⟩,
  ⟨29, 148, 193, 242⟩,
  ⟨17, 100, 191, 239⟩,
  ⟨32, 120, 198, 236⟩,
  ⟨20, 129, 185, 235⟩,
  ⟨11, 157, 180, 234⟩,
  ⟨28, 152, 195, 231⟩,
  ⟨27, 84, 197, 227⟩,
  ⟨3, 134, 175, 189⟩,
  ⟨6, 71, 182, 224⟩,
  ⟨9, 68, 217, 230⟩,
  ⟨44, 154, 188, 249⟩,
  ⟨21, 122, 159, 184⟩,
  ⟨40, 127, 201, 259⟩,
  ⟨51, 123, 196, 260⟩,
  ⟨15, 75, 156, 226⟩,
  ⟨5, 107, 173, 183⟩]

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem optimum26 : optimal 26 260 rows26 := by
  constructor
  · decide +kernel
  · intro l other v
    exact lower_scope v

theorem lengths26 : (rows26.map Row.d).sum = 6165 := by
  decide +kernel

#print axioms optimum26
#print axioms lengths26
end Rulers
