import Lengths

namespace Rulers

def rows24 : List Row := [
  ⟨1, 127, 235, 240⟩,
  ⟨2, 59, 160, 180⟩,
  ⟨3, 142, 208, 223⟩,
  ⟨4, 144, 211, 217⟩,
  ⟨7, 75, 152, 161⟩,
  ⟨8, 55, 157, 179⟩,
  ⟨10, 143, 219, 232⟩,
  ⟨11, 122, 173, 215⟩,
  ⟨12, 135, 199, 238⟩,
  ⟨14, 114, 167, 184⟩,
  ⟨16, 136, 185, 230⟩,
  ⟨18, 90, 168, 224⟩,
  ⟨19, 65, 174, 202⟩,
  ⟨21, 119, 193, 237⟩,
  ⟨23, 130, 182, 218⟩,
  ⟨24, 95, 175, 236⟩,
  ⟨25, 129, 189, 221⟩,
  ⟨26, 138, 192, 229⟩,
  ⟨27, 132, 190, 228⟩,
  ⟨29, 79, 176, 210⟩,
  ⟨30, 99, 186, 227⟩,
  ⟨31, 115, 177, 225⟩,
  ⟨33, 116, 198, 233⟩,
  ⟨40, 125, 188, 231⟩]

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem optimum24 : optimal 24 240 rows24 := by
  constructor
  · decide +kernel
  · intro l other v
    exact lower_scope v

theorem lengths24 : (rows24.map Row.d).sum = 5220 := by
  decide +kernel

theorem minimum24 (l : ℕ) (other : List Row) (v : valid 24 l other) :
    (rows24.map Row.d).sum ≤ (other.map Row.d).sum :=
  minimum_sum (by decide +kernel) l other v

theorem improvement24 :
    4020 * (rows24.map Row.d).sum < 3637 * (10 * 24^2 + 24) := by
  decide +kernel

#print axioms optimum24
#print axioms lengths24
#print axioms minimum24
#print axioms improvement24
end Rulers
