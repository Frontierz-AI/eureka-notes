import Lengths

namespace Rulers

def rows22 : List Row := [
  ⟨1, 52, 139, 159⟩,
  ⟨2, 55, 151, 166⟩,
  ⟨3, 61, 136, 147⟩,
  ⟨4, 132, 198, 204⟩,
  ⟨5, 117, 181, 212⟩,
  ⟨7, 121, 202, 210⟩,
  ⟨9, 129, 183, 208⟩,
  ⟨10, 126, 206, 219⟩,
  ⟨12, 62, 160, 192⟩,
  ⟨14, 71, 154, 171⟩,
  ⟨16, 125, 172, 217⟩,
  ⟨18, 106, 155, 211⟩,
  ⟨19, 67, 161, 189⟩,
  ⟨21, 123, 162, 186⟩,
  ⟨22, 82, 167, 213⟩,
  ⟨23, 127, 169, 205⟩,
  ⟨26, 103, 179, 216⟩,
  ⟨27, 118, 177, 215⟩,
  ⟨29, 73, 163, 197⟩,
  ⟨30, 99, 173, 214⟩,
  ⟨33, 101, 185, 220⟩,
  ⟨40, 110, 175, 218⟩]

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem optimum22 : optimal 22 220 rows22 := by
  constructor
  · decide +kernel
  · intro l other v
    exact lower_scope v

theorem lengths22 : (rows22.map Row.d).sum = 4389 := by
  decide +kernel

theorem minimum22 (l : ℕ) (other : List Row) (v : valid 22 l other) :
    (rows22.map Row.d).sum ≤ (other.map Row.d).sum :=
  minimum_sum (by decide +kernel) l other v

theorem improvement22 :
    4020 * (rows22.map Row.d).sum < 3637 * (10 * 22^2 + 22) := by
  decide +kernel

#print axioms optimum22
#print axioms lengths22
#print axioms minimum22
#print axioms improvement22
end Rulers
