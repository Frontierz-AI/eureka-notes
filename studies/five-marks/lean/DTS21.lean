import Lengths

namespace Rulers

def rows21 : List Row := [
  ⟨21, 99, 147, 171⟩,
  ⟨7, 69, 135, 164⟩,
  ⟨25, 60, 154, 184⟩,
  ⟨4, 51, 134, 143⟩,
  ⟨18, 68, 149, 185⟩,
  ⟨19, 61, 151, 179⟩,
  ⟨8, 65, 141, 178⟩,
  ⟨22, 102, 158, 198⟩,
  ⟨1, 64, 138, 169⟩,
  ⟨23, 77, 163, 204⟩,
  ⟨32, 116, 174, 207⟩,
  ⟨11, 70, 155, 193⟩,
  ⟨17, 110, 162, 211⟩,
  ⟨15, 115, 161, 188⟩,
  ⟨5, 114, 153, 196⟩,
  ⟨13, 121, 165, 210⟩,
  ⟨16, 119, 172, 206⟩,
  ⟨14, 125, 180, 200⟩,
  ⟨6, 112, 183, 209⟩,
  ⟨2, 122, 189, 201⟩,
  ⟨3, 107, 195, 205⟩]

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem optimum21 : optimal 21 211 rows21 := by
  constructor
  · decide +kernel
  · intro l other v
    exact lower_scope v

theorem lengths21 : (rows21.map Row.d).sum = 4001 := by
  decide +kernel

theorem hole21 : 208 ∉ rows21.flatMap Row.diffs := by
  decide +kernel

theorem minimum21 (l : ℕ) (other : List Row) (v : valid 21 l other) :
    (rows21.map Row.d).sum ≤ (other.map Row.d).sum :=
  minimum_sum (by decide +kernel) l other v

#print axioms optimum21
#print axioms lengths21
#print axioms hole21
#print axioms minimum21
end Rulers
