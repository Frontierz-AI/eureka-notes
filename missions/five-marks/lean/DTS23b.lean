import Lengths

namespace Rulers

def rows23b : List Row := [
  ⟨28, 71, 166, 208⟩,
  ⟨23, 85, 163, 215⟩,
  ⟨14, 75, 155, 203⟩,
  ⟨4, 54, 146, 183⟩,
  ⟨2, 66, 145, 160⟩,
  ⟨26, 103, 170, 225⟩,
  ⟨20, 69, 167, 188⟩,
  ⟨24, 68, 172, 201⟩,
  ⟨8, 73, 157, 173⟩,
  ⟨3, 56, 153, 164⟩,
  ⟨36, 117, 187, 227⟩,
  ⟨30, 135, 182, 223⟩,
  ⟨22, 131, 176, 222⟩,
  ⟨25, 107, 181, 220⟩,
  ⟨27, 123, 186, 224⟩,
  ⟨12, 72, 174, 206⟩,
  ⟨6, 124, 175, 210⟩,
  ⟨13, 125, 184, 218⟩,
  ⟨18, 139, 196, 229⟩,
  ⟨5, 132, 190, 221⟩,
  ⟨9, 120, 207, 226⟩,
  ⟨7, 83, 209, 219⟩,
  ⟨1, 115, 214, 231⟩]

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem optimum23b : optimal 23 231 rows23b := by
  constructor
  · decide +kernel
  · intro l other v
    exact lower_scope v

theorem lengths23b : (rows23b.map Row.d).sum = 4796 := by
  decide +kernel

theorem hole23b : 228 ∉ rows23b.flatMap Row.diffs := by
  decide +kernel

theorem minimum23b (l : ℕ) (other : List Row) (v : valid 23 l other) :
    (rows23b.map Row.d).sum ≤ (other.map Row.d).sum :=
  minimum_sum (by decide +kernel) l other v

#print axioms optimum23b
#print axioms lengths23b
#print axioms hole23b
#print axioms minimum23b
end Rulers
