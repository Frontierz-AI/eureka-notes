import Lengths

namespace Rulers

def rows19 : List Row := [
  ⟨18, 84, 140, 176⟩,
  ⟨4, 101, 148, 188⟩,
  ⟨3, 64, 121, 126⟩,
  ⟨17, 107, 153, 182⟩,
  ⟨22, 98, 157, 189⟩,
  ⟨8, 79, 128, 137⟩,
  ⟨10, 54, 134, 169⟩,
  ⟨11, 111, 152, 179⟩,
  ⟨15, 108, 160, 185⟩,
  ⟨1, 104, 174, 187⟩,
  ⟨2, 53, 116, 149⟩,
  ⟨26, 95, 143, 181⟩,
  ⟨12, 42, 131, 154⟩,
  ⟨7, 50, 132, 163⟩,
  ⟨19, 74, 146, 183⟩,
  ⟨20, 65, 150, 171⟩,
  ⟨6, 105, 139, 178⟩,
  ⟨24, 102, 162, 190⟩,
  ⟨14, 81, 175, 191⟩]

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem optimum19 : optimal 19 191 rows19 := by
  constructor
  · decide +kernel
  · intro l other v
    exact lower_scope v

theorem lengths19 : (rows19.map Row.d).sum = 3278 := by
  decide +kernel

theorem hole19 : 180 ∉ rows19.flatMap Row.diffs := by
  decide +kernel

theorem minimum19 (l : ℕ) (other : List Row) (v : valid 19 l other) :
    (rows19.map Row.d).sum ≤ (other.map Row.d).sum :=
  minimum_sum (by decide +kernel) l other v

#print axioms optimum19
#print axioms lengths19
#print axioms hole19
#print axioms minimum19
end Rulers
