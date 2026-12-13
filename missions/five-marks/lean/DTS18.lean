import Lengths

namespace Rulers

def rows18 : List Row := [
  ⟨1, 45, 113, 129⟩,
  ⟨2, 104, 145, 168⟩,
  ⟨3, 38, 118, 139⟩,
  ⟨4, 86, 169, 178⟩,
  ⟨5, 95, 127, 160⟩,
  ⟨6, 99, 148, 176⟩,
  ⟨7, 59, 116, 126⟩,
  ⟨8, 87, 138, 175⟩,
  ⟨11, 54, 125, 151⟩,
  ⟨12, 58, 133, 164⟩,
  ⟨13, 66, 157, 171⟩,
  ⟨15, 62, 135, 162⟩,
  ⟨17, 56, 134, 163⟩,
  ⟨18, 81, 141, 177⟩,
  ⟨19, 108, 156, 180⟩,
  ⟨20, 70, 131, 173⟩,
  ⟨22, 98, 132, 172⟩,
  ⟨25, 94, 149, 179⟩]

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem optimum18 : optimal 18 180 rows18 := by
  constructor
  · decide +kernel
  · intro l other v
    exact lower_scope v

theorem lengths18 : (rows18.map Row.d).sum = 2943 := by
  decide +kernel

theorem minimum18 (l : ℕ) (other : List Row) (v : valid 18 l other) :
    (rows18.map Row.d).sum ≤ (other.map Row.d).sum :=
  minimum_sum (by decide +kernel) l other v

theorem improvement18 :
    4020 * (rows18.map Row.d).sum < 3637 * (10 * 18^2 + 18) := by
  decide +kernel

#print axioms optimum18
#print axioms lengths18
#print axioms minimum18
#print axioms improvement18
end Rulers
