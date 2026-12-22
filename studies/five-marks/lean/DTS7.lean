import Lengths

namespace Rulers

def rows7 : List Row := [
  ⟨2, 17, 44, 53⟩,
  ⟨6, 41, 55, 71⟩,
  ⟨7, 39, 52, 70⟩,
  ⟨10, 34, 56, 67⟩,
  ⟨1, 20, 48, 60⟩,
  ⟨4, 25, 54, 62⟩,
  ⟨3, 26, 64, 69⟩]

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem optimum7 : optimal 7 71 rows7 := by
  constructor
  · decide +kernel
  · intro l other v
    exact lower_scope v

theorem lengths7 : (rows7.map Row.d).sum = 452 := by
  decide +kernel

theorem hole7 : 68 ∉ rows7.flatMap Row.diffs := by
  decide +kernel

theorem minimum7 (l : ℕ) (other : List Row) (v : valid 7 l other) :
    (rows7.map Row.d).sum ≤ (other.map Row.d).sum :=
  minimum_sum (by decide +kernel) l other v

#print axioms optimum7
#print axioms lengths7
#print axioms hole7
#print axioms minimum7
end Rulers
