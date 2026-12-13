import Lengths

namespace Rulers

def rows5 : List Row := [
  ⟨5, 16, 35, 43⟩,
  ⟨1, 18, 33, 40⟩,
  ⟨2, 26, 36, 49⟩,
  ⟨4, 29, 41, 50⟩,
  ⟨3, 31, 45, 51⟩]

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem optimum5 : optimal 5 51 rows5 := by
  constructor
  · decide +kernel
  · intro l other v
    exact lower_scope v

theorem lengths5 : (rows5.map Row.d).sum = 233 := by
  decide +kernel

theorem hole5 : 44 ∉ rows5.flatMap Row.diffs := by
  decide +kernel

theorem minimum5 (l : ℕ) (other : List Row) (v : valid 5 l other) :
    (rows5.map Row.d).sum ≤ (other.map Row.d).sum :=
  minimum_sum (by decide +kernel) l other v

#print axioms optimum5
#print axioms lengths5
#print axioms hole5
#print axioms minimum5
end Rulers
