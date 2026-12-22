import Lengths

namespace Rulers

def rows6 : List Row := [
  ⟨9, 32, 46, 56⟩,
  ⟨2, 33, 44, 60⟩,
  ⟨3, 29, 41, 48⟩,
  ⟨1, 18, 40, 53⟩,
  ⟨6, 21, 49, 57⟩,
  ⟨4, 34, 54, 59⟩]

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem optimum6 : optimal 6 60 rows6 := by
  constructor
  · decide +kernel
  · intro l other v
    exact lower_scope v

theorem lengths6 : (rows6.map Row.d).sum = 333 := by
  decide +kernel

theorem minimum6 (l : ℕ) (other : List Row) (v : valid 6 l other) :
    (rows6.map Row.d).sum ≤ (other.map Row.d).sum :=
  minimum_sum (by decide +kernel) l other v

#print axioms optimum6
#print axioms lengths6
#print axioms minimum6
end Rulers
