import Lengths

namespace Rulers

def rows12 : List Row := [
  ⟨1, 58, 77, 80⟩,
  ⟨2, 72, 100, 117⟩,
  ⟨4, 29, 85, 96⟩,
  ⟨5, 65, 95, 116⟩,
  ⟨6, 68, 107, 120⟩,
  ⟨7, 40, 82, 106⟩,
  ⟨8, 54, 91, 118⟩,
  ⟨9, 44, 87, 113⟩,
  ⟨10, 63, 94, 112⟩,
  ⟨12, 50, 86, 109⟩,
  ⟨14, 48, 103, 119⟩,
  ⟨15, 47, 88, 108⟩]

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem optimum12 : optimal 12 120 rows12 := by
  constructor
  · decide +kernel
  · intro l other v
    exact lower_scope v

theorem lengths12 : (rows12.map Row.d).sum = 1314 := by
  decide +kernel

theorem minimum12 (l : ℕ) (other : List Row) (v : valid 12 l other) :
    (rows12.map Row.d).sum ≤ (other.map Row.d).sum :=
  minimum_sum (by decide +kernel) l other v

#print axioms optimum12
#print axioms lengths12
#print axioms minimum12
end Rulers
