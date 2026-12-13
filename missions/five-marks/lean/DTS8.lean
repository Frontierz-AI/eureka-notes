import Lengths

namespace Rulers

def rows8 : List Row := [
  ⟨1, 28, 50, 52⟩,
  ⟨4, 48, 57, 74⟩,
  ⟨8, 29, 62, 76⟩,
  ⟨10, 45, 65, 77⟩,
  ⟨7, 38, 63, 78⟩,
  ⟨3, 42, 61, 72⟩,
  ⟨5, 46, 64, 80⟩,
  ⟨6, 43, 66, 79⟩]

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem optimum8 : optimal 8 80 rows8 := by
  constructor
  · decide +kernel
  · intro l other v
    exact lower_scope v

theorem lengths8 : (rows8.map Row.d).sum = 588 := by
  decide +kernel

theorem minimum8 (l : ℕ) (other : List Row) (v : valid 8 l other) :
    (rows8.map Row.d).sum ≤ (other.map Row.d).sum :=
  minimum_sum (by decide +kernel) l other v

#print axioms optimum8
#print axioms lengths8
#print axioms minimum8
end Rulers
