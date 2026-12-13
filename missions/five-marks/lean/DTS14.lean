import Lengths

namespace Rulers

def rows14 : List Row := [
  ⟨1, 37, 91, 93⟩,
  ⟨3, 65, 120, 134⟩,
  ⟨4, 52, 129, 136⟩,
  ⟨5, 79, 103, 124⟩,
  ⟨6, 49, 102, 127⟩,
  ⟨8, 34, 94, 109⟩,
  ⟨9, 76, 108, 137⟩,
  ⟨10, 40, 97, 110⟩,
  ⟨11, 82, 115, 133⟩,
  ⟨12, 80, 118, 138⟩,
  ⟨16, 47, 111, 130⟩,
  ⟨17, 59, 105, 140⟩,
  ⟨22, 63, 107, 135⟩,
  ⟨23, 73, 112, 139⟩]

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem optimum14 : optimal 14 140 rows14 := by
  constructor
  · decide +kernel
  · intro l other v
    exact lower_scope v

theorem lengths14 : (rows14.map Row.d).sum = 1785 := by
  decide +kernel

theorem minimum14 (l : ℕ) (other : List Row) (v : valid 14 l other) :
    (rows14.map Row.d).sum ≤ (other.map Row.d).sum :=
  minimum_sum (by decide +kernel) l other v

theorem improvement14 :
    4020 * (rows14.map Row.d).sum < 3637 * (10 * 14^2 + 14) := by
  decide +kernel

#print axioms optimum14
#print axioms lengths14
#print axioms minimum14
#print axioms improvement14
end Rulers
