import Lengths

namespace Rulers

def rows11 : List Row := [
  ⟨6, 53, 98, 111⟩,
  ⟨5, 59, 86, 107⟩,
  ⟨9, 49, 78, 104⟩,
  ⟨1, 65, 97, 109⟩,
  ⟨16, 50, 89, 106⟩,
  ⟨11, 42, 77, 99⟩,
  ⟨2, 62, 85, 103⟩,
  ⟨7, 37, 75, 100⟩,
  ⟨10, 61, 80, 94⟩,
  ⟨3, 46, 74, 82⟩,
  ⟨4, 24, 76, 91⟩]

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem optimum11 : optimal 11 111 rows11 := by
  constructor
  · decide +kernel
  · intro l other v
    exact lower_scope v

theorem lengths11 : (rows11.map Row.d).sum = 1106 := by
  decide +kernel

theorem hole11 : 110 ∉ rows11.flatMap Row.diffs := by
  decide +kernel

theorem minimum11 (l : ℕ) (other : List Row) (v : valid 11 l other) :
    (rows11.map Row.d).sum ≤ (other.map Row.d).sum :=
  minimum_sum (by decide +kernel) l other v

#print axioms optimum11
#print axioms lengths11
#print axioms hole11
#print axioms minimum11
end Rulers
