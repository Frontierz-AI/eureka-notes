import Lengths

namespace Rulers

def rows15 : List Row := [
  ⟨2, 91, 129, 146⟩,
  ⟨3, 67, 97, 106⟩,
  ⟨4, 41, 102, 126⟩,
  ⟨5, 76, 105, 116⟩,
  ⟨6, 79, 136, 149⟩,
  ⟨10, 75, 124, 147⟩,
  ⟨12, 63, 119, 145⟩,
  ⟨18, 60, 113, 141⟩,
  ⟨21, 54, 120, 142⟩,
  ⟨19, 50, 109, 134⟩,
  ⟨20, 68, 112, 148⟩,
  ⟨15, 62, 108, 140⟩,
  ⟨8, 35, 104, 118⟩,
  ⟨16, 74, 117, 151⟩,
  ⟨1, 87, 132, 139⟩]

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem optimum15 : optimal 15 151 rows15 := by
  constructor
  · decide +kernel
  · intro l other v
    exact lower_scope v

theorem lengths15 : (rows15.map Row.d).sum = 2048 := by
  decide +kernel

theorem hole15 : 150 ∉ rows15.flatMap Row.diffs := by
  decide +kernel

theorem minimum15 (l : ℕ) (other : List Row) (v : valid 15 l other) :
    (rows15.map Row.d).sum ≤ (other.map Row.d).sum :=
  minimum_sum (by decide +kernel) l other v

#print axioms optimum15
#print axioms lengths15
#print axioms hole15
#print axioms minimum15
end Rulers
