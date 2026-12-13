import Lengths

namespace Rulers

def rows20 : List Row := [
  ⟨7, 78, 185, 193⟩,
  ⟨13, 101, 158, 192⟩,
  ⟨30, 92, 156, 197⟩,
  ⟨5, 113, 164, 195⟩,
  ⟨24, 79, 163, 196⟩,
  ⟨14, 95, 137, 154⟩,
  ⟨3, 61, 127, 138⟩,
  ⟨22, 98, 150, 198⟩,
  ⟨12, 68, 148, 180⟩,
  ⟨4, 118, 181, 187⟩,
  ⟨20, 67, 141, 169⟩,
  ⟨10, 49, 132, 153⟩,
  ⟨27, 99, 152, 188⟩,
  ⟨15, 50, 144, 170⟩,
  ⟨16, 86, 146, 189⟩,
  ⟨2, 46, 133, 162⟩,
  ⟨23, 119, 157, 194⟩,
  ⟨9, 106, 151, 191⟩,
  ⟨18, 111, 165, 184⟩,
  ⟨1, 110, 175, 200⟩]

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem optimum20 : optimal 20 200 rows20 := by
  constructor
  · decide +kernel
  · intro l other v
    exact lower_scope v

theorem lengths20 : (rows20.map Row.d).sum = 3630 := by
  decide +kernel

theorem minimum20 (l : ℕ) (other : List Row) (v : valid 20 l other) :
    (rows20.map Row.d).sum ≤ (other.map Row.d).sum :=
  minimum_sum (by decide +kernel) l other v

theorem improvement20 :
    4020 * (rows20.map Row.d).sum < 3637 * (10 * 20^2 + 20) := by
  decide +kernel

#print axioms optimum20
#print axioms lengths20
#print axioms minimum20
#print axioms improvement20
end Rulers
