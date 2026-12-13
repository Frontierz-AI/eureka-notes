import Lengths

namespace Rulers

def rows13 : List Row := [
  ⟨6, 76, 114, 127⟩,
  ⟨8, 66, 98, 125⟩,
  ⟨1, 48, 84, 87⟩,
  ⟨10, 73, 101, 119⟩,
  ⟨5, 74, 115, 131⟩,
  ⟨17, 77, 106, 130⟩,
  ⟨11, 65, 107, 129⟩,
  ⟨12, 61, 94, 128⟩,
  ⟨4, 72, 103, 124⟩,
  ⟨2, 45, 80, 95⟩,
  ⟨19, 44, 100, 123⟩,
  ⟨7, 37, 92, 112⟩,
  ⟨9, 71, 97, 111⟩]

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem optimum13 : optimal 13 131 rows13 := by
  constructor
  · decide +kernel
  · intro l other v
    exact lower_scope v

theorem lengths13 : (rows13.map Row.d).sum = 1541 := by
  decide +kernel

theorem hole13 : 122 ∉ rows13.flatMap Row.diffs := by
  decide +kernel

theorem minimum13 (l : ℕ) (other : List Row) (v : valid 13 l other) :
    (rows13.map Row.d).sum ≤ (other.map Row.d).sum :=
  minimum_sum (by decide +kernel) l other v

#print axioms optimum13
#print axioms lengths13
#print axioms hole13
#print axioms minimum13
end Rulers
