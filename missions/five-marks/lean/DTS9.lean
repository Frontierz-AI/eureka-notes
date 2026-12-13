import Lengths

namespace Rulers

def rows9 : List Row := [
  ⟨2, 31, 56, 61⟩,
  ⟨15, 51, 72, 89⟩,
  ⟨6, 50, 64, 76⟩,
  ⟨7, 27, 67, 75⟩,
  ⟨10, 45, 73, 91⟩,
  ⟨9, 32, 71, 87⟩,
  ⟨4, 47, 69, 88⟩,
  ⟨11, 53, 77, 90⟩,
  ⟨1, 34, 83, 86⟩]

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem optimum9 : optimal 9 91 rows9 := by
  constructor
  · decide +kernel
  · intro l other v
    exact lower_scope v

theorem lengths9 : (rows9.map Row.d).sum = 743 := by
  decide +kernel

theorem hole9 : 80 ∉ rows9.flatMap Row.diffs := by
  decide +kernel

theorem minimum9 (l : ℕ) (other : List Row) (v : valid 9 l other) :
    (rows9.map Row.d).sum ≤ (other.map Row.d).sum :=
  minimum_sum (by decide +kernel) l other v

#print axioms optimum9
#print axioms lengths9
#print axioms hole9
#print axioms minimum9
end Rulers
