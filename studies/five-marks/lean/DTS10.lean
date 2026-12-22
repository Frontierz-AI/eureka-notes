import Lengths

namespace Rulers

def rows10 : List Row := [
  ⟨1, 30, 62, 64⟩,
  ⟨3, 28, 68, 80⟩,
  ⟨8, 47, 74, 96⟩,
  ⟨9, 57, 76, 99⟩,
  ⟨6, 59, 75, 92⟩,
  ⟨13, 37, 83, 97⟩,
  ⟨11, 56, 82, 100⟩,
  ⟨7, 58, 79, 94⟩,
  ⟨5, 43, 78, 98⟩,
  ⟨4, 54, 85, 95⟩]

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem optimum10 : optimal 10 100 rows10 := by
  constructor
  · decide +kernel
  · intro l other v
    exact lower_scope v

theorem lengths10 : (rows10.map Row.d).sum = 915 := by
  decide +kernel

theorem minimum10 (l : ℕ) (other : List Row) (v : valid 10 l other) :
    (rows10.map Row.d).sum ≤ (other.map Row.d).sum :=
  minimum_sum (by decide +kernel) l other v

#print axioms optimum10
#print axioms lengths10
#print axioms minimum10
end Rulers
