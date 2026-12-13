import Lengths

namespace Rulers

def rows16 : List Row := [
  ⟨1, 72, 109, 136⟩,
  ⟨2, 43, 102, 119⟩,
  ⟨3, 94, 147, 157⟩,
  ⟨4, 89, 149, 156⟩,
  ⟨5, 92, 123, 148⟩,
  ⟨6, 51, 103, 116⟩,
  ⟨8, 48, 114, 129⟩,
  ⟨9, 44, 113, 139⟩,
  ⟨11, 90, 122, 151⟩,
  ⟨12, 96, 138, 158⟩,
  ⟨14, 88, 112, 142⟩,
  ⟨16, 93, 131, 150⟩,
  ⟨18, 86, 125, 159⟩,
  ⟨21, 70, 120, 153⟩,
  ⟨22, 80, 127, 155⟩,
  ⟨23, 78, 124, 160⟩]

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem optimum16 : optimal 16 160 rows16 := by
  constructor
  · decide +kernel
  · intro l other v
    exact lower_scope v

theorem lengths16 : (rows16.map Row.d).sum = 2328 := by
  decide +kernel

theorem minimum16 (l : ℕ) (other : List Row) (v : valid 16 l other) :
    (rows16.map Row.d).sum ≤ (other.map Row.d).sum :=
  minimum_sum (by decide +kernel) l other v

theorem improvement16 :
    4020 * (rows16.map Row.d).sum < 3637 * (10 * 16^2 + 16) := by
  decide +kernel

#print axioms optimum16
#print axioms lengths16
#print axioms minimum16
#print axioms improvement16
end Rulers
