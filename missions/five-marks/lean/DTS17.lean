import Lengths

namespace Rulers

def rows17 : List Row := [
  ⟨2, 74, 113, 118⟩,
  ⟨6, 53, 114, 140⟩,
  ⟨8, 92, 123, 150⟩,
  ⟨9, 100, 137, 160⟩,
  ⟨11, 46, 117, 132⟩,
  ⟨14, 59, 124, 153⟩,
  ⟨17, 96, 129, 148⟩,
  ⟨22, 78, 127, 155⟩,
  ⟨20, 68, 122, 163⟩,
  ⟨3, 43, 107, 141⟩,
  ⟨21, 88, 130, 168⟩,
  ⟨7, 90, 126, 156⟩,
  ⟨24, 93, 144, 169⟩,
  ⟨10, 85, 135, 167⟩,
  ⟨16, 97, 152, 170⟩,
  ⟨12, 101, 158, 171⟩,
  ⟨1, 63, 162, 166⟩]

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem optimum17 : optimal 17 171 rows17 := by
  constructor
  · decide +kernel
  · intro l other v
    exact lower_scope v

theorem lengths17 : (rows17.map Row.d).sum = 2627 := by
  decide +kernel

theorem hole17 : 164 ∉ rows17.flatMap Row.diffs := by
  decide +kernel

theorem minimum17 (l : ℕ) (other : List Row) (v : valid 17 l other) :
    (rows17.map Row.d).sum ≤ (other.map Row.d).sum :=
  minimum_sum (by decide +kernel) l other v

#print axioms optimum17
#print axioms lengths17
#print axioms hole17
#print axioms minimum17
end Rulers
