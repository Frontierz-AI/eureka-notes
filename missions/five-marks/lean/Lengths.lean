import Rulers
import Mathlib.Tactic.Ring

namespace Rulers

theorem triangular (m : ℕ) {xs : List ℕ} (size : xs.length = m)
    (distinct : xs.Nodup) (pos : ∀ i ∈ xs, 0 < i) :
    m * (m + 1) ≤ 2 * xs.sum := by
  induction m generalizing xs with
  | zero => simp
  | succ m ih =>
    have ex : ∃ t ∈ xs, m + 1 ≤ t := by
      by_contra h
      have inside : xs.Subperm (List.range' 1 m) := by
        apply distinct.subperm
        intro t ht
        have lt : ¬ m + 1 ≤ t := fun k => h ⟨t, ht, k⟩
        have := pos t ht
        rw [List.mem_range']
        exact ⟨t-1, by omega, by omega⟩
      have := inside.length_le
      rw [List.length_range'] at this
      omega
    obtain ⟨t,ht,large⟩ := ex
    have pe := List.perm_cons_erase ht
    have hlen := pe.length_eq
    rw [List.length_cons] at hlen
    have prev := ih (xs := xs.erase t) (by omega) (distinct.erase t)
      (fun i hi => pos i (pe.mem_iff.mpr (List.mem_cons_of_mem _ hi)))
    rw [pe.sum_eq, List.sum_cons]
    calc
      _ = m * (m+1) + 2 * (m+1) := by ring
      _ ≤ _ := by omega

def Row.six (r : Row) : List ℕ :=
  [r.a,r.b,r.b-r.a,r.c-r.b,r.d-r.b,r.d-r.c]

theorem within_six (rows : List Row) :
    (rows.flatMap Row.six).Sublist (rows.flatMap Row.diffs) := by
  induction rows with
  | nil => exact List.Sublist.refl _
  | cons r rs ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    apply List.Sublist.append _ ih
    unfold Row.six Row.diffs
    apply List.Sublist.cons₂
    apply List.Sublist.cons₂
    apply List.Sublist.cons
    apply List.Sublist.cons
    apply List.Sublist.cons₂
    apply List.Sublist.cons
    apply List.Sublist.cons
    exact List.Sublist.refl _

theorem six_size (rs : List Row) : (rs.flatMap Row.six).length = 6 * rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    have h : r.six.length = 6 := rfl
    omega

theorem six_sum {rs : List Row} {L : ℕ} (ord : ∀ r ∈ rs, ordered L r) :
    (rs.flatMap Row.six).sum = 2 * (rs.map Row.d).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hr := ord r (List.mem_cons_self ..)
    specialize ih (fun q hq => ord q (List.mem_cons_of_mem _ hq))
    rw [List.flatMap_cons, List.sum_append, ih, List.map_cons]
    simp only [Row.six, List.sum_cons, List.sum_nil]
    unfold ordered at hr
    omega

theorem lower_lengths {n L : ℕ} {rs : List Row} (v : valid n L rs) :
    18 * n^2 + 3*n ≤ 2 * (rs.map Row.d).sum := by
  have B := within_six rs
  have h := triangular (6*n) (xs := rs.flatMap Row.six)
    (by rw [six_size, v.1]) (B.nodup v.2.2) (by
      intro i hi
      have h := (within v).subset (B.subset hi)
      obtain ⟨j,_,hj⟩ := List.mem_range'.mp h
      omega)
  rw [six_sum v.2.1, show 6*n*(6*n+1) = 2*(18*n^2+3*n) by ring] at h
  omega

theorem minimum_sum {n : ℕ} {rs : List Row}
    (eq : 2 * (rs.map Row.d).sum = 18 * n^2 + 3*n + n%2)
    (L : ℕ) (other : List Row) (v : valid n L other) :
    (rs.map Row.d).sum ≤ (other.map Row.d).sum := by
  have h := lower_lengths v
  omega

end Rulers
#print axioms Rulers.lower_scope
#print axioms Rulers.lower_lengths
