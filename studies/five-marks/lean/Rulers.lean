import Mathlib.Data.List.Perm.Subperm
import Mathlib.Algebra.BigOperators.Group.List.Basic

/- Five marks are 0, a, b, c, d in this order. -/
namespace Rulers

structure Row where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def Row.diffs (r : Row) : List ℕ :=
  [r.a,r.b,r.c,r.d,r.b-r.a,r.c-r.a,r.d-r.a,r.c-r.b,r.d-r.b,r.d-r.c]

def ordered (L : ℕ) (r : Row) : Prop :=
  0 < r.a ∧ r.a < r.b ∧ r.b < r.c ∧ r.c < r.d ∧ r.d ≤ L

instance (L : ℕ) (r : Row) : Decidable (ordered L r) := by unfold ordered; infer_instance

def valid (n L : ℕ) (rs : List Row) : Prop :=
  rs.length = n ∧ (∀ r ∈ rs, ordered L r) ∧ (rs.flatMap Row.diffs).Nodup

instance (n L : ℕ) (rs : List Row) : Decidable (valid n L rs) := by
  unfold valid
  infer_instance

theorem count (rs : List Row) : (rs.flatMap Row.diffs).length = 10*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    have h : r.diffs.length = 10 := rfl
    omega

theorem even_total {rs : List Row} {L : ℕ} (h : ∀ r ∈ rs, ordered L r) :
    (rs.flatMap Row.diffs).sum % 2 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have prev := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hr := h r (List.mem_cons_self ..)
    unfold ordered at hr
    rw [List.flatMap_cons,List.sum_append]
    simp only [Row.diffs,List.sum_cons,List.sum_nil]
    omega

theorem within {n L : ℕ} {rs : List Row} (v : valid n L rs) :
    (rs.flatMap Row.diffs).Subperm (List.range' 1 L) := by
  apply v.2.2.subperm
  intro t ht
  obtain ⟨r, hr, hd⟩ := List.mem_flatMap.mp ht
  have ho := v.2.1 r hr
  unfold ordered at ho
  rw [List.mem_range']
  refine ⟨t-1, ?_⟩
  simp only [Row.diffs,List.mem_cons,List.not_mem_nil,or_false] at hd
  omega

theorem lower {n L : ℕ} {rs : List Row} (v : valid n L rs) : 10*n ≤ L := by
  have h := (within v).length_le
  rwa [count,v.1,List.length_range'] at h

theorem lower_scope {n L : ℕ} {rs : List Row} (v : valid n L rs) :
    10*n + n%2 ≤ L := by
  have hl := lower v
  by_contra ht
  have he : L = 10*n := by omega
  have pe := (within v).perm_of_length_le (by rw [count,v.1,List.length_range',he])
  have bad := even_total v.2.1
  rw [pe.sum_eq, he, List.sum_range', Nat.mul_one, Nat.mul_one,
    Nat.mul_sub_left_distrib, Nat.mul_one] at bad
  have h : 10*n*(10*n) = 100*(n*n) := by
    rw [Nat.mul_mul_mul_comm]
  rw [h] at bad
  have hnn := Nat.le_mul_self n
  omega

def optimal (n L : ℕ) (rs : List Row) : Prop :=
  valid n L rs ∧ ∀ s other, valid n s other → L ≤ s

end Rulers
