import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp length of a run of positive antidiagonals

* Xray.long_runs constructs the extremal family at order 4k+1 by a real cost certificate.
* Runs.upper proves the upper bound under uniqueness among permutations.
* Xray.sharp combines both assertions for every positive order.

In the upper bound, rows and columns are zero-based. The directed edge for
a cell (i,j) goes from i to j+1. The proof uses successor sets in place of
an explicit path decomposition and counts downward crossings one label at a time.
-/

namespace Xray

open Finset

abbrev Index (k : ℕ) := Fin (4 * k + 1)
abbrev Square (n : ℕ) := Fin n → Fin n → ℝ
abbrev Table (k : ℕ) := Square (4*k+1)

variable {k : ℕ}

def DS {n : ℕ} (A : Square n) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = 1) ∧ (∀ j, ∑ i, A i j = 1)

def matrix {n : ℕ} (p : Equiv.Perm (Fin n)) : Square n :=
  fun i j => if p i = j then 1 else 0

/-- Antidiagonal indices run from 1 through 2n−1. -/
def label {n : ℕ} (i j : Fin n) : ℕ := i.val + j.val + 1

def profile {n : ℕ} (A : Square n) (s : ℕ) : ℝ :=
  ∑ i, ∑ j, if label i j = s then A i j else 0

private def coord (i : Index k) : ℤ := i.val - 3 * (k : ℤ)

private def partner (K x : ℤ) : ℤ :=
  if x < -2*K then -(6*K+1)-2*x
  else if 0 ≤ x then -2*x
  else if x % 2 = 0 then (-x) / 2 else (-(6*K+1)-x) / 2

private lemma bounds (i : Index k) : -3 * (k : ℤ) ≤ coord i ∧ coord i ≤ k := by
  unfold coord
  omega

private lemma partner_bounds {K x : ℤ} (l : -3*K ≤ x) (h : x ≤ K) :
    -3*K ≤ partner K x ∧ partner K x ≤ K := by
  unfold partner
  split_ifs <;> omega

private lemma partner_twice {K x : ℤ} (l : -3*K ≤ x) (h : x ≤ K) :
    partner K (partner K x) = x := by
  unfold partner
  split_ifs <;> omega

private def mate (i : Index k) : Index k :=
  ⟨(partner k (coord i) + 3 * (k : ℤ)).toNat, by
    have := partner_bounds (bounds i).1 (bounds i).2
    omega⟩

private lemma coord_mate (i : Index k) : coord (mate i) = partner k (coord i) := by
  have := partner_bounds (bounds i).1 (bounds i).2
  change (((partner k (coord i) + 3 * (k : ℤ)).toNat : ℤ) - 3 * (k : ℤ)) = _
  omega

private lemma coord_inj : Function.Injective (coord (k := k)) := by
  intro i j h
  apply Fin.ext
  unfold coord at h
  omega

private lemma undo : Function.Involutive (mate (k := k)) := by
  intro i
  apply coord_inj
  rw [coord_mate, coord_mate, partner_twice (bounds i).1 (bounds i).2]

def perm (k : ℕ) : Equiv.Perm (Index k) := ⟨mate, mate, undo, undo⟩

lemma matrix_DS {n : ℕ} (p : Equiv.Perm (Fin n)) : DS (matrix p) := by
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · simp only [matrix]
    split <;> simp
  · simp [matrix]
  · simp [matrix, Equiv.apply_eq_iff_eq_symm_apply]

private def band (K s : ℤ) : Prop :=
  (-4*K ≤ s ∧ s < -3*K) ∨ (-K ≤ s ∧ s ≤ 0)

private instance (K s : ℤ) : Decidable (band K s) := by
  unfold band
  infer_instance

private def weight (K x : ℤ) : ℤ :=
  if x < -2*K then 2*x^2 + 2*(6*K+1)*x
  else if x < 0 then -x^2 else 2*x^2

private def price (K s : ℤ) : ℤ :=
  if band K s then -s^2 - (if s < -K then (s+6*K+1)^2 else s^2)
  else -2*(6*K+1)^2 - 1

private lemma lower (K x : ℤ) :
    -(6*K+1)^2 ≤ weight K x := by
  unfold weight
  split_ifs
  · nlinarith [sq_nonneg (x + (6*K+1)), sq_nonneg x]
  · have a : 0 ≤ (6*K+1-x)*(6*K+1+x) := mul_nonneg (by omega) (by omega)
    nlinarith
  · nlinarith [sq_nonneg (6*K+1), sq_nonneg x]

private lemma outside {K x y : ℤ} (h : ¬ band K (x+y)) :
    price K (x+y) < weight K x + weight K y := by
  rw [price, if_neg h]
  linarith [lower K x, lower K y]

private lemma edge {K x y : ℤ} (lx : -3*K ≤ x) (hx : x ≤ K)
    (ly : -3*K ≤ y) (hy : y ≤ K) (h : band K (x+y)) (e : x < -2*K ∨ 0 ≤ x) :
    weight K x + weight K y - price K (x+y) = (y - partner K x)^2 := by
  rw [price, if_pos h]
  unfold band at h
  by_cases z : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := z
    unfold weight partner
    split_ifs <;> omega
  · have yn : -2*K ≤ y ∧ y < 0 := by omega
    have my : weight K y = -y^2 := by rw [weight, if_neg (not_lt.mpr yn.1), if_pos yn.2]
    rw [my]
    unfold weight partner
    split_ifs <;> first | omega | ring

private lemma middle {K x y : ℤ} (lx : -2*K ≤ x) (hx : x < 0)
    (ly : -2*K ≤ y) (hy : y < 0) (h : band K (x+y)) :
    price K (x+y) < weight K x + weight K y := by
  rw [price, if_pos h, weight, if_neg (not_lt.mpr lx), if_pos hx,
    weight, if_neg (not_lt.mpr ly), if_pos hy]
  have pos := mul_pos_of_neg_of_neg hx hy
  split <;> nlinarith [sq_nonneg (x+y+6*K+1), sq_nonneg (x+y)]

private lemma certificate {K x y : ℤ} (lx : -3*K ≤ x) (hx : x ≤ K)
    (ly : -3*K ≤ y) (hy : y ≤ K) :
    price K (x+y) ≤ weight K x + weight K y ∧
    (price K (x+y) = weight K x + weight K y → y = partner K x) := by
  by_cases h : band K (x+y)
  · by_cases e : x < -2*K ∨ 0 ≤ x
    · have he := edge lx hx ly hy h e
      exact ⟨by linarith [sq_nonneg (y-partner K x)], fun eq => by
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))⟩
    by_cases f : y < -2*K ∨ 0 ≤ y
    · rw [add_comm x y, add_comm (weight K x)]
      rw [add_comm x y] at h
      have hf := edge ly hy lx hx h f
      refine ⟨by linarith [sq_nonneg (x-partner K y)], fun eq => ?_⟩
      have eq' : x = partner K y := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
      rw [eq', partner_twice ly hy]
    have lt := middle (K := K) (x := x) (y := y) (by omega) (by omega) (by omega) (by omega) h
    exact ⟨lt.le, fun eq => (lt.ne eq).elim⟩
  · have lt := outside h
    exact ⟨lt.le, fun eq => (lt.ne eq).elim⟩

private lemma tight {K x : ℤ} (lx : -3*K ≤ x) (hx : x ≤ K) :
    price K (x + partner K x) = weight K x + weight K (partner K x) := by
  obtain ⟨ly, hy⟩ := partner_bounds lx hx
  have h : band K (x + partner K x) := by
    unfold band partner
    split_ifs <;> omega
  by_cases e : x < -2*K ∨ 0 ≤ x
  · have aux := edge lx hx ly hy h e
    rw [sub_self, zero_pow (by decide : 2 ≠ 0)] at aux
    exact (sub_eq_zero.mp aux).symm
  have f : partner K x < -2*K ∨ 0 ≤ partner K x := by
    unfold partner
    split_ifs <;> omega
  rw [add_comm] at h
  have aux := edge ly hy lx hx h f
  rw [partner_twice lx hx, sub_self, zero_pow (by decide : 2 ≠ 0)] at aux
  rw [add_comm x, add_comm (weight K x)]
  exact (sub_eq_zero.mp aux).symm

private def w (i : Index k) : ℝ := weight k (coord i)
private def b (k s : ℕ) : ℝ := price k ((s : ℤ) - 1 - 6*k)
private def gap (i j : Index k) : ℝ := w i + w j - b k (label i j)

private lemma b_label (i j : Index k) : b k (label i j) = (price k (coord i + coord j) : ℝ) := by
  unfold b label coord
  congr 2
  omega

private lemma gap_nonneg (i j : Index k) : 0 ≤ gap i j := by
  obtain ⟨le, _⟩ := certificate (bounds i).1 (bounds i).2 (bounds j).1 (bounds j).2
  rw [gap, b_label, sub_nonneg]
  unfold w
  exact_mod_cast le

private lemma gap_zero (i j : Index k) : gap i j = 0 ↔ perm k i = j := by
  rw [gap, b_label, sub_eq_zero, eq_comm]
  unfold w
  constructor
  · intro h
    have eq : price k (coord i + coord j) = weight k (coord i) + weight k (coord j) := by
      exact_mod_cast h
    apply coord_inj
    change coord (mate i) = _
    rw [coord_mate]
    exact ((certificate (bounds i).1 (bounds i).2 (bounds j).1 (bounds j).2).2 eq).symm
  · rintro rfl
    change (price k (coord i + coord (mate i)) : ℝ) =
      (weight k (coord i) : ℝ) + weight k (coord (mate i))
    rw [coord_mate]
    exact_mod_cast tight (bounds i).1 (bounds i).2

private lemma group_price (A : Table k) :
    (∑ i, ∑ j, b k (label i j) * A i j) =
    ∑ s ∈ range (8*k+2), b k s * profile A s := by
  simp only [profile, mul_sum]
  rw [sum_comm (s := range (8*k+2))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := range (8*k+2))]
  apply sum_congr rfl
  intro j _
  have mem : label i j ∈ range (8*k+2) := by
    rw [mem_range]
    unfold label
    omega
  simp [mul_ite, mem]

private lemma total_gap {A : Table k} (h : DS A) :
    (∑ i, ∑ j, gap i j * A i j) =
      (∑ i : Index k, w i) + (∑ j : Index k, w j) -
      ∑ s ∈ range (8*k+2), b k s * profile A s := by
  rw [← group_price]
  simp only [gap, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib]
  have hr : (∑ i, ∑ j, w i * A i j) = ∑ i : Index k, w i := by
    simp only [← mul_sum, h.2.1, mul_one]
  have hc : (∑ i, ∑ j, w j * A i j) = ∑ j : Index k, w j := by
    rw [sum_comm]
    simp only [← mul_sum, h.2.2, mul_one]
  rw [hr, hc]

theorem unique {A : Table k} (h : DS A) (equal : profile A = profile (matrix (perm k))) :
    A = matrix (perm k) := by
  have total : (∑ i, ∑ j, gap i j * A i j) = 0 := by
    rw [total_gap h, equal, ← total_gap (matrix_DS (perm k))]
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    by_cases hij : perm k i = j
    · simp [(gap_zero i j).mpr hij]
    · simp [matrix, hij]
  have off : ∀ i j, perm k i ≠ j → A i j = 0 := by
    have nonneg : ∀ i j, 0 ≤ gap i j * A i j :=
      fun i j => mul_nonneg (gap_nonneg i j) (h.1 i j)
    have rows := (sum_eq_zero_iff_of_nonneg
      (fun i _ => sum_nonneg (fun j _ => nonneg i j))).mp total
    intro i j hij
    have z := (sum_eq_zero_iff_of_nonneg (fun j _ => nonneg i j)).mp
      (rows i (mem_univ i)) j (mem_univ j)
    exact (mul_eq_zero.mp z).resolve_left (mt (gap_zero i j).mp hij)
  funext i j
  unfold matrix
  split
  · next hij =>
    subst j
    have row := h.2.1 i
    rw [sum_eq_single (perm k i)] at row
    · exact row
    · exact fun j _ ne => off i j ne.symm
    · simp
  · next hij => exact off i j hij

theorem positive_run {s : ℕ} (a : 5*k+1 ≤ s) (bnd : s ≤ 6*k+1) :
    0 < profile (matrix (perm k)) s := by
  let i : Index k := ⟨9*k+1-s, by omega⟩
  have h : 0 ≤ coord i := by unfold coord; dsimp [i]; omega
  have which : label i (perm k i) = s := by
    have p := coord_mate i
    rw [partner, if_neg (by omega), if_pos h] at p
    change label i (mate i) = s
    unfold label
    unfold coord at p
    have x : i.val = 9*k+1-s := rfl
    omega
  have nonneg : ∀ u v : Index k, 0 ≤ (if label u v = s then matrix (perm k) u v else 0) := by
    intro u v
    split
    · exact (matrix_DS (perm k)).1 u v
    · exact le_rfl
  unfold profile
  apply (sum_pos_iff_of_nonneg (fun u _ => sum_nonneg (fun v _ => nonneg u v))).mpr
  refine ⟨i, mem_univ i, ?_⟩
  apply (sum_pos_iff_of_nonneg (fun v _ => nonneg i v)).mpr
  exact ⟨perm k i, mem_univ _, by simp [which, matrix]⟩

/-- At order 4k+1 a run of k+1 positive antidiagonal sums is compatible with
    a single doubly stochastic realization, which is a permutation matrix. -/
theorem long_runs (k : ℕ) :
    ∃ p : Equiv.Perm (Index k), DS (matrix p) ∧
      (∀ s : ℕ, 5*k+1 ≤ s → s ≤ 6*k+1 → 0 < profile (matrix p) s) ∧
      (∀ A : Table k, DS A → profile A = profile (matrix p) → A = matrix p) :=
  ⟨perm k, matrix_DS _, fun _ a b => positive_run a b, fun _ => unique⟩

end Xray

/-! Each cell contributes an undirected edge with one incidence at its row
and one at its column. A loop contributes twice. Orient by Hall's theorem. -/

noncomputable section

open Finset
open scoped Classical

namespace Runs

abbrev Board (n : ℕ) := Equiv.Perm (Fin n)
variable {n : ℕ}

def mark (P : Prop) : ℕ := if P then 1 else 0
@[simp] lemma yes {P : Prop} (h : P) : mark P = 1 := if_pos h
@[simp] lemma no {P : Prop} (h : ¬P) : mark P = 0 := if_neg h

lemma card_mark {α : Type} (s : Finset α) (P : α → Prop) :
    ∑ i ∈ s, mark (P i) = #(s.filter P) := by
  simp only [mark, sum_boole, Nat.cast_id]

lemma marks {α : Type} [Fintype α] (s : Finset α) :
    ∑ i, mark (i ∈ s) = #s := by
  rw [card_mark]
  congr 1
  ext
  simp

def dest (p : Board n) (i : Fin n) : ℕ := (p i).val + 1
def lab (p : Board n) (i : Fin n) : ℕ := i.val + dest p i
def count (p : Board n) (s : ℕ) : ℕ := ∑ i, mark (lab p i = s)
def Rigid (p : Board n) : Prop := ∀ q : Board n, count q = count p → q = p

lemma count_inv (p : Board n) : count p.symm = count p := by
  funext s
  unfold count
  rw [← Equiv.sum_comp p (fun i => mark (lab p.symm i = s))]
  apply sum_congr rfl
  intro i _
  simp only [lab, dest, Equiv.symm_apply_apply]
  congr 2
  omega

lemma Rigid.inv {p : Board n} (hp : Rigid p) (i : Fin n) : p (p i) = i := by
  nth_rw 1 [← hp p.symm (count_inv p)]
  exact p.symm_apply_apply i

def Balance (L R : Fin n → Fin n) : Prop :=
  ∀ f : Fin n → ℕ, ∑ i, (f (L i) + f (R i)) = ∑ i, (f i + f i)

def Reads (L R : Fin n → Fin n) (p r : Board n) : Prop :=
  ∀ i, r i = L i ∧ p (r i) = R i ∨ r i = R i ∧ p (r i) = L i

theorem orient {L R : Fin n → Fin n} (h : Balance L R) :
    ∃ p r : Board n, Reads L R p r := by
  let t (i : Fin n) : Finset (Fin n) := {L i, R i}
  have hall (s : Finset (Fin n)) : #s ≤ #(s.biUnion t) := by
    let A := s.biUnion t
    let f (z : Fin n) := mark (z ∈ A)
    have H : ∑ i ∈ s, (f (L i) + f (R i)) = #s * 2 := by
      calc
        _ = ∑ _i ∈ s, (2:ℕ) := by
          apply sum_congr rfl
          intro i hi
          have a : L i ∈ A := mem_biUnion.mpr ⟨i,hi,by simp [t]⟩
          have b : R i ∈ A := mem_biUnion.mpr ⟨i,hi,by simp [t]⟩
          simp [f, a, b]
        _ = _ := by simp
    have d := sum_le_univ_sum_of_nonneg (s := s) (f := fun i => f (L i) + f (R i)) (by simp)
    rw [H, h f, sum_add_distrib, show ∑ i, f i = #A from marks A] at d
    change #s ≤ #A
    omega
  obtain ⟨a,inj,ha⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let r := Equiv.ofBijective a ⟨inj,Finite.surjective_of_injective inj⟩
  let b (i : Fin n) := if r i = L i then R i else L i
  have pair (i) : r i = L i ∧ b i = R i ∨ r i = R i ∧ b i = L i := by
    have hi : r i = L i ∨ r i = R i := by simpa [t] using ha i
    by_cases e : r i = L i
    · exact .inl ⟨e, if_pos e⟩
    · exact .inr ⟨hi.resolve_left e, if_neg e⟩
  have conserved (f : Fin n → ℕ) : ∑ i, f (b i) = ∑ i, f i := by
    have eq : ∑ i, (f (r i) + f (b i)) = ∑ i, (f i + f i) := by
      rw [← h f]
      apply sum_congr rfl
      intro i _
      rcases pair i with ⟨u,v⟩ | ⟨u,v⟩ <;> rw [u,v]
      exact add_comm ..
    rw [sum_add_distrib, sum_add_distrib, r.sum_comp] at eq
    exact Nat.add_left_cancel eq
  have onto : Function.Surjective b := by
    intro z
    by_contra he
    have he' : ∀ i, b i ≠ z := fun i h' => he ⟨i,h'⟩
    have E := conserved (fun t => mark (t = z))
    have A : (∑ i, mark (b i = z)) = 0 := sum_eq_zero fun i _ => no (he' i)
    have B : (∑ i, mark (i = z)) = 1 := by
      rw [sum_eq_single_of_mem z (mem_univ _) (fun j _ hj => no hj)]
      exact yes rfl
    rw [A, B] at E
    contradiction
  let c := Equiv.ofBijective b ⟨Finite.injective_iff_surjective.mpr onto,onto⟩
  refine ⟨r.symm.trans c,r,fun i => ?_⟩
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  exact pair i

variable {L R : Fin n → Fin n} {p r : Board n}

lemma Reads.vals (h : Reads L R p r) (s : ℕ) :
    count p s = ∑ i, mark ((L i).val + (R i).val + 1 = s) := by
  unfold count
  rw [← Equiv.sum_comp r (fun i => mark (lab p i = s))]
  apply sum_congr rfl
  intro i _
  unfold lab dest
  rcases h i with ⟨u,v⟩ | ⟨u,v⟩ <;> rw [v,u] <;> congr 2
  omega

lemma Reads.mate (h : Reads L R p r) (hr : Rigid p) (i : Fin n) (ne : L i ≠ R i) :
    ∃ j, j ≠ i ∧ (L j = L i ∧ R j = R i ∨ L j = R i ∧ R j = L i) := by
  obtain ⟨j,hj⟩ := r.surjective (p (r i))
  have hk : p (r j) = r i := hj ▸ hr.inv (r i)
  have different : j ≠ i := by
    rintro rfl
    rcases h j with ⟨a,b⟩ | ⟨a,b⟩ <;> apply ne <;> grind
  refine ⟨j,different,?_⟩
  rcases h i with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases h j with ⟨c,d⟩ | ⟨c,d⟩ <;> grind


variable {p : Board n} {i j : Fin n} {C : ℕ → Prop}

/-! Move endpoints between consecutive rows along a directed segment. -/

section

lemma toRange (f : ℕ → ℕ) : ∑ i : Fin n, f i = ∑ i ∈ range n, f i := by
  apply sum_bij (fun i _ => i.val)
  · exact fun i _ => mem_range.mpr i.isLt
  · exact fun _ _ _ _ h => Fin.ext h
  · exact fun b h => ⟨⟨b,mem_range.mp h⟩,mem_univ _,rfl⟩
  · exact fun _ _ => rfl

lemma telescope (g : ℕ → ℕ) (n : ℕ) :
    (∑ i : Fin n, g (i.val+1)) + g 0 = (∑ i : Fin n, g i) + g n := by
  rw [toRange g, toRange (fun z => g (z+1)), ← sum_range_succ', sum_range_succ]

lemma flow (p : Board n) (g : ℕ → ℕ) :
    (∑ i, g (dest p i)) + g 0 = (∑ i : Fin n, g i) + g n := by
  unfold dest
  rw [Equiv.sum_comp p (fun i => g (i.val+1))]
  exact telescope g n

structure Cut (n : ℕ) (C : ℕ → Prop) : Prop where
  low : ¬ C 0
  high : ¬ C n

def lower (_c : Cut n C) (i : Fin n) : Fin n :=
  ⟨i.val - mark (C i), by omega⟩

def raise (c : Cut n C) (p : Board n) (i : Fin n) : Fin n :=
  ⟨(p i).val + mark (C (dest p i)), by
    by_cases h : C (dest p i)
    · rw [yes h]
      have : dest p i ≠ n := fun e => c.high (e ▸ h)
      unfold dest at this
      omega
    · rw [no h];omega⟩

theorem balanced (c : Cut n C) (p : Board n) : Balance (lower c) (raise c p) := by
  intro f
  let g (i : ℕ) := if h : i < n then f ⟨i,h⟩ else 0
  have gf (i : Fin n) : g i = f i := dif_pos i.isLt
  let a (z : ℕ) := g (z - mark (C z))
  let b (z : ℕ) := g (z + mark (C (z+1)))
  have hil : a 0 = g 0 := by simp [a]
  have hih : a n = g n := by simp [a,c.high]
  have h₁ := telescope a n
  rw [hil,hih] at h₁
  have h₂ := telescope g n
  have u : ∑ i : Fin n, (a (i.val+1)+b i) = ∑ i : Fin n, (g (i.val+1)+g i) := by
    apply sum_congr rfl
    intro i _
    by_cases H : C (i.val+1)
    · simp [a,b,H,add_comm]
    · simp [a,b,H]
  rw [sum_add_distrib, sum_add_distrib] at u
  have A (i : Fin n) : f (lower c i) = a i := (gf (lower c i)).symm
  have B (i : Fin n) : f (raise c p i) = b (p i) := (gf (raise c p i)).symm
  simp only [A, B, sum_add_distrib, Equiv.sum_comp p (fun i => b i)]
  simp only [gf] at u h₂
  omega

lemma switch (a : Fin n) (h : C a ↔ C (dest p a)) (c : Cut n C) :
    (lower c a).val + (raise c p a).val + 1 = lab p a := by
  unfold lower raise lab
  dsimp
  rw [propext h]
  by_cases e : C (dest p a)
  · have nz : a.val ≠ 0 := fun u => c.low (u ▸ (h.mpr e))
    rw [yes e]
    unfold dest
    omega
  · rw [no e]
    unfold dest
    omega

structure Segment (p : Board n) (C : ℕ → Prop) (i j : Fin n) : Prop extends Cut n C where
  first : ¬ C i
  enter : C (dest p i)
  last : C j
  leave : ¬ C (dest p j)
  rest : ∀ k, k ≠ i → k ≠ j → (C k ↔ C (dest p k))

lemma Segment.distinct (d : Segment p C i j) : i ≠ j :=
  fun e => d.first (e.symm ▸ d.last)

lemma Segment.first_sum (d : Segment p C i j) :
    (lower d.toCut i).val + (raise d.toCut p i).val + 1 = lab p i + 1 := by
  simp [lower,raise,d.first,d.enter,lab]
  unfold dest
  omega

lemma Segment.last_sum (d : Segment p C i j) :
    (lower d.toCut j).val + (raise d.toCut p j).val + 1 = lab p j - 1 := by
  have nz : j.val ≠ 0 := fun e => d.low (e ▸ d.last)
  simp [lower,raise,d.last,d.leave,lab]
  unfold dest
  omega

lemma Segment.unmatched (d : Segment p C i j) {k : Fin n} (hk : k ≠ i)
    (pair : (lower d.toCut k = lower d.toCut i ∧ raise d.toCut p k = raise d.toCut p i) ∨
            (lower d.toCut k = raise d.toCut p i ∧ raise d.toCut p k = lower d.toCut i)) :
    lab p j = lab p i + 2 := by
  have H : ((lower d.toCut k).val = i.val ∧ (raise d.toCut p k).val = dest p i) ∨
      ((lower d.toCut k).val = dest p i ∧ (raise d.toCut p k).val = i.val) := by
    have L : (lower d.toCut i).val = i.val := by simp [lower,d.first]
    have R : (raise d.toCut p i).val = dest p i := by simp [raise,d.enter]; rfl
    rcases pair with ⟨a,b⟩ | ⟨a,b⟩ <;> simp only [a,b,L,R] <;> simp
  have eq : k = j := by
    by_contra kn
    have h := d.rest k hk kn
    change (k.val - mark (C k) = i.val ∧ (p k).val + mark (C (dest p k)) = dest p i) ∨
      (k.val - mark (C k) = dest p i ∧ (p k).val + mark (C (dest p k)) = i.val) at H
    by_cases v : C k
    · rw [yes v,yes (h.mp v)] at H
      rcases H with ⟨_,u⟩ | ⟨_,u⟩
      · exact hk (p.injective (Fin.ext (Nat.add_right_cancel u)))
      · have : dest p k = i.val := u
        exact d.first (this ▸ h.mp v)
    · rw [no v,no (mt h.mpr v)] at H
      rcases H with ⟨u,_⟩ | ⟨u,_⟩
      · exact hk (Fin.ext (by omega))
      · have : k.val = dest p i := by omega
        exact v (this.symm ▸ d.enter)
  subst k
  have last := d.last_sum
  have : lab p i = i.val + dest p i := rfl
  omega

lemma delta {A B : Fin n → ℕ} (h : i ≠ j) (same : ∀ k, k ≠ i → k ≠ j → A k = B k) :
    (∑ k, A k) + B i + B j = (∑ k, B k) + A i + A j := by
  have eq : ∑ k, (A k + (if k=i then B i else 0) + (if k=j then B j else 0)) =
      ∑ k, (B k + (if k=i then A i else 0) + (if k=j then A j else 0)) := by
    apply sum_congr rfl
    intro k _
    by_cases a : k = i
    · subst k; simp [h,add_comm]
    by_cases b : k = j
    · subst k; simp [a,add_comm]
    simp [a,b,same k a b]
  simpa only [sum_add_distrib, sum_ite_eq', mem_univ, if_true] using eq

theorem Segment.move (d : Segment p C i j) (ne : lab p j ≠ lab p i + 2) :
    ∃ q : Board n, ¬ Rigid q ∧ ∀ s,
      count q s + mark (lab p i = s) + mark (lab p j = s) =
      count p s + mark (lab p i + 1 = s) + mark (lab p j - 1 = s) := by
  obtain ⟨q,r,h⟩ := orient (balanced d.toCut p)
  refine ⟨q,?_,fun s => ?_⟩
  · intro hq
    have diff : lower d.toCut i ≠ raise d.toCut p i := by
      intro e
      have u : i.val = dest p i := by
        have := congrArg Fin.val e
        simpa [lower,raise,d.first,d.enter] using this
      exact d.first (u.symm ▸ d.enter)
    obtain ⟨k,hk,pair⟩ := h.mate hq i diff
    exact ne (d.unmatched hk pair)
  · rw [h.vals s,← d.first_sum, ← d.last_sum]
    apply delta d.distinct
    intro k ki kj
    rw [switch k (d.rest k ki kj)]

end

/-! Reach the successors of a vertex, stopping before traversing a marked row. -/

section

/-- Least set containing the first destination and closed under unmarked arrows. -/
def trail (p : Board n) (stop : Fin n → Prop) (i : Fin n) (z : ℕ) : Prop :=
  ∀ A : ℕ → Prop, A (dest p i) →
    (∀ k : Fin n, ¬ stop k → A k → A (dest p k)) → A z

variable {stop : Fin n → Prop}

lemma first_mem : trail p stop i (dest p i) :=
  fun _ h _ => h

lemma trail.low : ¬ trail p stop i 0 := by
  intro h
  exact h (fun z => z ≠ 0) (by simp [dest]) (fun k _ _ => by simp [dest]) rfl

lemma trail.step {k : Fin n} (h : ¬ stop k) (v : trail p stop i k) :
    trail p stop i (dest p k) :=
  fun A a b => b k h (v A a b)

lemma trail.iff {k : Fin n} :
    trail p stop i (dest p k) ↔ k = i ∨ ¬ stop k ∧ trail p stop i k := by
  refine ⟨fun h => ?_, ?_⟩
  · let A (z : ℕ) := z = dest p i ∨
      ∃ t : Fin n, ¬ stop t ∧ trail p stop i t ∧ z = dest p t
    have H : A (dest p k) := by
      apply h A (.inl rfl)
      intro x hx a
      refine .inr ⟨x,hx,?_,rfl⟩
      rcases a with u | ⟨t,nt,tv,et⟩
      · rw [u]; exact first_mem
      · rw [et]; exact trail.step nt tv
    have inj {x y : Fin n} (e : dest p x = dest p y) : x = y :=
      p.injective (Fin.ext (Nat.add_right_cancel e))
    rcases H with h₁ | ⟨t,h₁,h₂,h₃⟩
    · exact .inl (inj h₁)
    · rw [inj h₃]; exact .inr ⟨h₁,h₂⟩
  · rintro (rfl | ⟨h,v⟩)
    · exact first_mem
    · exact trail.step h v

lemma crosses (h : ¬ C 0) (high : C n) : ∃ k : Fin n, ¬ C k ∧ C (dest p k) := by
  by_contra he
  have H : ∑ k, mark (C (dest p k)) ≤ ∑ k : Fin n, mark (C k) := by
    apply sum_le_sum
    intro k _
    by_cases v : C k <;> by_cases w : C (dest p k)
    · simp [w,v]
    · simp [w,v]
    · exact (he ⟨k,v,w⟩).elim
    · simp [v,w]
  have E := flow p (fun z => mark (C z))
  rw [yes high,no h] at E
  omega

lemma no_common_end (ne : i ≠ j) (u : stop i) (v : stop j)
    (a : trail p stop i n) (b : trail p stop j n) : False := by
  obtain ⟨x,ho,hi⟩ := crosses (p:=p) (C:=fun z => trail p stop i z ∧ trail p stop j z)
    (fun h => trail.low h.1) ⟨a,b⟩
  rcases trail.iff.mp hi.1 with h | ⟨l,m⟩ <;> rcases trail.iff.mp hi.2 with g | ⟨r,s⟩ <;> grind

/-- If a marked row is reached, it is the only one and the end is not reached. -/
lemma unique_stop (u : stop i) (v : stop j) (hj : trail p stop i j) :
    ¬ trail p stop i n ∧ ∀ k : Fin n, stop k → trail p stop i k → k = j := by
  let T := trail p stop i
  have E := flow p (fun z => mark (T z))
  have F : ¬ T 0 := trail.low
  rw [no F,Nat.add_zero] at E
  let excess (k : Fin n) := mark (stop k ∧ T k)
  have balance : (∑ k, mark (T (dest p k))) + ∑ k, excess k =
      (∑ k : Fin n, mark (T k)) + 1 := by
    have one : ∑ k : Fin n, mark (k=i) = 1 := by
      rw [sum_eq_single_of_mem i (mem_univ _) (fun k _ h => no h)]
      exact yes rfl
    rw [← one, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    have a : T (dest p k) ↔ k=i ∨ ¬ stop k ∧ T k := trail.iff
    by_cases e : k=i
    · subst k
      simp [excess,u,show T (dest p i) from first_mem,add_comm]
    by_cases h : stop k <;> by_cases t : T k <;> simp [a,excess,h,t,e]
  have one : excess j = 1 := yes ⟨v,hj⟩
  have J := single_le_sum (f:=excess) (fun _ _ => Nat.zero_le _) (mem_univ j)
  constructor
  · intro hn
    rw [yes hn] at E
    omega
  · intro k hk tk
    by_contra ne
    have K := sum_le_univ_sum_of_nonneg (s:={k,j}) (f:=excess) (by simp)
    rw [sum_pair ne] at K
    have : excess k = 1 := yes ⟨hk,tk⟩
    omega

lemma trail_hit (u : stop i) (hn : ¬ trail p stop i n) :
    ∃ k : Fin n, stop k ∧ trail p stop i k := by
  by_contra he
  have E := flow p (fun z => mark (trail p stop i z))
  rw [no hn,no trail.low, Nat.add_zero,Nat.add_zero] at E
  have gt : ∑ k : Fin n, mark (trail p stop i k) < ∑ k, mark (trail p stop i (dest p k)) := by
    apply sum_lt_sum
    · intro k _
      by_cases a : trail p stop i k
      · have b : ¬ stop k := fun h => he ⟨k,h,a⟩
        simp [trail.step b a,a]
      · simp [a]
    · have h : ¬ trail p stop i i := fun v => he ⟨i,u,v⟩
      exact ⟨i,mem_univ _,by rw [no h,yes first_mem]; decide⟩
  omega

lemma trail_segment (u : stop i) (v : stop j) (hj : trail p stop i j) (ne : i ≠ j) :
    Segment p (trail p stop i) i j := by
  obtain ⟨a,b⟩ := unique_stop u v hj
  refine ⟨⟨trail.low,a⟩,fun h => ne (b i u h),first_mem,hj,?_,?_⟩
  · rw [trail.iff]
    simp [v,ne.symm]
  · intro k ki kj
    rw [trail.iff]
    exact ⟨fun h => .inr ⟨fun g => kj (b k g h),h⟩,
      fun h => (h.resolve_left ki).2⟩

lemma trail_closed (u : stop i) (h : trail p stop i i) :
    Cut n (trail p stop i) ∧ ∀ k : Fin n, trail p stop i k ↔ trail p stop i (dest p k) := by
  obtain ⟨a,b⟩ := unique_stop u u h
  refine ⟨⟨trail.low,a⟩,fun k => ?_⟩
  rw [trail.iff]
  constructor
  · intro e
    by_cases v : stop k
    · exact .inl (b k v e)
    · exact .inr ⟨v,e⟩
  · rintro (rfl | ⟨_,e⟩)
    · exact h
    · exact e

end

/-! Splitting a repeated label. Minimize the sum of the smaller endpoints. -/

section

def cost (s : ℕ) (u v : Fin n) : ℕ := if u.val+v.val+1=s then min u.val v.val else 0
def energy (s : ℕ) (p : Board n) : ℕ := ∑ x, cost s x (p x)
def Best (s : ℕ) (p : Board n) : Prop := ∀ q : Board n, count q = count p → energy s p ≤ energy s q

lemma cost_symm (s : ℕ) (u v : Fin n) : cost s u v = cost s v u := by
  simp only [cost,add_comm u.val v.val,min_comm u.val v.val]

lemma energy_inv (s : ℕ) (p : Board n) : energy s p.symm = energy s p := by
  unfold energy
  rw [← Equiv.sum_comp p (fun x => cost s x (p.symm x))]
  apply sum_congr rfl
  intro i _
  rw [Equiv.symm_apply_apply,cost_symm]

lemma best_exists (s : ℕ) (p : Board n) : ∃ q : Board n, count q = count p ∧ Best s q := by
  have H : ∃ a : ℕ, ∃ q : Board n, count q = count p ∧ energy s q = a :=
    ⟨_,p,rfl,rfl⟩
  obtain ⟨q,hq,h⟩ := Nat.find_spec H
  refine ⟨q,hq,fun r hr => ?_⟩
  rw [h]
  exact Nat.find_min' H ⟨r, hr.trans hq, rfl⟩

lemma preserve (c : Cut n C) (h : ∀ k : Fin n, C k ↔ C (dest p k))
    {q r : Board n} (e : Reads (lower c) (raise c p) q r) : count q = count p := by
  funext s
  rw [e.vals, count]
  apply sum_congr rfl
  intro k _
  rw [switch k (h k)]

variable {s : ℕ}

lemma cannot_close (best : Best s p) (e : lab p i = s) (left : i ≤ p i)
    (u : trail p (fun x => lab p x = s) i i) : False := by
  let T := trail p (fun x => lab p x = s) i
  obtain ⟨c,closed⟩ := trail_closed (stop:=fun x => lab p x = s) e u
  obtain ⟨q,r,g⟩ := orient (balanced c p)
  have he := best q (preserve c closed g)
  have lt : energy s q < energy s p := by
    unfold energy
    rw [← Equiv.sum_comp r (fun x => cost s x (q x))]
    have cells (x : Fin n) : cost s (r x) (q (r x)) = cost s (lower c x) (raise c p x) := by
      rcases g x with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [b,a]
      exact cost_symm ..
    have same (x : Fin n) (hx : x ≠ i) : cost s (r x) (q (r x)) = cost s x (p x) := by
      rw [cells]
      by_cases v : T x
      · have d : lab p x ≠ s := fun hs => hx ((unique_stop e e u).2 x hs v)
        have d' : x.val+(p x).val+1 ≠ s := by simpa [lab,dest,add_assoc] using d
        simp only [cost, switch x (closed x), if_neg d, if_neg d']
      · have w : ¬ T (dest p x) := mt (closed x).mpr v
        change cost s (lower (C:=T) c x) (raise (C:=T) c p x) = _
        simp [cost,lower,raise,w,v]
    have at_i : cost s (r i) (q (r i)) < cost s i (p i) := by
      have nz : i.val ≠ 0 := fun h => c.low (h ▸ u)
      have e' : i.val + (p i).val+1 = s := by simpa [lab,dest,add_assoc] using e
      rw [cells]
      simp only [cost,switch i (closed i),e,e',if_true]
      simp only [lower,raise,yes u,yes (closed i |>.mp u)]
      omega
    apply sum_lt_sum
    · intro k _
      by_cases z : k=i
      · subst k;exact at_i.le
      · exact (same k z).le
    · exact ⟨i,mem_univ _,at_i⟩
  omega

def good (p : Board n) (s : ℕ) : Finset (Fin n) :=
  univ.filter fun i => lab p i = s ∧ i ≤ p i

lemma many_good (p : Board n) (s : ℕ) :
    count p s ≤ #(good p s) + #(good p.symm s) := by
  have H (q : Board n) : #(good q s) = ∑ i, mark (lab q i = s ∧ i ≤ q i) := by
    rw [card_mark]
    congr 1
    ext
    simp [good]
  unfold count
  rw [H,H, ← Equiv.sum_comp p
    (fun x => mark (lab p.symm x = s ∧ x ≤ p.symm x)), ← sum_add_distrib]
  apply sum_le_sum
  intro k _
  have E : lab p.symm (p k) = lab p k := by
    simp only [lab,dest,Equiv.symm_apply_apply]
    omega
  rw [E,Equiv.symm_apply_apply]
  by_cases a : lab p k = s
  · rw [yes a]
    rcases le_total k (p k) with l | l
    · rw [yes (And.intro a l)];omega
    · rw [yes (And.intro a l)];omega
  · rw [no a];omega

/-- Three occurrences suffice to move two apart and force nonuniqueness. -/
theorem split_label (c : 3 ≤ count p s) : ∃ q : Board n, ¬ Rigid q ∧ ∀ t,
    count q t + mark (s=t) + mark (s=t) =
    count p t + mark (s+1=t) + mark (s-1=t) := by
  obtain ⟨q,hq,best,hg⟩ : ∃ q : Board n, count q = count p ∧ Best s q ∧ 1 < #(good q s) := by
    obtain ⟨q,hq,b⟩ := best_exists s p
    have H := many_good q s
    rw [hq] at H
    by_cases g : 1 < #(good q s)
    · exact ⟨q,hq,b,g⟩
    · refine ⟨q.symm,(count_inv q).trans hq,?_,by omega⟩
      intro r hr
      rw [energy_inv]
      exact b r (hr.trans (count_inv q))
  let D (x : Fin n) := lab q x = s
  obtain ⟨i,hi,j,hj,diff⟩ := one_lt_card.mp hg
  have a := (mem_filter.mp hi).2
  have b := (mem_filter.mp hj).2
  obtain ⟨x,hx,le,hn⟩ : ∃ x, D x ∧ x ≤ q x ∧ ¬ trail q D x n := by
    by_cases k : trail q D i n
    · exact ⟨j,b.1,b.2,fun e => no_common_end (stop:=D) diff a.1 b.1 k e⟩
    · exact ⟨i,a.1,a.2,k⟩
  obtain ⟨y,hy,v⟩ := trail_hit hx hn
  have ne : x ≠ y := by
    rintro rfl
    exact cannot_close best hx le v
  have seg := trail_segment hx hy v ne
  change lab q x = s at hx
  change lab q y = s at hy
  obtain ⟨r,g,m⟩ := seg.move (by omega)
  simp only [hx,hy,hq] at m
  exact ⟨r,g,m⟩

end

/-! The discrete second difference of a potential records pending label splits. -/

section

structure Plan (p q : Board n) (v : ℕ → ℕ) (u : ℕ) : Prop where
  eligible : ∀ t, 0 < v t → 1 ≤ t ∧ t < u ∧ 2 ≤ count p t
  diff : ∀ t, count q t + v (t-1) + v (t+1) = count p t + v t + v t

variable {q : Board n} {v : ℕ → ℕ} {u : ℕ}

lemma Plan.peak (h : Plan p q v u) (ne : ∃ t, 0 < v t) :
    ∃ a, 0 < v a ∧ 3 ≤ count q a := by
  obtain ⟨x,hx⟩ := ne
  have mx := mem_range.mpr (h.eligible x hx).2.1
  obtain ⟨y,_,my⟩ := exists_max_image (range u) v ⟨x,mx⟩
  have pos := lt_of_lt_of_le hx (my x mx)
  have ex : ∃ a, v a = v y := ⟨y,rfl⟩
  let a := Nat.find ex
  have ha : v a = v y := Nat.find_spec ex
  have va : 0 < v a := ha.symm ▸ pos
  have ma (t : ℕ) : v t ≤ v y := by
    by_cases h' : 0 < v t
    · exact my t (mem_range.mpr (h.eligible t h').2.1)
    · omega
  obtain ⟨lo,_,ct⟩ := h.eligible a va
  have z : v (a-1) ≠ v y := Nat.find_min ex (show a-1 < a by omega)
  refine ⟨a,va,?_⟩
  have := h.diff a
  have := ma (a-1)
  have := ma (a+1)
  omega

lemma Plan.step (h : Plan p q v u) {a : ℕ} (va : 0 < v a) (ca : 3 ≤ count q a) :
    ∃ r : Board n, ∃ w : ℕ → ℕ, ¬ Rigid r ∧ Plan p r w u ∧
       ∑ i ∈ range u, w i < ∑ i ∈ range u, v i := by
  obtain ⟨r,nr,shift⟩ := split_label ca
  let w (i : ℕ) := v i - mark (a=i)
  have lower (x : ℕ) : w x ≤ v x := Nat.sub_le ..
  have identity (x : ℕ) : w x + mark (a=x) = v x := by
    by_cases ax : a=x
    · subst x; simp [w,Nat.sub_add_cancel va]
    · simp [w,ax]
  obtain ⟨lo,hi,_⟩ := h.eligible a va
  refine ⟨r,w,nr,⟨fun t ht => h.eligible t (lt_of_lt_of_le ht (lower t)),?_⟩,?_⟩
  · intro t
    have H := h.diff t
    have J := shift t
    have U := identity t
    have L := identity (t-1)
    have R := identity (t+1)
    rw [show (a=t-1) = (a+1=t) by apply propext;omega] at L
    rw [show (a=t+1) = (a-1=t) by apply propext;omega] at R
    omega
  · apply sum_lt_sum (fun x _ => lower x)
    refine ⟨a,mem_range.mpr hi,?_⟩
    have := identity a
    simp at this
    omega

lemma rigid_plan (hp : Rigid p) (h : Plan p q v u) :
    Rigid q ∧ ∀ t, v t = 0 := by
  induction d : ∑ i ∈ range u, v i using Nat.strong_induction_on generalizing v q with
  | h d ih =>
    by_cases ne : ∃ t, 0 < v t
    · obtain ⟨a,va,ca⟩ := h.peak ne
      obtain ⟨r,w,nr,H,lt⟩ := h.step va ca
      exact (nr (ih _ (lt.trans_eq d) H rfl).1).elim
    · have zero (t) : v t = 0 := Nat.eq_zero_of_not_pos fun e => ne ⟨t,e⟩
      have eq : count q = count p := by
        funext t
        simpa [zero] using h.diff t
      exact ⟨(hp q eq).symm ▸ hp, zero⟩

lemma hinge (t a : ℕ) :
    (t+1-a) + (t-1-a) = (t-a)+(t-a) + mark (a=t) := by
  by_cases e : a=t
  · rw [yes e];omega
  · rw [no e];omega

/-- Two increasing cells require an intervening label of multiplicity at most one. -/
theorem uncross (hp : Rigid p) (ij : i < j) (inc : p i < p j)
    (between : ∀ t, lab p i < t → t < lab p j → 2 ≤ count p t) : False := by
  let q : Board n := (Equiv.swap i j).trans p
  let l := lab p i
  let u := lab p j
  let a := lab q i
  let b := lab q j
  have ea : a = i.val + dest p j := by simp [a,q,lab,dest]
  have eb : b = j.val + dest p i := by simp [b,q,lab,dest]
  have geom : 0 < l ∧ l < a ∧ l < b ∧ a < u ∧ b < u ∧ a+b=l+u := by
    rw [ea,eb]
    unfold l u lab dest
    omega
  let v (t : ℕ) := (t-l)+(t-u)-(t-a)-(t-b)
  have V (t : ℕ) : v t + (t-a) + (t-b) = (t-l)+(t-u) := by
    unfold v
    omega
  have delta' (t : ℕ) :
      count q t + mark (l=t) + mark (u=t) = count p t + mark (a=t) + mark (b=t) := by
    unfold count
    apply delta (A:=fun k => mark (lab q k=t)) (B:=fun k => mark (lab p k=t)) (ne_of_lt ij)
    intro k ki kj
    simp [q,lab,dest,Equiv.swap_apply_of_ne_of_ne ki kj]
  have H : Plan p q v u := by
    constructor
    · intro t h
      have := V t
      have ll : l < t := by omega
      have uu : t < u := by omega
      exact ⟨by omega,uu,between t ll uu⟩
    · intro t
      have := delta' t
      have := V t
      have := V (t+1)
      have := V (t-1)
      have := hinge t l
      have := hinge t u
      have := hinge t a
      have := hinge t b
      omega
  have := (rigid_plan hp H).2 (l+1)
  have := V (l+1)
  omega

end

/-! The path from 0 to n, represented by nested sets of successors. -/

section

def after (p : Board n) (i : Fin n) : ℕ → Prop := trail p (fun _ => False) i
def Path (p : Board n) (i : Fin n) : Prop := after p i n

lemma after.dest_iff {k : Fin n} :
    after p i (dest p k) ↔ k = i ∨ after p i k := by
  simp only [after,trail.iff,not_false_eq_true,true_and]

lemma after.up {a : ℕ} (h : after p i j) (g : after p j a) : after p i a :=
  g _ (after.dest_iff.mpr (.inr h)) (fun _ _ y => after.dest_iff.mpr (.inr y))

lemma after.closed (e : after p i i) : ∀ k : Fin n, after p i k ↔ after p i (dest p k) := by
  intro k
  rw [after.dest_iff]
  grind

lemma Path.not_self (hp : Path p i) : ¬ after p i i := by
  intro a
  obtain ⟨k,b,c⟩ := crosses (p:=p) (C:=after p i) trail.low hp
  exact b ((after.closed a k).mpr c)

lemma off_self (hp : ¬ Path p i) : after p i i := by
  by_contra hn
  have E := flow p (fun z => mark (after p i z))
  change ¬after p i n at hp
  rw [no hp,no (show ¬ after p i 0 from trail.low),Nat.add_zero,Nat.add_zero] at E
  have H : ∑ k : Fin n, mark (after p i k) < ∑ k, mark (after p i (dest p k)) := by
    apply sum_lt_sum
    · intro k _
      by_cases v : after p i k
      · simp [after.dest_iff,v]
      · simp [v]
    · exact ⟨i,mem_univ _,by rw [no hn,yes (after.dest_iff.mpr (.inl rfl))];decide⟩
  omega

lemma Path.later (hp : Path p i) (h : after p i j) : Path p j := by
  by_contra hj
  have f := after.closed (off_self hj)
  have no_entry : ¬ after p j (dest p i) := by
    intro g
    have := (f i).mpr g
    exact hp.not_self (after.up h this)
  have ne : ¬ after p j j := h (fun z => ¬ after p j z) no_entry
    (fun k _ o => mt (f k).mpr o)
  exact ne (off_self hj)

lemma Path.order (a : Path p i) (b : Path p j) (ne : i ≠ j) :
    after p i j ∨ after p j i := by
  obtain ⟨k,x,y⟩ := crosses (p:=p) (C:=fun z => after p i z ∧ after p j z)
    (fun h => trail.low h.1) ⟨a,b⟩
  rcases after.dest_iff.mp y.1 with h | h <;> rcases after.dest_iff.mp y.2 with g | g <;> grind

lemma Path.segment (a : Path p i) (ij : after p i j) :
    Segment p (fun z => after p i z ∧ ¬ after p j z) i j := by
  have b := a.later ij
  have ne : i ≠ j := by rintro rfl; exact a.not_self ij
  have back : ¬ after p j i := fun h => a.not_self (after.up ij h)
  refine ⟨⟨fun h => trail.low h.1,fun h => h.2 b⟩,fun h => a.not_self h.1,?_,
    ⟨ij,b.not_self⟩,fun h => h.2 first_mem,?_⟩
  · simp [after.dest_iff,ne,back]
  · intro k u v
    simp [after.dest_iff,u,v]

lemma predecessor (hp : Rigid p) (e : ¬ Path p i) :
    ∃ k : Fin n, k.val+1=i.val ∧ lab p k = lab p i := by
  have a := off_self e
  have c : Cut n (after p i) := ⟨trail.low,e⟩
  obtain ⟨q,r,g⟩ := orient (balanced c p)
  have eq := hp q (preserve c (after.closed a) g)
  subst q
  have cell : p (lower c i) = raise c p i := by
    rcases g i with ⟨u,v⟩ | ⟨u,v⟩
    · exact u ▸ v
    · rw [← v,hp.inv,u]
  refine ⟨lower c i,?_,?_⟩
  · have nz : i.val ≠ 0 := fun h => c.low (h ▸ a)
    simp only [lower,yes a]
    omega
  · have H := switch i (after.closed a i) c
    rw [← cell] at H
    simpa [lab,dest,add_assoc] using H

lemma descending (hp : Rigid p) (a : Path p i) (h : after p i j) :
    lab p j ≠ lab p i + 1 := by
  intro up
  obtain ⟨q,g,H⟩ := (a.segment h).move (by omega)
  have E : count q = count p := by
    funext t
    have y := H t
    rw [up,Nat.add_sub_cancel] at y
    omega
  exact g ((hp q E).symm ▸ hp)

lemma anchor (hp : Rigid p) {s : ℕ} (u : 0 < count p s) :
    ∃ i : Fin n, Path p i ∧ lab p i = s ∧ ∀ j, lab p j = s → i ≤ j := by
  let S := univ.filter (fun x => lab p x = s)
  have ex : S.Nonempty := by
    by_contra v
    have H (k) : lab p k ≠ s := fun l => v ⟨k,mem_filter.mpr ⟨mem_univ _,l⟩⟩
    simp [count,H] at u
  obtain ⟨i,h,m⟩ := exists_min_image S Fin.val ex
  have lab' := (mem_filter.mp h).2
  have win (j : Fin n) (l : lab p j=s) : i ≤ j := m j (mem_filter.mpr ⟨mem_univ _,l⟩)
  refine ⟨i,?_,lab',win⟩
  by_contra e
  obtain ⟨k,d,b⟩ := predecessor hp e
  have := win k (b.trans lab')
  omega

lemma earlier (hp : Rigid p) (a : Path p i) (b : Path p j) (gt : lab p j < lab p i)
    (between : ∀ t, lab p j < t → t < lab p i → 0 < count p t) : after p i j := by
  induction d : lab p i - lab p j using Nat.strong_induction_on generalizing j with
  | h d ih =>
    by_cases tight : lab p j+1=lab p i
    · have ne : i ≠ j := by rintro rfl;omega
      exact (a.order b ne).resolve_right (fun k => descending hp b k tight.symm)
    · obtain ⟨x,path,lab',_⟩ := anchor hp (between (lab p j+1) (by omega) (by omega))
      have c : after p i x := ih (lab p i - lab p x) (by omega) path
        (by omega) (fun t l h => between t (by omega) h) rfl
      have ne : x ≠ j := by rintro rfl;omega
      exact after.up c ((path.order b ne).resolve_right (fun k => descending hp b k lab'))

/-- A directed segment returning from above a level contains a downward crossing. -/
lemma descent (a : Path p i) (ij : after p i j) {z : ℕ} (up : z < dest p i) (lo : j.val ≤ z) :
    ∃ k : Fin n, Path p k ∧ after p i k ∧ after p k j ∧ z < k.val ∧ dest p k ≤ z := by
  let S := fun w => after p i w ∧ ¬ after p j w
  have c : Segment p S i j := a.segment ij
  let T (w) := S w ∧ z < w
  have low : ¬T 0 := fun h => c.low h.1
  have high : ¬T n := fun h => c.high h.1
  have ex : ∃ k : Fin n, T k ∧ ¬ T (dest p k) := by
    by_contra u
    have E := flow p (fun w => mark (T w))
    rw [no low,no high,Nat.add_zero,Nat.add_zero] at E
    have lt : ∑ k : Fin n, mark (T k) < ∑ k, mark (T (dest p k)) := by
      apply sum_lt_sum
      · intro k _
        by_cases h : T k
        · have g : T (dest p k) := by_contra fun v => u ⟨k,h,v⟩
          simp [h,g]
        · simp [h]
      · have x : ¬T i := fun h => c.first h.1
        have y : T (dest p i) := ⟨c.enter,up⟩
        exact ⟨i,mem_univ _,by simp [x,y]⟩
    omega
  obtain ⟨k,⟨h,v⟩,w⟩ := ex
  have ki : k ≠ i := by rintro rfl;exact c.first h
  have kj : k ≠ j := by rintro rfl;omega
  have path := a.later h.1
  refine ⟨k,path,h.1,(path.order (a.later ij) kj).resolve_right h.2,v,?_⟩
  exact le_of_not_gt fun l => w ⟨(c.rest k ki kj).mp h,l⟩

end

/-! Count the occupied labels having two distinct occurrences on the path. -/

section

structure Full (p : Board n) (R : Finset ℕ) : Prop where
  positive : ∀ t ∈ R, 0 < count p t
  convex : ∀ l ∈ R, ∀ u ∈ R, ∀ t, l < t → t < u → t ∈ R

def Twice (p : Board n) (s : ℕ) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧ Path p i ∧ Path p j ∧ lab p i = s ∧ lab p j = s

variable {s t : ℕ} {R : Finset ℕ}

lemma flip (hp : Rigid p) (x : Fin n) : lab p (p x) = lab p x := by
  simp only [lab,dest,hp.inv]
  omega

lemma Twice.two (h : Twice p s) : 2 ≤ count p s := by
  obtain ⟨i,j,ne,_,_,a,b⟩ := h
  have E := sum_le_univ_sum_of_nonneg (s:={i,j}) (f:=fun k => mark (lab p k=s)) (by simp)
  rw [sum_pair ne,yes a,yes b] at E
  exact E

lemma contiguous (hp : Rigid p) (u : ¬ Twice p s) (a : Path p i) (lab' : lab p i = s)
    (lo : i ≤ j) (hi : j ≤ p i) : lab p j = s := by
  let S := univ.filter (fun k : Fin n => j ≤ k ∧ lab p k = s)
  have ex : S.Nonempty := ⟨p i,mem_filter.mpr ⟨mem_univ _,hi,(flip hp i).trans lab'⟩⟩
  obtain ⟨k,h,m⟩ := exists_min_image S Fin.val ex
  obtain ⟨jk,lk⟩ := (mem_filter.mp h).2
  by_cases e : j=k
  · exact e.symm ▸ lk
  have off : ¬ Path p k := fun path => u ⟨i,k,by omega,a,path,lab',lk⟩
  obtain ⟨q,hq,eq⟩ := predecessor hp off
  have := m q (mem_filter.mpr ⟨mem_univ _,by omega,eq.trans lk⟩)
  omega

lemma no_two_singles (hp : Rigid p) (full : Full p R) (hs : s ∈ R) (ht : t ∈ R)
    (st : s < t) (ls : ¬ Twice p s) (lt : ¬ Twice p t) : False := by
  induction d : t-s using Nat.strong_induction_on generalizing t with
  | h d ih =>
    obtain ⟨i,a,il,m⟩ := anchor hp (full.positive s hs)
    obtain ⟨j,b,jl,m'⟩ := anchor hp (full.positive t ht)
    have mj := m' (p j) ((flip hp j).trans jl)
    have mi := m (p i) ((flip hp i).trans il)
    have eq : i.val + (p i).val < j.val + (p j).val := by
      unfold lab dest at il jl
      omega
    have ij : i < j := by
      by_contra v
      have := contiguous hp lt b jl (le_of_not_gt v) (show i ≤ p j by omega)
      omega
    have inc : p i < p j := by
      by_contra v
      have := contiguous hp ls a il ij.le (show j ≤ p i by omega)
      omega
    apply uncross hp ij inc
    intro w l h
    apply Twice.two
    by_contra bad
    exact ih (w-s) (by omega) (full.convex s hs t ht w (by omega) (by omega))
      (by omega) bad rfl

/-- An unselected row strictly between two occurrences of the same label. -/
def Gap (p : Board n) (s : ℕ) (k : Fin n) : Prop :=
  Path p k ∧ dest p k ≤ k.val ∧ lab p k ≠ s ∧
  ∃ i j, Path p i ∧ Path p j ∧ lab p i = s ∧ lab p j = s ∧ after p i k ∧ after p k j

lemma gap_exists (hp : Rigid p) (twice : Twice p s) : ∃ k, Gap p s k := by
  obtain ⟨i,a,il,m⟩ := anchor hp (lt_of_lt_of_le (by decide : 0<2) twice.two)
  obtain ⟨j,ne,b,jl⟩ : ∃ j, i ≠ j ∧ Path p j ∧ lab p j = s := by
    obtain ⟨x,y,d,px,py,lx,ly⟩ := twice
    by_cases v : i=x
    · exact ⟨y,v.symm ▸ d,py,ly⟩
    · exact ⟨x,v,px,lx⟩
  have dual (k : Fin n) (h : lab p k = s) : k ≤ p i ∧ i ≤ p k := by
    have := m k h
    have := m (p k) ((flip hp k).trans h)
    unfold lab dest at h il
    omega
  rcases a.order b ne with left | right
  · obtain ⟨k,v,f,g,h,q⟩ := descent a left (show (p i).val < dest p i by simp [dest]) (dual j jl).1
    exact ⟨k,v,by omega,fun e => (not_le.mpr h) (dual k e).1,i,j,a,b,il,jl,f,g⟩
  · have L : i.val < dest p j := by
      have := (dual j jl).2
      unfold dest
      omega
    obtain ⟨k,v,f,g,h,q⟩ := descent b right L le_rfl
    refine ⟨k,v,by omega,?_,j,i,b,a,jl,il,f,g⟩
    intro e
    have := (dual k e).2
    unfold dest at q
    omega

lemma Gap.outside (hp : Rigid p) (full : Full p R) (hs : s ∈ R) {k : Fin n}
    (g : Gap p s k) : lab p k ∉ R := by
  intro hl
  obtain ⟨pk,_,d,i,j,a,b,x,y,f,h⟩ := g
  rcases lt_or_gt_of_ne d with lt | gt
  · exact b.not_self (after.up (earlier hp b pk (by omega)
      (fun z l v => full.positive z (full.convex _ hl _ hs z l (by omega)))) h)
  · have u := earlier hp pk a (by omega)
      (fun z l v => full.positive z (full.convex _ hs _ hl z (by omega) v))
    exact pk.not_self (after.up u f)

lemma Gap.order (hp : Rigid p) (full : Full p R) (hs : s ∈ R) (ht : t ∈ R) {k : Fin n}
    (a : Gap p s k) (b : Gap p t k) : s ≤ t := by
  by_contra v
  obtain ⟨pk,_,_,_,j,_,r,_,y,_,h⟩ := a
  obtain ⟨_,_,_,u,_,l,_,x,_,f,_⟩ := b
  have E := earlier hp r l (by omega)
    (fun z w q => full.positive z (full.convex t ht s hs z (by omega) (by omega)))
  exact pk.not_self (after.up h (after.up E f))

end

/-! Distinct downward crossings and their transposes supply the missing rows. -/

section

variable {R : Finset ℕ}

lemma outside_rows (hp : Rigid p) (full : Full p R) :
    ∃ B : Finset (Fin n), #B = #(R.filter (Twice p)) ∧ ∀ k ∈ B, p k < k ∧ lab p k ∉ R := by
  let U := R.filter (Twice p)
  have ex (s : U) : ∃ k, Gap p s.val k := gap_exists hp (mem_filter.mp s.property).2
  let pick (s : U) := Classical.choose (ex s)
  have H (s : U) : Gap p s.val (pick s) := Classical.choose_spec (ex s)
  have mem (s : U) : s.val ∈ R := (mem_filter.mp s.property).1
  have inj : Function.Injective pick := by
    intro s t e
    have q : Gap p s.val (pick t) := e ▸ H s
    exact Subtype.ext (le_antisymm (Gap.order hp full (mem s) (mem t) q (H t))
      (Gap.order hp full (mem t) (mem s) (H t) q))
  refine ⟨U.attach.image pick,?_,?_⟩
  · rw [card_image_of_injective _ inj, card_attach]
  · intro k hk
    obtain ⟨s,_,rfl⟩ := mem_image.mp hk
    exact ⟨(H s).2.1, Gap.outside hp full (mem s) (H s)⟩

lemma budget (hp : Rigid p) (B : Finset (Fin n)) (b : ∀ k ∈ B, p k < k ∧ lab p k ∉ R) :
    (∑ s ∈ R, count p s) + #B + #B ≤ n := by
  have H : ∑ i : Fin n, (mark (lab p i ∈ R) + mark (i ∈ B) + mark (p i ∈ B)) ≤
      ∑ _i : Fin n, (1:ℕ) := by
    apply sum_le_sum
    intro i _
    by_cases v : i ∈ B
    · obtain ⟨u,w⟩ := b i v
      have ne : p i ∉ B := by
        intro a
        have := (b _ a).1
        rw [hp.inv] at this
        exact lt_asymm u this
      simp [v,ne,w]
    · by_cases a : p i ∈ B
      · have d := (b _ a).2
        rw [flip hp] at d
        simp [v,d,a]
      · by_cases d : lab p i ∈ R <;> simp [v,d,a]
  have E : ∑ s ∈ R, count p s = ∑ i, mark (lab p i ∈ R) := by
    unfold count
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    by_cases d : lab p i ∈ R
    · rw [sum_eq_single_of_mem _ d (fun t _ h => no (Ne.symm h)),yes d,yes rfl]
    · rw [sum_eq_zero (fun t h => no (show lab p i ≠ t from fun e => d (e.symm ▸ h))),no d]
  rw [E]
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp p (fun i => mark (i ∈ B)),marks] at H
  simpa using H

lemma full_bound (hp : Rigid p) (full : Full p R) : 4 * #R ≤ n + 3 := by
  let U := R.filter (Twice p)
  have single : #(R \ U) ≤ 1 := by
    apply card_le_one.mpr
    intro s hs t ht
    obtain ⟨a,b⟩ := mem_sdiff.mp hs
    obtain ⟨c,d⟩ := mem_sdiff.mp ht
    have ns : ¬ Twice p s := fun g => b (mem_filter.mpr ⟨a,g⟩)
    have nt : ¬ Twice p t := fun g => d (mem_filter.mpr ⟨c,g⟩)
    exact le_antisymm (le_of_not_gt fun h => no_two_singles hp full c a h nt ns)
      (le_of_not_gt fun h => no_two_singles hp full a c h ns nt)
  rw [card_sdiff_of_subset (show U ⊆ R from filter_subset ..)] at single
  have inside : #R + #U ≤ ∑ t ∈ R, count p t := by
    have E : ∑ t ∈ R, mark (Twice p t) = #U := card_mark R _
    have K : ∑ _t ∈ R, (1:ℕ) = #R := by simp
    rw [← E,← K,← sum_add_distrib]
    apply sum_le_sum
    intro t ht
    by_cases s : Twice p t
    · rw [yes s];exact s.two
    · rw [no s];exact full.positive t ht
  obtain ⟨B,h,b⟩ := outside_rows hp full
  have x := budget hp B b
  rw [h] at x
  change _ + #U + #U ≤ n at x
  omega

/-- If a permutation is determined by its antidiagonal counts, a run of r
    consecutive positive counts requires at least 4r−3 rows. Indexing begins
    at 0 for the permutation and at 1 for the antidiagonal labels. -/
theorem upper (p : Equiv.Perm (Fin n))
    (unique : ∀ q : Equiv.Perm (Fin n), count q = count p → q = p)
    (s r : ℕ) (run : ∀ t : ℕ, s ≤ t → t < s+r → 0 < count p t) :
    r ≤ (n + 3) / 4 := by
  have h : Full p (Ico s (s+r)) := by
    constructor
    · intro t h
      exact run _ (mem_Ico.mp h).1 (mem_Ico.mp h).2
    · intro x a y b t l u
      rw [mem_Ico] at a b ⊢
      omega
  have := full_bound unique h
  rw [Nat.card_Ico] at this
  omega

end

end Runs

end

/-! A leading fixed point shifts all existing labels by two. -/

namespace Xray

open Finset
variable {n : ℕ}

lemma counts (p : Equiv.Perm (Fin n)) (s : ℕ) :
    profile (matrix p) s = (Runs.count p s : ℝ) := by
  unfold profile Runs.count
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single_of_mem (p i) (mem_univ _) (fun j _ h => by simp [matrix,Ne.symm h])]
  by_cases e : Runs.lab p i = s
  · rw [Runs.yes e]
    simp [label,matrix,show i.val + (p i).val + 1 = s from by simpa [Runs.lab,Runs.dest,add_assoc] using e]
  · rw [Runs.no e]
    simp [label,show i.val + (p i).val + 1 ≠ s from by simpa [Runs.lab,Runs.dest,add_assoc] using e]

def Single (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ A : Square n, DS A → profile A = profile (matrix p) → A = matrix p

lemma Single.rigid {p : Equiv.Perm (Fin n)} (h : Single p) : Runs.Rigid p := by
  intro q hq
  have E := h (matrix q) (matrix_DS q) (by funext s;rw [counts,counts,hq])
  apply Equiv.ext
  intro i
  have y := congrFun (congrFun E i) (p i)
  by_contra v
  simp [matrix,v] at y

private lemma front (f : Fin (n+1) → ℝ) :
    ∑ i, f i = f 0 + ∑ j : Fin n, f j.succ := by
  rw [← add_sum_erase _ _ (mem_univ 0)]
  congr 1
  symm
  apply sum_bij (fun i _ => i.succ)
  · intro i _;simp
  · exact fun _ _ _ _ h => Fin.succ_inj.mp h
  · intro j
    refine Fin.cases ?_ (fun i _ => ⟨i,mem_univ _,rfl⟩) j
    simp
  · exact fun _ _ => rfl

private def addFront (p : Equiv.Perm (Fin n)) : Fin (n+1) → Fin (n+1) :=
  Fin.cases 0 (fun i => (p i).succ)

private def extend (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  ⟨addFront p,addFront p.symm,
   fun x => by cases x using Fin.cases <;> simp [addFront],
   fun x => by cases x using Fin.cases <;> simp [addFront]⟩

private def interior (A : Square (n+1)) : Square n := fun i j => A i.succ j.succ

private lemma corner (A : Square (n+1)) : profile A 1 = A 0 0 := by
  unfold profile label
  rw [front]
  simp

private lemma borders {A : Square (n+1)} (a : DS A) (v : A 0 0 = 1) :
    (∀ i : Fin n, A i.succ 0 = 0) ∧ (∀ j : Fin n, A 0 j.succ = 0) := by
  have r := a.2.1 0
  have c := a.2.2 0
  rw [front,v] at r c
  have U : ∑ i : Fin n, A i.succ 0 = 0 := by linarith
  have V : ∑ j : Fin n, A 0 j.succ = 0 := by linarith
  exact ⟨fun i => (sum_eq_zero_iff_of_nonneg (fun i _ => a.1 i.succ 0)).mp U i (mem_univ _),
    fun j => (sum_eq_zero_iff_of_nonneg (fun j _ => a.1 0 j.succ)).mp V j (mem_univ _)⟩

private lemma submatrix {A : Square (n+1)} (a : DS A) (v : A 0 0 = 1) :
    DS (interior A) ∧ ∀ s, profile (interior A) s = profile A (s+2) := by
  obtain ⟨r,c⟩ := borders a v
  constructor
  · refine ⟨fun i j => a.1 _ _,?_,?_⟩
    · intro i
      have h := a.2.1 i.succ
      rw [front,r,zero_add] at h
      exact h
    · intro j
      have h := a.2.2 j.succ
      rw [front,c,zero_add] at h
      exact h
  · intro s
    unfold profile
    conv => rhs;rw [front]
    have z : ∑ j, (if label 0 j = s+2 then A 0 j else 0) = 0 := by
      rw [front]
      simp [label,c]
    rw [z,zero_add]
    apply sum_congr rfl
    intro i _
    conv => rhs;rw [front]
    simp only [r,ite_self,zero_add,interior]
    apply sum_congr rfl
    intro j _
    simp only [show label i.succ j.succ = label i j + 2 by simp only [label,Fin.val_succ];omega,add_left_inj]

private lemma peel (p : Equiv.Perm (Fin n)) :
    interior (matrix (extend p)) = matrix p ∧ matrix (extend p) 0 0 = 1 := by
  constructor
  · funext i j
    simp [interior,matrix,extend,addFront]
  · simp [matrix,extend,addFront]

lemma lift_single {p : Equiv.Perm (Fin n)} (h : Single p) :
    Single (extend p) ∧ ∀ s, profile (matrix (extend p)) (s+2) = profile (matrix p) s := by
  obtain ⟨int,corner'⟩ := peel p
  have B := matrix_DS (extend p)
  have tail := (submatrix B corner').2
  rw [int] at tail
  refine ⟨?_,fun s => (tail s).symm⟩
  intro A ha x
  have h₀ : A 0 0 = 1 := by rw [← corner A,x,corner,corner']
  obtain ⟨ds,v⟩ := submatrix ha h₀
  have eq := h (interior A) ds (by funext s;rw [v,x,tail])
  obtain ⟨ra,ca⟩ := borders ha h₀
  obtain ⟨rb,cb⟩ := borders B corner'
  funext i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · rw [h₀,corner']
  · rw [ca,cb]
  · rw [ra,rb]
  · exact congrFun (congrFun (eq.trans int.symm) _) _

private lemma all_sizes (k m : ℕ) :
    ∃ p : Equiv.Perm (Fin (4*k+1+m)), Single p ∧ ∃ s : ℕ, ∀ t : ℕ,
      s ≤ t → t < s+(k+1) → 0 < profile (matrix p) t := by
  induction m with
  | zero =>
    obtain ⟨p,_,run,single⟩ := long_runs k
    exact ⟨p,single,5*k+1,fun t h l => run t h (by omega)⟩
  | succ m ih =>
    obtain ⟨p,h,s,run⟩ := ih
    obtain ⟨u,v⟩ := lift_single h
    refine ⟨extend p,u,s+2,fun t lo hi => ?_⟩
    rw [show t = (t-2)+2 by omega,v]
    exact run (t-2) (by omega) (by omega)

/-- A run of length floor((n+3)/4) exists at every positive size, even if
    competing matrices may be arbitrary real doubly stochastic matrices.
    No longer run is possible under uniqueness among permutations alone. -/
theorem sharp (n : ℕ) (hn : 0 < n) :
    (∀ p : Equiv.Perm (Fin n), (∀ q : Equiv.Perm (Fin n),
        Runs.count q = Runs.count p → q = p) →
      ∀ s r : ℕ, (∀ t, s ≤ t → t < s+r → 0 < Runs.count p t) → r ≤ (n+3)/4) ∧
    ∃ p : Equiv.Perm (Fin n), (∀ q : Equiv.Perm (Fin n),
        Runs.count q = Runs.count p → q = p) ∧
      DS (matrix p) ∧ (∀ A : Square n, DS A → profile A = profile (matrix p) → A = matrix p) ∧
      ∃ s, ∀ t : ℕ, s ≤ t → t < s+(n+3)/4 → 0 < Runs.count p t := by
  refine ⟨Runs.upper,?_⟩
  let k := (n-1)/4
  let m := (n-1)%4
  have eq : 4*k+1+m=n := by unfold k m;omega
  have H := all_sizes k m
  rw [eq] at H
  obtain ⟨p,h,s,r⟩ := H
  refine ⟨p,h.rigid,matrix_DS p,h,s,fun t lo hi => ?_⟩
  have := r t lo (by unfold k;omega)
  rw [counts,Nat.cast_pos] at this
  exact this

end Xray

#print axioms Runs.upper
#print axioms Xray.long_runs
#print axioms Xray.sharp
