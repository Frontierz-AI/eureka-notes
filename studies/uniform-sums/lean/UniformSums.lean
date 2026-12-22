import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact

/-!
# Sums of two dependent uniform random variables

Pau Garcia-Milà, Eureka Notes.
Lean 4.24.0 and Mathlib v4.24.0.

The final theorem is Packing.density_two_iff. It expands both the coupling and
the convex order in the statement. Packing.threshold_bound is the finite core.
The argument from it to a probability measure uses the Riesz extension and
representation theorems. Packing.density_two gives the joint tail criterion
of Chaudhary and Khandelwal separately. The coupling proof does not invoke it.
-/

section WeightedGraph

open Finset

/-! The weighted graph inequality in the proof for sums of two uniforms.
Edges may be stored in either direction. A loop contributes twice to degree. -/

namespace UniformSums

variable {ι : Type*} [Fintype ι]

/-- Choose a common threshold by maximizing the adjusted mean of a subset. -/
private lemma threshold (d : ι → ℝ) (z : ℝ) (hz : 0 ≤ z)
    (ht : z ≤ ∑ i, d i) : ∃ t : ℝ, (∑ i, max (d i - t) 0) = z := by
  classical
  let f (s : Finset ι) := ((∑ i ∈ s, d i) - z) / (s.card : ℝ)
  obtain ⟨s, _, hmax⟩ := exists_max_image _ f (powerset_nonempty (univ : Finset ι))
  let t := f s
  refine ⟨t, le_antisymm ?_ ?_⟩
  · let b := univ.filter (fun i => t ≤ d i)
    have hfilter : (∑ i, max (d i - t) 0) = ∑ i ∈ b, (d i - t) := by
      unfold b
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      split
      · next h => exact max_eq_left (sub_nonneg.mpr h)
      · next h => exact max_eq_right (sub_nonpos.mpr (le_of_not_ge h))
    rw [hfilter]
    by_cases h : b = ∅
    · simpa [h] using hz
    have hc : 0 < (b.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr h))
    have hb : (∑ i ∈ b, d i) - z ≤ t * b.card :=
      (div_le_iff₀ hc).mp (hmax b (mem_powerset.mpr (subset_univ _)))
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    linarith
  · by_cases h : s = ∅
    · have hzero : t = 0 := by simp [t, f, h]
      rw [hzero]
      exact ht.trans (sum_le_sum (fun i _ => by simp))
    have hc : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr h))
    have he : (s.card : ℝ) * t = (∑ i ∈ s, d i) - z :=
      mul_div_cancel₀ _ (ne_of_gt hc)
    calc
      z = ∑ i ∈ s, (d i - t) := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, he]
        ring
      _ ≤ ∑ i ∈ s, max (d i - t) 0 := sum_le_sum (fun _ _ => le_max_left _ _)
      _ ≤ ∑ i, max (d i - t) 0 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => le_max_right _ _)

private def excess (t x : ℝ) := max (x-t) 0

private lemma half_edge {t x y w : ℝ} (h : x ≤ y) (hw : 0 ≤ w) :
    2*x*w - w^2 ≤
      (x - excess t x)*w + (y - excess t y)*w + excess t x * excess t y := by
  have hx : 0 ≤ excess t x := le_max_right _ _
  have hp : excess t x ≤ excess t y := max_le_max (sub_le_sub_right h _) le_rfl
  have hr : x - excess t x ≤ y - excess t y := by
    have hr' : excess t y ≤ y - x + excess t x :=
      max_le (by linarith only [show x - t ≤ excess t x from le_max_left _ _])
        (by linarith only [h, hx])
    linarith only [hr']
  nlinarith only [mul_le_mul_of_nonneg_right hr hw, mul_le_mul_of_nonneg_left hp hx,
                  sq_nonneg (w - excess t x)]

private lemma edge (t x y : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    2*min x y*w - w^2 ≤
      (x - excess t x)*w + (y - excess t y)*w + excess t x * excess t y := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]
    exact half_edge h hw
  · rw [min_eq_right h]
    linarith only [half_edge (t := t) h hw]

private lemma vertex (t x : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (x - excess t x)*(x-a) + (2*x*a - x^2 - a^2) ≤ t*(a - excess t x) := by
  have h : x ≤ t + excess t x := by
    have hh : x-t ≤ excess t x := le_max_left _ _
    linarith
  have hp : x * excess t x = (t + excess t x) * excess t x := by
    unfold excess
    rcases le_total 0 (x-t) with hh | hh
    · rw [max_eq_left hh]
      ring
    · rw [max_eq_right hh]
      ring
  nlinarith only [mul_le_mul_of_nonneg_right h ha, hp, sq_nonneg (a - excess t x)]

/-- Vertex zero has incident weights a and degree ∑ a. On the other vertices
    d gives the degrees, including a. Store each other edge once in w.
    Summing both directions at each vertex counts diagonal entries twice. -/
theorem weighted_graph (d a : ι → ℝ) (w : ι → ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hw : ∀ i j, 0 ≤ w i j)
    (degree : ∀ i, d i = a i + (∑ j, w i j) + ∑ j, w j i) :
    (∑ i, ∑ j, (2 * min (d i) (d j) * w i j - (w i j)^2)) +
      (∑ i, (2*d i*a i - (d i)^2 - (a i)^2)) ≤ (∑ i, a i)^2 := by
  have ha' : (∑ i, a i) ≤ ∑ i, d i := by
    refine sum_le_sum (fun i _ => ?_)
    rw [degree i]
    exact le_trans (le_add_of_nonneg_right (sum_nonneg (fun j _ => hw i j)))
      (le_add_of_nonneg_right (sum_nonneg (fun j _ => hw j i)))
  obtain ⟨t, ht⟩ := threshold d _ (sum_nonneg (fun i _ => ha i)) ha'
  let p i := excess t (d i)
  let b i := d i - p i
  have pp : (∑ i, p i) = ∑ i, a i := ht
  have e : (∑ i, ∑ j, (2 * min (d i) (d j) * w i j - (w i j)^2)) ≤
      (∑ i, ∑ j, (b i * w i j + b j * w i j + p i * p j)) :=
    sum_le_sum (fun i _ => sum_le_sum (fun j _ => edge t (d i) (d j) (hw i j)))
  have collect : (∑ i, ∑ j, (b i * w i j + b j * w i j + p i * p j)) =
      (∑ i, b i * (d i - a i)) + (∑ i, a i)^2 := by
    simp only [sum_add_distrib]
    rw [← sum_mul_sum, pp, ← pow_two, sum_comm (f := fun i j => b j * w i j),
        ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [← mul_sum, ← mul_sum, degree i]
    ring
  have v : (∑ i, b i * (d i - a i)) +
      (∑ i, (2*d i*a i - (d i)^2 - (a i)^2)) ≤ 0 := by
    rw [← sum_add_distrib]
    calc
      _ ≤ ∑ i, t * (a i - p i) := sum_le_sum (fun i _ => vertex t (d i) (ha i))
      _ = 0 := by rw [← mul_sum, sum_sub_distrib, pp, sub_self, mul_zero]
  linarith only [e, collect, v]

end UniformSums

end WeightedGraph

noncomputable section

namespace Packing

open scoped Classical

/-! ## An alternative for finite systems of strict inequalities -/

section Optimality

open Finset

/-- A finite system of strict linear inequalities on a space of directions.
The second witness improves all constraints, so the objective multiplier
can be normalized to one. -/
theorem alternatives {U T : Type} (S : Finset T) (P : U → Prop)
    (L : U → ℝ) (r : U → T → ℝ)
    (zero : ∃ v, P v ∧ L v = 0 ∧ ∀ i ∈ S, r v i = 0)
    (lin : ∀ u v, P u → P v → ∀ a b : ℝ, ∃ d, P d ∧ L d = a*L u+b*L v ∧
        ∀ i ∈ S, r d i = a*r u i+b*r v i)
    (strict : ∃ v, P v ∧ ∀ i ∈ S, 0 < r v i)
    (no : ∀ v, P v → (∀ i ∈ S, 0 < r v i) → L v ≤ 0) :
    ∃ w : T → ℝ, (∀ i ∈ S, 0 ≤ w i) ∧
        ∀ v, P v → L v + ∑ i ∈ S, w i * r v i = 0 := by
  classical
  let A : Set (ℝ × (↥S → ℝ)) := {x | ∃ u, P u ∧ L u < x.1 ∧ ∀ i : ↥S, r u i < x.2 i}
  have op : IsOpen A := by
    have e : A = ⋃ u, ⋃ _ : P u, {x : (ℝ × (↥S → ℝ)) | L u < x.1} ∩
        ⋂ i : ↥S, {x : (ℝ × (↥S → ℝ)) | r u i < x.2 i} := by ext; simp [A,and_left_comm]
    rw [e]
    exact isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
      (isOpen_lt continuous_const continuous_fst).inter
       (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
        ((continuous_apply i).comp continuous_snd))
  have cv : Convex ℝ A := by
    rintro x ⟨u,pu,hu,su⟩ y ⟨v,pv,hv,sv⟩ a b ha hb h
    obtain ⟨d,pd,hd,sd⟩ := lin u v pu pv a b
    have mix {e f g k : ℝ} (p : e < f) (q : g < k) : a*e+b*g < a*f+b*k := by
      rcases eq_or_lt_of_le ha with ez|ep
      · have : b = 1 := by linarith
        simpa [←ez,this] using q
      exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left p ep) (mul_le_mul_of_nonneg_left q.le hb)
    refine ⟨d,pd,hd.trans_lt (mix hu hv),fun i => (sd i i.property).trans_lt (mix (su i) (sv i))⟩
  have outside : (0 : (ℝ × (↥S → ℝ))) ∉ A := by
    rintro ⟨u,pu,hu,su⟩
    obtain ⟨d,pd,hd,sd⟩ := lin u u pu pu (-1) 0
    have h := no d pd (by
      intro i hi
      have : r u i < 0 := su ⟨i,hi⟩
      rw [sd i hi]
      linarith)
    change L u < 0 at hu
    linarith
  obtain ⟨f,hf⟩ := geometric_hahn_banach_point_open cv op outside
  rw [map_zero] at hf
  let F (u : U) : (ℝ × (↥S → ℝ)) := (L u,fun i => r u i)
  obtain ⟨o,po,lo,ro⟩ := zero
  have ho : F o = 0 := Prod.ext lo (funext fun i => ro i i.property)
  let e : (ℝ × (↥S → ℝ)) := (1,fun _ => 1)
  have he : 0 < f e := hf e ⟨o,po,by change L o < 1; linarith, by
    intro i
    change r o i < 1
    rw [ro i i.property]
    exact zero_lt_one⟩
  have nonneg (x : (ℝ × (↥S → ℝ))) {u : U} (pu : P u) (hx : F u ≤ x) : 0 ≤ f x := by
    by_contra! h
    obtain ⟨d,pd,hd,sd⟩ := lin u u pu pu (f e) 0
    have mem : f e • x + (-f x) • e ∈ A := by
      refine ⟨d,pd,?_,?_⟩
      · change _ < f e*x.1 + (-f x)*1
        rw [hd]
        linarith [mul_le_mul_of_nonneg_left (show L u ≤ x.1 from hx.1) he.le]
      · intro i
        change _ < f e*x.2 i + (-f x)*1
        rw [sd i i.property]
        linarith [mul_le_mul_of_nonneg_left (show r u i ≤ x.2 i from hx.2 i) he.le]
    have w := hf _ mem
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at w
    linarith
  have annihilates (u) (pu : P u) : f (F u) = 0 := by
    obtain ⟨d,pd,hd,sd⟩ := lin u u pu pu (-1) 0
    have hm : F d = -F u := by
      refine Prod.ext ?_ (funext fun i => ?_)
      · change L d = -L u
        rw [hd]; ring
      · change r d i = -r u i
        rw [sd i i.property]; ring
    have l := nonneg (F u) pu le_rfl
    have k := nonneg (F d) pd le_rfl
    rw [hm, map_neg] at k
    exact le_antisymm (by linarith) l
  let unit : (ℝ × (↥S → ℝ)) := (1,0)
  have pos : 0 < f unit := by
    have hn := nonneg unit po (by rw [ho]; exact ⟨zero_le_one,le_rfl⟩)
    obtain ⟨u,pu,hr⟩ := strict
    obtain ⟨d,pd,hd,sd⟩ := lin u u pu pu (-1) 0
    have h0 := hf ((L d+1) • unit) ⟨d,pd,by change L d < (L d+1)*1; linarith,by
      intro i
      change r d i < (L d+1)*0
      rw [sd i i.property]
      linarith [hr i i.property]⟩
    rw [map_smul,smul_eq_mul] at h0
    exact lt_of_le_of_ne hn (fun h => by rw [← h,mul_zero] at h0; exact lt_irrefl _ h0)
  let base (i : T) : (ℝ × (↥S → ℝ)) := (0,fun j => if i = j.val then 1 else 0)
  refine ⟨fun i => f (base i)/f unit, ?_, ?_⟩
  · intro i _
    apply div_nonneg _ pos.le
    apply nonneg _ po
    rw [ho]
    exact ⟨le_rfl,fun _ => by simp [base]; split <;> simp⟩
  · intro u pu
    have repr : F u = L u • unit + ∑ i ∈ S, r u i • base i := by
      apply Prod.ext
      · rw [Prod.fst_add,Prod.fst_sum,Prod.smul_fst]
        simp [F,unit,base]
      · funext i
        rw [Prod.snd_add,Prod.snd_sum,Prod.smul_snd]
        simp [F,unit,base,Finset.sum_apply,mul_ite,i.property]
    have h := annihilates u pu
    rw [repr,map_add,map_smul,smul_eq_mul,map_sum] at h
    apply (mul_left_inj' pos.ne').mp
    rw [zero_mul,add_mul,sum_mul]
    apply Eq.trans _ h
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,smul_eq_mul]
      field_simp

end Optimality

/-! ## Compactness, deletion, merging and splitting -/

section Reduction

open Finset

abbrev Row := ℕ → ℝ

def level (I : Finset ℕ) (l : Row) (i : ℕ) :=
  ∑ k ∈ I, if k ≤ i then l k else 0

def mass (A : Finset ℕ) (z : Row) := 2 * ∑ j ∈ A, z j

def moment (A : Finset ℕ) (b z : Row) := ∑ j ∈ A, z j * (2*b j - z j)

def gain (I J : Finset ℕ) (l D x z : Row) :=
  (∑ i ∈ I, l i * (1-x i)) - ∑ j ∈ J, D j * z j

structure Data (I : Finset ℕ) (l : Row) : Prop where
  start : 0 ∈ I
  pos : ∀ i ∈ I, i ≠ 0 → 0 < l i

structure Fits (I J : Finset ℕ) (l D x b z : Row) : Prop where
  anchor : x 0 = 0
  inputs : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1
  ordered : ∀ i ∈ I, ∀ k ∈ I, i < k → x i ≤ x k
  sizes : ∀ j ∈ J, 0 ≤ z j ∧ z j ≤ b j ∧ b j ≤ 2
  spacing : ∀ h ∈ J, ∀ j ∈ J, h < j → b h + z j ≤ b j
  total : mass J z = 1
  lower : ∀ A ⊆ J, (mass A z)^2 ≤ moment A b z
  pairs : ∀ i ∈ I, ∀ k ∈ I, ∀ j ∈ J, D j < level I l i + level I l k →
    x i < 1 → x k < 1 → b j ≤ x i + x k

def Safe (I J : Finset ℕ) :=
  ∀ l D x b z, Data I l → Fits I J l D x b z → gain I J l D x z ≤ 0

def Smaller (I J : Finset ℕ) := ∀ U V : Finset ℕ, U.card + V.card < I.card + J.card → Safe U V

def Best (I J : Finset ℕ) (l D x z : Row) :=
  ∀ u v w, Fits I J l D u v w → gain I J l D u w ≤ gain I J l D x z

variable {I J : Finset ℕ} {l D x b z : Row}

lemma Fits.nonempty (h : Fits I J l D x b z) : J.Nonempty := by
  by_contra hn
  have t := h.total
  simp [mass,Finset.not_nonempty_iff_eq_empty.mp hn] at t

lemma mass_insert {A : Finset ℕ} {i : ℕ} (hi : i ∉ A) (z : Row) :
    mass (insert i A) z = 2*z i + mass A z := by
  rw [mass, sum_insert hi, mul_add, mass]

lemma moment_insert {A : Finset ℕ} {i : ℕ} (hi : i ∉ A) (b z : Row) :
    moment (insert i A) b z = z i*(2*b i-z i)+moment A b z :=
  sum_insert hi

lemma mass_union {A B : Finset ℕ} (h : Disjoint A B) (z : Row) :
    mass (A ∪ B) z = mass A z + mass B z := by simp only [mass,sum_union h,mul_add]

lemma moment_union {A B : Finset ℕ} (h : Disjoint A B) (b z : Row) :
    moment (A ∪ B) b z = moment A b z + moment B b z :=
  sum_union h

lemma Fits.gap (h : Fits I J l D x b z) {i : ℕ} (hi : i ∈ J) (p : 0 < z i) :
    z i < b i := by
  have u := h.lower {i} (singleton_subset_iff.mpr hi)
  simp [mass,moment] at u
  by_contra! hle
  nlinarith [mul_le_mul_of_nonneg_left hle p.le]

lemma Fits.cap (h : Fits I J l D x b z) {S : Finset ℕ} (sub : S ⊆ J)
    (eq : moment S b z = (mass S z)^2) {i : ℕ} (hi : i ∈ S) (p : 0 < z i) :
    b i < 2*mass S z := by
  have u := h.lower (S.erase i) ((erase_subset _ _).trans sub)
  rw [← insert_erase hi, mass_insert (notMem_erase i S), moment_insert (notMem_erase i S)] at eq
  rw [← insert_erase hi, mass_insert (notMem_erase i S)]
  by_contra! hle
  nlinarith [mul_le_mul_of_nonneg_left hle p.le]

lemma Fits.floor (h : Fits I J l D x b z) {S : Finset ℕ} (sub : S ⊆ J)
    (eq : moment S b z = (mass S z)^2) {i : ℕ} (hi : i ∈ J \ S) (p : 0 < z i) :
    2*mass S z + z i < b i := by
  obtain ⟨hJ,hS⟩ := mem_sdiff.mp hi
  have u := h.lower _ (insert_subset hJ sub)
  rw [mass_insert hS,moment_insert hS,eq] at u
  by_contra! hle
  nlinarith [mul_le_mul_of_nonneg_left hle p.le]

lemma predecessor (d : Data I l) {i : ℕ} (hi : i ∈ I) (hn : i ≠ 0) :
    ∃ a ∈ I, a < i ∧ (∀ j ∈ I, j < i → j ≤ a) ∧ level I l i = level I l a + l i := by
  obtain ⟨a,m,ha⟩ := (I.filter (· < i)).exists_max_image id
    ⟨0,mem_filter.mpr ⟨d.start,Nat.pos_of_ne_zero hn⟩⟩
  obtain ⟨ma,lt⟩ := mem_filter.mp m
  have maxa (j : ℕ) (mj : j ∈ I) (lj : j < i) : j ≤ a :=
    ha j (mem_filter.mpr ⟨mj,lj⟩)
  refine ⟨a,ma,lt,maxa,?_⟩
  have split (t : ℕ) (mt : t ∈ I) : (if t ≤ i then l t else 0) =
      (if t ≤ a then l t else 0) + (if i = t then l t else 0) := by
    rcases lt_trichotomy t i with e|e|e
    · simp [maxa t mt e,e.le,e.ne']
    · subst t
      simp [lt.not_ge]
    · simp [e.not_ge,(lt.trans e).not_ge,e.ne]
  unfold level
  rw [sum_congr rfl split,sum_add_distrib,sum_ite_eq,if_pos hi]

lemma eraseColumn (d : Data I l) (h : Fits I J l D x b z) (ih : Smaller I J)
    (win : 0 < gain I J l D x z) : ∀ j ∈ J, 0 < z j := by
  intro j hj
  by_contra! hz
  have e := le_antisymm hz (h.sizes j hj).1
  have sub := erase_subset j J
  have eq : mass (J.erase j) z = 1 := by
    have := h.total
    rwa [← insert_erase hj, mass_insert (notMem_erase j J), e, mul_zero, zero_add] at this
  have tr : Fits I (J.erase j) l D x b z :=
    ⟨h.anchor,h.inputs,h.ordered,fun i hi => h.sizes i (sub hi),
      fun i hi k hk => h.spacing i (sub hi) k (sub hk),eq,
      fun A m => h.lower A (m.trans sub),fun a ma k mk i mi => h.pairs a ma k mk i (sub mi)⟩
  have p := ih I (J.erase j) (Nat.add_lt_add_left (card_erase_lt_of_mem hj) _) l D x b z d tr
  unfold gain at win p
  rw [← add_sum_erase J (fun i => D i*z i) hj, e, mul_zero, zero_add] at win
  exact not_lt.mpr p win

lemma dropInput (d : Data I l) (h : Fits I J l D x b z) (ih : Smaller I J)
    (win : 0 < gain I J l D x z) {i : ℕ} (hi : i ∈ I) (hn : i ≠ 0)
    (a : Row) (pos : ∀ j ∈ I.erase i, j ≠ 0 → 0 < a j)
    (carry : ∀ j ∈ I.erase i, ∃ k ∈ I, x k = x j ∧ level (I.erase i) a j ≤ level I l k)
    (sum : (∑ j ∈ I.erase i, a j*(1-x j)) = ∑ j ∈ I, l j*(1-x j)) : False := by
  have sub := erase_subset i I
  have d' : Data (I.erase i) a := ⟨mem_erase.mpr ⟨Ne.symm hn,d.start⟩,pos⟩
  have h' : Fits (I.erase i) J a D x b z := by
    refine ⟨h.anchor,fun j m => h.inputs j (sub m),fun j m k n => h.ordered j (sub m) k (sub n),
      h.sizes,h.spacing,h.total,h.lower,?_⟩
    intro j mj k mk t mt ld jx kx
    obtain ⟨p,mp,hp,ep⟩ := carry j mj
    obtain ⟨q,mq,hq,eq⟩ := carry k mk
    rw [← hp,← hq]
    exact h.pairs p mp q mq t mt (lt_of_lt_of_le ld (add_le_add ep eq)) (hp.trans_lt jx) (hq.trans_lt kx)
  have e := ih (I.erase i) J (Nat.add_lt_add_right (card_erase_lt_of_mem hi) _) a D x b z d' h'
  unfold gain at e
  rw [sum] at e
  exact not_lt.mpr e win

lemma noEndpoint (d : Data I l) (h : Fits I J l D x b z) (ih : Smaller I J)
    (win : 0 < gain I J l D x z) : ∀ i ∈ I, x i < 1 := by
  intro i hi
  refine lt_of_le_of_ne (h.inputs i hi).2 ?_
  intro e
  have ne : i ≠ 0 := by rintro rfl; linarith [h.anchor]
  apply dropInput d h ih win hi ne l (fun j m => d.pos j (mem_of_mem_erase m))
  · intro j m
    refine ⟨j,mem_of_mem_erase m,rfl,?_⟩
    unfold level
    rw [← add_sum_erase I _ hi]
    have := d.pos i hi ne
    split <;> linarith
  · rw [← add_sum_erase I _ hi,e]
    ring

lemma noTies (d : Data I l) (h : Fits I J l D x b z) (ih : Smaller I J)
    (win : 0 < gain I J l D x z) : ∀ j ∈ I, ∀ i ∈ I, j < i → x j < x i := by
  intro j mj i mi lt
  refine lt_of_le_of_ne (h.ordered j mj i mi lt) ?_
  intro e
  have ne : i ≠ 0 := by omega
  obtain ⟨a,ma,ai,most,lev⟩ := predecessor d mi ne
  have eq : x a = x i := by
    rcases (most j mj lt).eq_or_lt with rfl|u
    · exact e
    · exact le_antisymm (h.ordered _ ma _ mi ai) (e ▸ h.ordered j mj _ ma u)
  let L : Row := fun k => l k + if a = k then l i else 0
  have am : a ∈ I.erase i := mem_erase.mpr ⟨ai.ne,ma⟩
  refine dropInput d h ih win mi ne L ?_ ?_ ?_
  · intro k mk nk
    have := d.pos k (mem_of_mem_erase mk) nk
    have := d.pos i mi ne
    unfold L
    split <;> linarith
  · intro k mk
    have hlev : level (I.erase i) L k =
        level I l k - (if i ≤ k then l i else 0) + (if a ≤ k then l i else 0) := by
      unfold level L
      have expand (t : ℕ) : (if t ≤ k then l t + (if a = t then l i else 0) else 0) =
          (if t ≤ k then l t else 0) + (if a = t then (if a ≤ k then l i else 0) else 0) := by
        split_ifs <;> grind
      simp_rw [expand]
      rw [sum_add_distrib,sum_ite_eq,if_pos am,← add_sum_erase I _ mi]
      ring
    obtain ⟨ki,mk'⟩ := mem_erase.mp mk
    rcases lt_or_gt_of_ne ki with u|u
    · rcases (most k mk' u).eq_or_lt with rfl|v
      · exact ⟨i,mi,eq.symm,by rw [hlev,lev]; simp [u.not_ge]⟩
      · exact ⟨k,mk',rfl,by rw [hlev]; simp [u.not_ge,v.not_ge]⟩
    · exact ⟨k,mk',rfl,by rw [hlev]; simp [u.le,(ai.trans u).le]⟩
  · unfold L
    simp_rw [add_mul,ite_mul,zero_mul]
    rw [sum_add_distrib,sum_ite_eq,if_pos am,eq,← add_sum_erase I _ mi, add_comm]

def cut (a p : ℝ) (x : Row) : Row := fun i => min 1 (max 0 ((x i-a)/p))

def relocate (a p : ℝ) (b : Row) : Row := fun j => (b j-2*a)/p
def shrink (p : ℝ) (z : Row) : Row := fun j => z j/p

lemma mass_scale (S : Finset ℕ) (p : ℝ) (z : Row) : mass S (shrink p z) = mass S z/p := by
  simp only [mass,shrink, div_eq_mul_inv,←sum_mul,mul_assoc]

lemma moment_scale (S : Finset ℕ) (a p : ℝ) (b z : Row) :
    moment S (relocate a p b) (shrink p z) = (moment S b z - 2*a*mass S z) / p^2 := by
  unfold moment mass shrink relocate
  rw [← mul_assoc,mul_sum,← sum_sub_distrib,div_eq_mul_inv _ (p^2),sum_mul]
  apply sum_congr rfl
  intro i _
  ring

lemma rescale (h : Fits I J l D x b z) {S : Finset ℕ} (sub : S ⊆ J)
    {a p : ℝ} (ha : 0 ≤ a) (hp : 0 < p) (top : a+p ≤ 1) (eq : mass S z = p)
    (bounds : ∀ j ∈ S, 2*a + z j ≤ b j ∧ b j ≤ 2*(a+p))
    (slack : ∀ A ⊆ S, (mass A z)^2 + 2*a*mass A z ≤ moment A b z) :
    Fits I S l D (cut a p x) (relocate a p b) (shrink p z) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have u : (0-a)/p ≤ 0 := (div_le_iff₀ hp).mpr (by linarith)
    unfold cut
    rw [h.anchor,max_eq_left u,min_eq_right zero_le_one]
  · intros
    exact ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩
  · intro i mi k mk lt
    exact min_le_min le_rfl (max_le_max le_rfl (div_le_div_of_nonneg_right
      (sub_le_sub_right (h.ordered i mi k mk lt) a) hp.le))
  · intro j mj
    obtain ⟨lo,hi⟩ := bounds j mj
    refine ⟨div_nonneg (h.sizes j (sub mj)).1 hp.le,div_le_div_of_nonneg_right ?_ hp.le,
      (div_le_iff₀ hp).mpr ?_⟩ <;> linarith
  · intro i mi j mj ij
    simp only [relocate,shrink, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith [h.spacing i (sub mi) j (sub mj) ij]) hp.le
  · rw [mass_scale,eq,div_self hp.ne']
  · intro A mA
    rw [mass_scale,moment_scale,div_pow]
    exact div_le_div_of_nonneg_right (by linarith [slack A mA]) (sq_nonneg _)
  · intro i mi k mk j mj low xi xk
    have unit (t : ℕ) (ht : cut a p x t < 1) : x t < 1 ∧ (x t-a)/p ≤ cut a p x t := by
      unfold cut at *
      have u := (min_lt_iff.mp ht).resolve_left (lt_irrefl _)
      have := (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt u)
      rw [min_eq_right u.le]
      exact ⟨by linarith,le_max_right ..⟩
    obtain ⟨hi,ui⟩ := unit i xi
    obtain ⟨hk,uk⟩ := unit k xk
    refine le_trans ?_ (add_le_add ui uk)
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith [h.pairs i mi k mk j (sub mj) low hi hk]) hp.le

lemma cut_identity (h : Fits I J l D x b z) {p : ℝ} (pos : 0 < p) (lt : p < 1)
    {i : ℕ} (mi : i ∈ I) :
    p*(1-cut 0 p x i) + (1-p)*(1-cut p (1-p) x i) = 1-x i := by
  have ht : 0 < 1-p := by linarith
  obtain ⟨lo,hi⟩ := h.inputs i mi
  simp only [cut,sub_zero,max_eq_right (div_nonneg lo pos.le)]
  rcases le_total (x i) p with e|e
  · rw [min_eq_right ((div_le_iff₀ pos).mpr (by linarith)),
        max_eq_left ((div_le_iff₀ ht).mpr (by linarith)),min_eq_right zero_le_one]
    field_simp
    ring
  · have g := (one_le_div pos).mpr e
    rw [min_eq_left g, max_eq_right (div_nonneg (sub_nonneg.mpr e) ht.le),
        min_eq_right ((div_le_iff₀ ht).mpr (by linarith))]
    field_simp
    ring

lemma noContact (d : Data I l) (h : Fits I J l D x b z) (ih : Smaller I J)
    (win : 0 < gain I J l D x z) (pos : ∀ j ∈ J, 0 < z j) {S : Finset ℕ}
    (sub : S ⊆ J) (ne : S.Nonempty) (lt : S ≠ J) : (mass S z)^2 < moment S b z := by
  refine (h.lower S sub).lt_of_ne ?_
  intro tight
  have eq := tight.symm
  let T := J \ S
  let p := mass S z
  have tsub : T ⊆ J := sdiff_subset
  have tn : T.Nonempty := sdiff_nonempty.mpr fun w => lt (Subset.antisymm sub w)
  have st : Disjoint S T := disjoint_left.mpr fun _ m k => (mem_sdiff.mp k).2 m
  have join : S ∪ T = J := union_sdiff_of_subset sub
  have frac (A : Finset ℕ) (incl : A ⊆ J) (ha : A.Nonempty) : 0 < mass A z :=
    mul_pos (by norm_num) (sum_pos (fun i m => pos i (incl m)) ha)
  have pm : 0 < p := frac S sub ne
  have te : mass T z = 1-p := by
    have u := mass_union st z
    rw [join,h.total] at u
    unfold p
    linarith
  have tp := frac T tsub tn
  rw [te] at tp
  have pu : p < 1 := by linarith
  have left := rescale h sub (le_refl 0) pm (by linarith) rfl
    (fun j m => ⟨by rw [mul_zero,zero_add]; exact (h.sizes _ (sub m)).2.1,by
      rw [zero_add]; exact (h.cap sub eq m (pos _ (sub m))).le⟩)
    (fun A m => by simpa using h.lower A (m.trans sub))
  have right := rescale h tsub pm.le tp (by linarith) te
    (fun j m => ⟨(h.floor sub eq m (pos _ (tsub m))).le,by linarith [(h.sizes j (tsub m)).2.2]⟩)
    (by
      intro A m
      have disj := st.mono_right m
      have u := h.lower _ (union_subset sub (m.trans tsub))
      rw [mass_union disj,moment_union disj,eq] at u
      unfold p
      nlinarith)
  have sr := ih I S (Nat.add_lt_add_left (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,lt⟩)) _) _ _ _ _ _ d left
  have tl : T ≠ J := by
    obtain ⟨a,m⟩ := ne
    exact fun e => disjoint_left.mp st m (e.symm ▸ sub m)
  have tr := ih I T (Nat.add_lt_add_left (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨tsub,tl⟩)) _) _ _ _ _ _ d right
  have total : gain I J l D x z =
      p*gain I S l D (cut 0 p x) (shrink p z) +
      (1-p)*gain I T l D (cut p (1-p) x) (shrink (1-p) z) := by
    have scale (A) (q : ℝ) (hq : 0 < q) :
        q*(∑ i ∈ A, D i * shrink q z i) = ∑ i ∈ A, D i * z i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      unfold shrink
      field_simp
    have X : p * (∑ i ∈ I, l i*(1-cut 0 p x i)) +
        (1-p) * (∑ i ∈ I, l i*(1-cut p (1-p) x i)) = ∑ i ∈ I,l i*(1-x i) := by
      rw [mul_sum,mul_sum, ←sum_add_distrib]
      apply sum_congr rfl
      intro i m
      linear_combination l i * cut_identity h pm pu m
    have Z := sum_union st (f:=fun i => D i*z i)
    rw [join] at Z
    unfold gain
    rw [mul_sub,mul_sub,scale _ _ pm,scale _ _ tp,Z,← X]
    ring
  rw [total] at win
  exact not_lt.mpr (add_nonpos (mul_nonpos_of_nonneg_of_nonpos pm.le sr)
    (mul_nonpos_of_nonneg_of_nonpos tp.le tr)) win

abbrev Space := Row × Row × Row

lemma fits_closed (I J : Finset ℕ) (l D : Row) :
    IsClosed {p : Space | Fits I J l D p.1 p.2.1 p.2.2} := by
  have eq (x b z : Row) : Fits I J l D x b z ↔ x 0 = 0 ∧
      (∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1) ∧ (∀ i ∈ I, ∀ k ∈ I, i < k → x i ≤ x k) ∧
      (∀ j ∈ J, 0 ≤ z j ∧ z j ≤ b j ∧ b j ≤ 2) ∧
      (∀ h ∈ J, ∀ j ∈ J, h < j → b h + z j ≤ b j) ∧ mass J z = 1 ∧
      (∀ A ⊆ J, (mass A z)^2 ≤ moment A b z) ∧
      ∀ i ∈ I, ∀ k ∈ I, ∀ j ∈ J, D j < level I l i + level I l k →
        (1 ≤ x i ∨ 1 ≤ x k ∨ b j ≤ x i + x k) := by
    constructor
    · intro h
      refine ⟨h.anchor,h.inputs,h.ordered,h.sizes,h.spacing,h.total,h.lower,?_⟩
      intro i mi k mk j mj e
      exact or_iff_not_imp_left.mpr fun r => or_iff_not_imp_left.mpr fun t =>
        h.pairs i mi k mk j mj e (lt_of_not_ge r) (lt_of_not_ge t)
    · rintro ⟨a,u,o,s,t,r,e,m⟩
      exact ⟨a,u,o,s,t,r,e,fun i hi k hk j hj l x y =>
        ((m i hi k hk j hj l).resolve_left x.not_ge).resolve_left y.not_ge⟩
  simp only [eq,Set.setOf_and,Set.setOf_or,Set.setOf_forall]
  repeat' first | apply IsClosed.inter | apply IsClosed.union | apply isClosed_iInter; intro
  all_goals first | apply isClosed_le | apply isClosed_eq
  all_goals try simp only [mass,moment]
  all_goals fun_prop

def limit (x : Row) : Row := fun i => min 2 (max 0 (x i))

lemma limit_eq (f : Row) {i : ℕ} (a : 0 ≤ f i) (b : f i ≤ 2) : limit f i = f i :=
  by simp [limit,max_eq_right a,min_eq_right b]

lemma boxed (d : Data I l) (h : Fits I J l D x b z) :
    Fits I J l D (limit x) (limit b) (limit z) ∧
    gain I J l D (limit x) (limit z) = gain I J l D x z := by
  have a (i) (mi : i ∈ I) := limit_eq x (h.inputs i mi).1
    ((h.inputs i mi).2.trans (by norm_num))
  have p (j) (mj : j ∈ J) := limit_eq z (h.sizes j mj).1
    ((h.sizes j mj).2.1.trans (h.sizes j mj).2.2)
  have q (j) (mj : j ∈ J) := limit_eq b ((h.sizes j mj).1.trans (h.sizes j mj).2.1)
    (h.sizes j mj).2.2
  have m (A) (s : A ⊆ J) : mass A (limit z) = mass A z := by
    rw [mass, mass, sum_congr rfl (fun j mj => p j (s mj))]
  constructor
  · refine ⟨(a 0 d.start).trans h.anchor,?_,?_,?_,?_,(m J (Subset.refl _)).trans h.total,?_,?_⟩
    · intro i mi
      rw [a i mi]
      exact h.inputs i mi
    · intro i mi k mk
      rw [a i mi,a k mk]
      exact h.ordered i mi k mk
    · intro j mj
      rw [p j mj,q j mj]
      exact h.sizes j mj
    · intro i mi j mj
      rw [p j mj,q j mj,q i mi]
      exact h.spacing i mi j mj
    · intro A sub
      rw [m A sub]
      refine (h.lower A sub).trans_eq ?_
      apply sum_congr rfl
      intro i mi
      rw [q i (sub mi),p i (sub mi)]
    · intro i mi k mk j mj
      rw [a i mi,a k mk,q j mj]
      exact h.pairs i mi k mk j mj
  · unfold gain
    congr 1
    · apply sum_congr rfl
      intro i mi
      rw [a i mi]
    · apply sum_congr rfl
      intro i mi
      rw [p i mi]

lemma maximize (d : Data I l) (h : Fits I J l D x b z) (win : 0 < gain I J l D x z) :
    ∃ u v w, Fits I J l D u v w ∧ 0 < gain I J l D u w ∧ Best I J l D u w := by
  let S := Set.Icc (0 : Space) (fun _ => 2,(fun _ => 2),fun _ => 2)
  let box (x b z : Row) : Space := (limit x, limit b, limit z)
  have bounds (x b z) : box x b z ∈ S := by
    have low (f : Row) : 0 ≤ limit f := fun _ => le_min (by norm_num) (le_max_left ..)
    have hi (f : Row) : limit f ≤ fun _ => 2 := fun _ => min_le_left ..
    exact ⟨⟨low _,low _,low _⟩,hi _,hi _,hi _⟩
  have compact := (show IsCompact S from isCompact_Icc).inter_right (fits_closed I J l D)
  let F (p : Space) := gain I J l D p.1 p.2.2
  have cf : Continuous F := by unfold F gain; fun_prop
  obtain ⟨p,hp,H⟩ := compact.exists_isMaxOn
    ⟨_,bounds x b z,(boxed d h).1⟩ cf.continuousOn
  have best : Best I J l D p.1 p.2.2 := by
    intro u v w hw
    rw [← (boxed d hw).2]
    exact H ⟨bounds u v w,(boxed d hw).1⟩
  exact ⟨_,_,_,hp.2,win.trans_le (best x b z h),best⟩

end Reduction

/-! ## Feasible directions at a minimal counterexample -/

section Stationary

open Finset
open Filter Topology

variable {I J : Finset ℕ} {l D x b z : Row}

structure Witness (I J : Finset ℕ) (l D x b z : Row) : Prop where
  data : Data I l
  fits : Fits I J l D x b z
  ih : Smaller I J
  win : 0 < gain I J l D x z
  best : Best I J l D x z

lemma Witness.pos (s : Witness I J l D x b z) : ∀ j ∈ J, 0 < z j :=
  eraseColumn s.data s.fits s.ih s.win

lemma Witness.hi (s : Witness I J l D x b z) : ∀ i ∈ I, x i < 1 :=
  noEndpoint s.data s.fits s.ih s.win

lemma Witness.ord (s : Witness I J l D x b z) : ∀ i ∈ I, ∀ k ∈ I, i < k → x i < x k :=
  noTies s.data s.fits s.ih s.win

lemma Witness.inc (s : Witness I J l D x b z) : ∀ i ∈ J, ∀ j ∈ J, i < j → b i < b j :=
  fun i hi j hj l => lt_of_lt_of_le (lt_add_of_pos_right _ (s.pos j hj)) (s.fits.spacing i hi j hj l)

lemma Witness.pair (s : Witness I J l D x b z) (i) (mi : i ∈ I) (k) (mk : k ∈ I)
    (j) (mj : j ∈ J) (e : D j < level I l i + level I l k) : b j ≤ x i + x k :=
  s.fits.pairs i mi k mk j mj e (s.hi i mi) (s.hi k mk)

def drift (x u : Row) (t : ℝ) : Row := fun i => x i + t*u i

@[simp] lemma drift_zero (x u : Row) : drift x u 0 = x := by ext; simp [drift]

def slope (A : Finset ℕ) (b z v w : Row) :=
  ∑ j ∈ A, (z j*v j+(b j-z j)*w j)

def delta (I J : Finset ℕ) (l D u w : Row) :=
  -(∑ i ∈ I, l i*u i) - ∑ j ∈ J, D j*w j

lemma gain_change (I J : Finset ℕ) (l D x z u w : Row) (t : ℝ) :
    gain I J l D (drift x u t) (drift z w t) =
      gain I J l D x z + t*delta I J l D u w := by
  have E : (∑ i ∈ I, l i * (1-drift x u t i)) =
      (∑ i ∈ I,l i*(1-x i)) - t*(∑ i ∈ I,l i*u i) := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold drift
    ring
  have F : (∑ j ∈ J, D j * drift z w t j) =
      (∑ j ∈ J,D j*z j) + t*(∑ j ∈ J,D j*w j) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold drift
    ring
  unfold gain delta
  rw [E,F]
  ring

lemma near (f g : ℝ → ℝ) (cf : Continuous f) (cg : Continuous g) (p : f 0 < g 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), f t < g t :=
  (cf.continuousAt.eventually_lt cg.continuousAt p).filter_mono nhdsWithin_le_nhds

lemma step {x y u v : ℝ} (le : x ≤ y) (sign : x = y → u ≤ v) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), x+t*u ≤ y+t*v := by
  rcases le.eq_or_lt with h|h
  · have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
    exact hh.mono fun t ht => add_le_add h.le (mul_le_mul_of_nonneg_left (sign h) ht.le)
  · exact (near (fun t => x+t*u) (fun t => y+t*v) (by fun_prop) (by fun_prop)
      (by simpa using h)).mono fun _ v => v.le

lemma fullStep (s : Witness I J l D x b z) {v w : Row}
    (tangent : ∑ j ∈ J, w j = 0)
    (pos : moment J b z = 1 → 0 < slope J b z v w) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), (mass J (drift z w t))^2 ≤ moment J (drift b v t) (drift z w t) := by
  have level (t : ℝ) : mass J (drift z w t) = 1 := by
    simp only [mass,drift,sum_add_distrib,← mul_sum,tangent,mul_zero,add_zero]
    exact s.fits.total
  have low := s.fits.lower J (Subset.refl _)
  rw [s.fits.total,one_pow] at low
  let V := ∑ j ∈ J, w j*(2*v j-w j)
  have expand (t : ℝ) : moment J (drift b v t) (drift z w t) =
      moment J b z + t*(2*slope J b z v w + t*V) := by
    unfold moment slope V
    simp only [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold drift
    ring
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  rcases low.eq_or_lt with e|e
  · have u := near (fun _ => 0) (fun t => 2*slope J b z v w+t*V) (by fun_prop)
      (by fun_prop) (by simp; linarith [pos e.symm])
    filter_upwards [ht,u] with t t0 k
    rw [level,one_pow,expand,←e]
    exact le_add_of_nonneg_right (mul_nonneg t0.le k.le)
  · have u := near (fun _ => 1) (fun t => moment J b z + t*(2*slope J b z v w+t*V))
      (by fun_prop) (by fun_prop) (by simpa using e)
    filter_upwards [u] with t k
    rw [level,one_pow,expand]
    exact k.le

lemma subStep (s : Witness I J l D x b z) {v w : Row} (tangent : ∑ j ∈ J, w j = 0)
    (pos : moment J b z = 1 → 0 < slope J b z v w) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ A ⊆ J,
      (mass A (drift z w t))^2 ≤ moment A (drift b v t) (drift z w t) := by
  have a : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ A ∈ J.powerset,
      (mass A (drift z w t))^2 ≤ moment A (drift b v t) (drift z w t) := by
    apply (eventually_all_finset _).mpr
    intro A mA
    by_cases h : A = J
    · subst A
      exact fullStep s tangent pos
    by_cases em : A = ∅
    · simp [mass,moment,em]
    have ne := Finset.nonempty_iff_ne_empty.mpr em
    have d := noContact s.data s.fits s.ih s.win s.pos (mem_powerset.mp mA) ne h
    exact (near (fun t => (mass A (drift z w t))^2)
      (fun t => moment A (drift b v t) (drift z w t))
      (by unfold mass drift; fun_prop) (by unfold moment drift; fun_prop)
      (by simpa using d)).mono fun _ h => h.le
  exact a.mono fun _ h A m => h A (mem_powerset.mpr m)

theorem stationary (s : Witness I J l D x b z) {u v w : Row} (start : u 0 = 0)
    (tangent : ∑ j ∈ J, w j = 0)
    (top : ∀ j ∈ J, b j = 2 → v j ≤ 0)
    (cap : ∀ i ∈ J, ∀ j ∈ J, i < j → b i + z j = b j → v i + w j ≤ v j)
    (pairs : ∀ i ∈ I, ∀ k ∈ I, ∀ j ∈ J, D j < level I l i + level I l k →
      b j = x i + x k → v j ≤ u i + u k)
    (momentum : moment J b z = 1 → 0 < slope J b z v w) : delta I J l D u w ≤ 0 := by
  have inputs : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ∈ I, 0 ≤ drift x u t i ∧ drift x u t i ≤ 1 := by
    apply (eventually_all_finset I).mpr
    intro i mi
    have low : 0 = x i → (0:ℝ) ≤ u i := by
      intro hi
      by_cases e : i = 0
      · rw [e,start]
      · linarith [s.ord 0 s.data.start i mi (Nat.pos_of_ne_zero e),s.fits.anchor]
    have up : x i = 1 → u i ≤ 0 := fun h => ((s.hi i mi).ne h).elim
    filter_upwards [step (s.fits.inputs i mi).1 low,step (s.fits.inputs i mi).2 up] with t a b
    simpa [drift] using And.intro a b
  have order : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ∈ I, ∀ k ∈ I, i < k → drift x u t i ≤ drift x u t k := by
    refine (eventually_all_finset I).mpr fun i mi => (eventually_all_finset I).mpr fun k mk => ?_
    by_cases h : i < k
    · exact (step (s.ord i mi k mk h).le (u:=u i) (v:=u k)
        (fun e => ((s.ord i mi k mk h).ne e).elim)).mono fun _ q _ => q
    · exact Eventually.of_forall fun _ p => (h p).elim
  have size : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j ∈ J,
      0 ≤ drift z w t j ∧ drift z w t j ≤ drift b v t j ∧ drift b v t j ≤ 2 := by
    refine (eventually_all_finset J).mpr fun j mj => ?_
    have p := s.pos j mj
    have q := s.fits.gap mj p
    have a := step p.le (u:=0) (v:=w j) (fun e => (p.ne e).elim)
    have c := step q.le (u:=w j) (v:=v j) (fun e => (q.ne e).elim)
    have e := step (s.fits.sizes j mj).2.2 (top j mj)
    filter_upwards [a,c,e] with t a c e
    simpa [drift] using And.intro a (And.intro c e)
  have gaps : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ∈ J, ∀ j ∈ J,
      i < j → drift b v t i + drift z w t j ≤ drift b v t j := by
    refine (eventually_all_finset J).mpr fun i mi => (eventually_all_finset J).mpr fun j mj => ?_
    by_cases e : i < j
    · filter_upwards [step (s.fits.spacing i mi j mj e) (cap i mi j mj e)] with t p
      intro _
      unfold drift
      linarith
    · exact Eventually.of_forall fun _ p => (e p).elim
  have matchings : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ∈ I, ∀ k ∈ I, ∀ j ∈ J,
      D j < level I l i + level I l k → drift b v t j ≤ drift x u t i + drift x u t k := by
    refine (eventually_all_finset I).mpr fun i mi => (eventually_all_finset I).mpr fun k mk =>
      (eventually_all_finset J).mpr fun j mj => ?_
    by_cases h : D j < level I l i + level I l k
    · filter_upwards [step (s.pair i mi k mk j mj h) (pairs i mi k mk j mj h)] with t e
      intro _
      unfold drift
      linarith
    · exact Eventually.of_forall fun _ p => (h p).elim
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have test : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧
      Fits I J l D (drift x u t) (drift b v t) (drift z w t) := by
    filter_upwards [ht,inputs,order,size,gaps,matchings,subStep s tangent momentum]
      with t tp xin ord sz gap ma partials
    refine ⟨tp,by simp [drift,s.fits.anchor,start],xin,ord,sz,gap,?_,partials,?_⟩
    · simp only [mass,drift,sum_add_distrib,←mul_sum,tangent,mul_zero,add_zero]
      exact s.fits.total
    · exact fun i mi k mk j mj e _ _ => ma i mi k mk j mj e
  obtain ⟨t,tp,h⟩ := test.exists
  have obj := s.best _ _ _ h
  rw [gain_change] at obj
  exact nonpos_of_mul_nonpos_right (by linarith only [obj] : t * delta I J l D u w ≤ 0) tp

lemma Witness.funded (s : Witness I J l D x b z) : 0 < ∑ i ∈ I.erase 0, l i := by
  have low (j : ℕ) (mj : j ∈ J) : l 0 + l 0 ≤ D j := by
    by_contra! h
    have lev : level I l 0 = l 0 := by simp [level,s.data.start]
    have p := s.pair 0 s.data.start 0 s.data.start j mj (by rw [lev]; exact h)
    have := s.fits.gap mj (s.pos j mj)
    linarith [s.fits.anchor,s.pos j mj]
  have budget : l 0 ≤ ∑ j ∈ J, D j*z j := by
    have u := sum_le_sum (s:=J) (fun j mj => mul_le_mul_of_nonneg_right (low j mj) (s.pos j mj).le)
    rw [←mul_sum] at u
    have m := s.fits.total
    unfold mass at m
    linarith only [u,congrArg (fun y => (l 0) * y) m]
  have h := s.win
  unfold gain at h
  rw [← add_sum_erase I _ s.data.start, s.fits.anchor] at h
  have p : ∑ i ∈ I.erase 0, l i * (1-x i) ≤ ∑ i ∈ I.erase 0, l i := by
    apply sum_le_sum
    intro i mi
    obtain ⟨ne,m⟩ := mem_erase.mp mi
    nlinarith [s.data.pos i m ne,(s.fits.inputs i m).1]
  linarith

lemma Witness.full (s : Witness I J l D x b z) : moment J b z = 1 := by
  by_contra e
  let u : Row := fun i => if i = 0 then 0 else -1
  have stat := stationary s (u:=u) (v:=fun _ => -2) (w:=fun _ => 0)
    (by simp [u]) (by simp) (by intros; norm_num) (by intros; linarith)
    (by intros; unfold u; split_ifs <;> norm_num) (fun h => (e h).elim)
  have r : (∑ i ∈ I.erase 0, l i*u i) = -∑ i ∈ I.erase 0, l i := by
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro i m
    simp [u,(mem_erase.mp m).1]
  unfold delta at stat
  rw [← add_sum_erase I _ s.data.start, r] at stat
  simp [u] at stat
  linarith [s.funded]

lemma Witness.top (s : Witness I J l D x b z) {j} (mj : j ∈ J) : b j < 2 := by
  have c := s.fits.cap (Subset.refl J) (by rw [s.full,s.fits.total,one_pow]) mj (s.pos j mj)
  rwa [s.fits.total,mul_one] at c

abbrev Label := Unit ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ))

def touching (b z : Row) (i j : ℕ) := i < j ∧ b i + z j = b j

def binding (I : Finset ℕ) (l D x b : Row) (i k j : ℕ) :=
  k ≠ 0 ∧ D j < level I l i + level I l k ∧ b j = x i + x k

def active (I J : Finset ℕ) (l D x b z : Row) : Finset Label :=
  ({()} : Finset Unit).disjSum
    (((J ×ˢ J).filter fun p => touching b z p.1 p.2).disjSum
      ((I ×ˢ I ×ˢ J).filter fun p => binding I l D x b p.1 p.2.1 p.2.2))

def allowed (J : Finset ℕ) (d : Space) := d.1 0 = 0 ∧ ∑ j ∈ J, d.2.2 j = 0

def diff (I J : Finset ℕ) (l D : Row) (d : Space) := delta I J l D d.1 d.2.2

def form (J : Finset ℕ) (b z : Row) (d : Space) : Label → ℝ
  | .inl _ => slope J b z d.2.1 d.2.2
  | .inr (.inl (i,j)) => d.2.1 j - d.2.1 i - d.2.2 j
  | .inr (.inr (i,k,j)) => d.1 i + d.1 k - d.2.1 j

theorem Witness.strict (s : Witness I J l D x b z) :
    ∃ d, allowed J d ∧ ∀ t ∈ active I J l D x b z, 0 < form J b z d t := by
  let d : Space := (fun i => if i = 0 then 0 else 4, fun j => 1+b j, fun _ => 0)
  refine ⟨d,by simp [allowed,d],?_⟩
  rintro (e|⟨i,j⟩|⟨i,k,j⟩) mt
  · simp only [form,slope,d,mul_zero,add_zero]
    apply sum_pos _ s.fits.nonempty
    intro j mj
    exact mul_pos (s.pos j mj) (by linarith [(s.fits.sizes j mj).2.1,s.pos j mj])
  · simp [active,touching] at mt
    obtain ⟨⟨mi,mj⟩,lt,_⟩ := mt
    simp only [form,d]
    linarith [s.inc i mi j mj lt]
  · simp [active,binding] at mt
    obtain ⟨⟨_,_,mj⟩,ne,_⟩ := mt
    simp only [form,d,if_neg ne]
    split <;> linarith [s.top mj]

theorem Witness.no (s : Witness I J l D x b z) (d : Space) (h : allowed J d)
    (p : ∀ t ∈ active I J l D x b z, 0 < form J b z d t) : diff I J l D d ≤ 0 := by
  have pair (i) (mi : i ∈ I) (k) (mk : k ∈ I) (j) (mj : j ∈ J)
      (e : D j < level I l i + level I l k) (t : b j = x i + x k) (ne : k ≠ 0) :
      d.2.1 j ≤ d.1 i + d.1 k := by
    have := p (.inr (.inr (i,k,j))) (by simp [active,binding,mi,mk,mj,ne,e,t])
    exact (sub_pos.mp this).le
  apply stationary s (v:=d.2.1) h.1 h.2
  · exact fun _ mj eq => ((s.top mj).ne eq).elim
  · intro i mi j mj lt eq
    have := p (.inr (.inl (i,j))) (by simp [active,touching,mi,mj,lt,eq])
    simp only [form] at this
    linarith
  · intro i mi k mk j mj e t
    by_cases ne : k = 0
    · by_cases ni : i = 0
      · rw [ne,ni,s.fits.anchor] at t
        linarith [(s.fits.sizes j mj).2.1,s.pos j mj]
      · rw [add_comm]
        exact pair k mk i mi j mj (by rwa [add_comm]) (by rwa [add_comm]) ni
    exact pair i mi k mk j mj e t ne
  · exact fun _ => p (.inl ()) (by simp [active])

theorem Witness.prices (s : Witness I J l D x b z) :
    ∃ c : Label → ℝ, (∀ t ∈ active I J l D x b z, 0 ≤ c t) ∧
      ∀ d, allowed J d → diff I J l D d + ∑ t ∈ active I J l D x b z, c t * form J b z d t = 0 := by
  apply alternatives _ _ _ _ _ _ s.strict s.no
  · refine ⟨(fun _ => 0, fun _ => 0, fun _ => 0),by simp [allowed],by simp [diff,delta],?_⟩
    rintro (e|⟨i,j⟩|⟨i,k,j⟩) _ <;> simp [form,slope]
  · intro u v a h p q
    let d : Space := (fun i => p * u.1 i + q * v.1 i,
      fun j => p * u.2.1 j + q * v.2.1 j, fun j => p * u.2.2 j + q * v.2.2 j)
    refine ⟨d, ?_, ?_, ?_⟩
    · simp [allowed,d,a.1,h.1,sum_add_distrib,←mul_sum,a.2,h.2]
    · have join (K : Finset ℕ) (f y r : Row) :
          (∑ i ∈ K, f i*(p*y i+q*r i)) = p*(∑ i ∈ K, f i*y i) + q*(∑ i ∈ K, f i*r i) := by
        rw [mul_sum, mul_sum, ←sum_add_distrib]
        apply sum_congr rfl
        intro i _
        ring
      simp only [diff,d,delta,join]
      ring
    · rintro (e|⟨i,j⟩|⟨i,k,j⟩) _ <;> simp only [d,form,slope]
      · rw [mul_sum,mul_sum,←sum_add_distrib]
        apply sum_congr rfl
        intro i _
        ring
      · ring
      · ring

abbrev Matrix := ℕ → ℕ → ℝ
abbrev Array3 := ℕ → ℕ → ℕ → ℝ

structure Certificate (I J : Finset ℕ) (l D x b z : Row) (α : ℝ) (η : Matrix) (γ : Array3) :
    Prop where
  ha : 0 ≤ α
  he : ∀ i ∈ J, ∀ j ∈ J, 0 ≤ η i j
  hg : ∀ i ∈ I, ∀ k ∈ I, ∀ j ∈ J, 0 ≤ γ i k j
  touch : ∀ i ∈ J, ∀ j ∈ J, 0 < η i j → touching b z i j
  bind : ∀ i ∈ I, ∀ k ∈ I, ∀ j ∈ J, 0 < γ i k j → binding I l D x b i k j
  balance : ∀ u v w : Row, u 0 = 0 → ∑ j ∈ J, w j = 0 →
    delta I J l D u w + α*slope J b z v w +
      (∑ i ∈ J, ∑ j ∈ J, η i j * (v j - v i - w j)) +
      (∑ i ∈ I, ∑ k ∈ I, ∑ j ∈ J, γ i k j * (u i + u k - v j)) = 0

theorem Witness.cert (s : Witness I J l D x b z) :
    ∃ α η γ, Certificate I J l D x b z α η γ := by
  obtain ⟨c,pos,zero⟩ := s.prices
  refine ⟨c (.inl ()),fun i j => if touching b z i j then c (.inr (.inl (i,j))) else 0,
    fun i k j => if binding I l D x b i k j then c (.inr (.inr (i,k,j))) else 0,?_⟩
  constructor
  · exact pos _ (by simp [active])
  · intro i mi j mj
    split
    · exact pos _ (by simp [active, *])
    · exact le_rfl
  · intro i mi k mk j mj
    split
    · exact pos _ (by simp [active, *])
    · exact le_rfl
  · intro i mi j mj
    split <;> simp [*]
  · intro i mi k mk j mj
    split <;> simp [*]
  · intro u v w hu hw
    have e := zero (u,v,w) ⟨hu,hw⟩
    simp only [active,sum_disjSum,sum_singleton,sum_filter,sum_product,diff,form] at e
    simpa only [ite_mul,zero_mul,add_assoc] using e

end Stationary

/-! ## Incidence equations and the finite bound -/

section Duality

open Finset
open Filter Topology

variable {I J : Finset ℕ} {l D x b z : Row}
variable {α : ℝ} {η : Matrix} {γ : Array3}

def rows (I : Finset ℕ) (g : Matrix) (i : ℕ) := ∑ k ∈ I, g i k
def cols (I : Finset ℕ) (g : Matrix) (k : ℕ) := ∑ i ∈ I, g i k
def degree (I : Finset ℕ) (g : Matrix) (i : ℕ) := rows I g i + cols I g i
def weights (J : Finset ℕ) (γ : Array3) (i k : ℕ) := ∑ j ∈ J, γ i k j
def value (I : Finset ℕ) (γ : Array3) (j : ℕ) := ∑ i ∈ I, ∑ k ∈ I, γ i k j

lemma exchange3 (I J : Finset ℕ) (f : Array3) :
    (∑ i ∈ I, ∑ k ∈ I, ∑ j ∈ J, f i k j) = ∑ j ∈ J, ∑ i ∈ I, ∑ k ∈ I, f i k j := by
  rw [sum_comm (s:=J)]
  exact sum_congr rfl fun _ _ => sum_comm

lemma timesCols (I : Finset ℕ) (g : Matrix) (f : Row) :
    (∑ i ∈ I, ∑ k ∈ I, g i k * f k) = ∑ k ∈ I, cols I g k * f k := by
  simp only [cols,sum_mul]
  exact sum_comm

lemma incidence (I J : Finset ℕ) (γ : Array3) (u v : Row) :
    (∑ i ∈ I, ∑ k ∈ I, ∑ j ∈ J, γ i k j * (u i + u k - v j)) =
      (∑ i ∈ I, degree I (weights J γ) i * u i) - ∑ j ∈ J, value I γ j * v j := by
  have t : (∑ i ∈ I, ∑ k ∈ I, ∑ j ∈ J, γ i k j * v j) = ∑ j ∈ J, value I γ j * v j := by
    rw [exchange3]
    simp only [value,sum_mul]
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,t]
  simp only [degree,add_mul,sum_add_distrib,←timesCols,rows,weights,sum_mul]

lemma caps (J : Finset ℕ) (η : Matrix) (v w : Row) :
    (∑ i ∈ J, ∑ j ∈ J, η i j * (v j - v i - w j)) =
    (∑ j ∈ J, cols J η j * v j) - (∑ i ∈ J, rows J η i * v i) - ∑ j ∈ J, cols J η j * w j := by
  simp only [mul_sub,sum_sub_distrib,←timesCols,rows,sum_mul]

def residue (J : Finset ℕ) (D b z : Row) (α : ℝ) (η : Matrix) (j : ℕ) :=
  -D j + α * (b j - z j) - cols J η j

lemma Certificate.linear (c : Certificate I J l D x b z α η γ) (u v w : Row)
    (hu : u 0 = 0) (hw : ∑ j ∈ J, w j = 0) :
    (∑ i ∈ I, (degree I (weights J γ) i - l i) * u i) +
    (∑ j ∈ J, (α*z j + cols J η j - rows J η j - value I γ j) * v j) +
    (∑ j ∈ J, residue J D b z α η j * w j) = 0 := by
  have e := c.balance u v w hu hw
  rw [incidence,caps] at e
  simp only [residue,delta,slope,sub_mul,add_mul,neg_mul,sum_neg_distrib,
    sum_sub_distrib,sum_add_distrib,mul_assoc,←mul_sum] at e ⊢
  linarith only [e]

lemma Certificate.vertex (c : Certificate I J l D x b z α η γ)
    {i} (m : i ∈ I) (ne : i ≠ 0) : degree I (weights J γ) i = l i := by
  have e := c.linear (fun r => if i = r then 1 else 0) (fun _ => 0) (fun _ => 0)
    (by simp [ne]) (by simp)
  simpa [mul_ite,m,sub_eq_zero] using e

lemma Certificate.bin (c : Certificate I J l D x b z α η γ)
    {j} (m : j ∈ J) : value I γ j = α*z j + cols J η j - rows J η j := by
  have e := c.linear (fun _ => 0) (fun r => if j = r then 1 else 0)
    (fun _ => 0) rfl (by simp)
  simp [mul_ite,m,sub_eq_zero] at e
  exact e.symm

lemma Certificate.price (c : Certificate I J l D x b z α η γ) (h : J.Nonempty) :
    ∃ β : ℝ, ∀ j ∈ J, -D j + α*b j - β = α*z j + cols J η j := by
  obtain ⟨k,mk⟩ := h
  refine ⟨residue J D b z α η k, ?_⟩
  intro j mj
  have e := c.linear (fun _ => 0) (fun _ => 0)
    (fun r => (if j = r then 1 else 0) - (if k = r then 1 else 0)) rfl
    (by simp [sum_sub_distrib,mj,mk])
  simp only [mul_zero,sum_const_zero,zero_add,mul_sub,sum_sub_distrib,mul_ite,
    mul_one,sum_ite_eq,if_pos mj,if_pos mk] at e
  unfold residue at e ⊢
  linarith

lemma totalDegree (I J : Finset ℕ) (γ : Array3) :
    (∑ i ∈ I, degree I (weights J γ) i) = 2 * ∑ j ∈ J, value I γ j := by
  simp only [degree,rows,cols,weights,value,sum_add_distrib,two_mul]
  rw [←exchange3, sum_comm (f:=fun i k => ∑ j ∈ J, γ k i j)]

lemma Certificate.total (c : Certificate I J l D x b z α η γ) (h : Fits I J l D x b z) :
    2 * ∑ j ∈ J, value I γ j = α := by
  have e := sum_congr (s₁:=J) rfl (fun j m => c.bin m)
  have f : (∑ j ∈ J, cols J η j) = ∑ j ∈ J, rows J η j := sum_comm
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum,f] at e
  have t := h.total
  unfold mass at t
  linarith only [e,congrArg (fun x => α*x) t]

lemma Certificate.root (c : Certificate I J l D x b z α η γ)
    (s : Witness I J l D x b z) :
    degree I (weights J γ) 0 + (∑ i ∈ I.erase 0, l i) = α := by
  have e := totalDegree I J γ
  rw [c.total s.fits, ←add_sum_erase I _ s.data.start] at e
  exact (congrArg (_ + ·) (sum_congr rfl fun _ m =>
    (c.vertex (mem_erase.mp m).2 (mem_erase.mp m).1).symm)).trans e

lemma Certificate.pos (c : Certificate I J l D x b z α η γ)
    {i k} (mi : i ∈ I) (mk : k ∈ I) : 0 ≤ weights J γ i k :=
  sum_nonneg (c.hg i mi k mk)

lemma Certificate.strict (c : Certificate I J l D x b z α η γ) (s : Witness I J l D x b z) :
    0 < α := by
  rw [←c.root s]
  exact add_pos_of_nonneg_of_pos (add_nonneg
    (sum_nonneg (fun _ m => c.pos s.data.start m))
    (sum_nonneg (fun _ m => c.pos m s.data.start))) s.funded

lemma squareLower (f : Row) (p : ∀ i ∈ I, 0 ≤ f i) :
    (∑ i ∈ I, f i ^ 2) ≤ (∑ i ∈ I, f i)^2 := by
  rw [sq,sum_mul]
  apply sum_le_sum
  intro i mi
  rw [sq]
  exact mul_le_mul_of_nonneg_left (single_le_sum p mi) (p i mi)

lemma squareSparse (f : Row) (p : ∀ i ∈ I, 0 ≤ f i)
    (uniq : ∀ i ∈ I, ∀ j ∈ I, 0 < f i → 0 < f j → i = j) :
    (∑ i ∈ I, f i)^2 = ∑ i ∈ I, f i ^ 2 := by
  rw [sq,sum_mul]
  apply sum_congr rfl
  intro i mi
  by_cases zero : f i = 0
  · simp [zero]
  rw [sq]
  apply congrArg (f i * ·)
  apply sum_eq_single_of_mem i mi
  intro j mj ne
  exact le_antisymm (not_lt.mp fun hj => ne (uniq j mj i mi hj
    (lt_of_le_of_ne (p i mi) (Ne.symm zero)))) (p j mj)

lemma Witness.same (s : Witness I J l D x b z) {i j} (mi : i ∈ J) (mj : j ∈ J)
    (e : b i = b j) : i = j := by
  rcases lt_trichotomy i j with p|p|p
  · exact ((s.inc i mi j mj p).ne e).elim
  · exact p
  · exact ((s.inc j mj i mi p).ne e.symm).elim

lemma Witness.next (s : Witness I J l D x b z) {h i j} (mi : i ∈ J) (mj : j ∈ J)
    (ei : touching b z h i) (ej : touching b z h j) : i = j := by
  rcases lt_trichotomy i j with p|p|p
  · linarith [ei.2,ej.2,s.fits.spacing i mi j mj p,s.pos i mi]
  · exact p
  · linarith [ei.2,ej.2,s.fits.spacing j mj i mi p,s.pos j mj]

lemma Certificate.square (c : Certificate I J l D x b z α η γ)
    (s : Witness I J l D x b z) :
    (∑ i ∈ J, cols J η i ^ 2) = ∑ i ∈ J, rows J η i ^ 2 := by
  calc
    _ = ∑ i ∈ J, ∑ h ∈ J, η h i ^ 2 := by
      apply sum_congr rfl
      intro i mi
      apply squareSparse _ (fun h mh => c.he h mh i mi)
      intro h mh k mk ph pk
      exact s.same mh mk (by linarith [(c.touch h mh i mi ph).2,(c.touch k mk i mi pk).2])
    _ = ∑ h ∈ J, ∑ i ∈ J, η h i ^ 2 := sum_comm
    _ = _ := by
      symm
      apply sum_congr rfl
      intro h mh
      apply squareSparse _ (c.he h mh)
      exact fun i mi j mj pi pj => s.next mi mj (c.touch h mh i mi pi) (c.touch h mh j mj pj)

lemma Certificate.penalty (c : Certificate I J l D x b z α η γ)
    (s : Witness I J l D x b z) :
    (∑ i ∈ I, ∑ k ∈ I, weights J γ i k ^ 2) ≤ ∑ j ∈ J, value I γ j ^ 2 := by
  calc
    _ = (∑ i ∈ I, ∑ k ∈ I, ∑ j ∈ J, γ i k j ^ 2) := by
      apply sum_congr rfl
      intro i mi
      apply sum_congr rfl
      intro k mk
      apply squareSparse _ (c.hg i mi k mk)
      intro j mj h mh pj ph
      exact s.same mj mh ((c.bind i mi k mk j mj pj).2.2.trans (c.bind i mi k mk h mh ph).2.2.symm)
    _ = ∑ j ∈ J, ∑ i ∈ I, ∑ k ∈ I, γ i k j ^ 2 := exchange3 ..
    _ ≤ _ := by
      apply sum_le_sum
      intro j mj
      have p := fun i mi k mk => c.hg i mi k mk j mj
      exact (sum_le_sum (fun i mi => squareLower _ (p i mi))).trans
        (squareLower _ (fun i mi => sum_nonneg (p i mi)))

lemma Certificate.toZero (c : Certificate I J l D x b z α η γ) (start : 0 ∈ I)
    {i} (m : i ∈ I) : weights J γ i 0 = 0 := by
  apply sum_eq_zero
  intro j mj
  exact le_antisymm (not_lt.mp fun p => (c.bind i m 0 start j mj p).1 rfl)
    (c.hg i m 0 start j mj)

lemma binIdentity (a d θ b z D α β : ℝ)
    (h : θ = α*z+a-d) (p : -D+α*b-β = α*z+a) :
    -2*(D*θ) + 2*α*(b*θ) - θ^2 =
    -2*α*(D*z) + α^2*(z*(2*b-z)) + a^2-d^2 + β*(2*θ) - α*β*(2*z) := by
  rw [h, show D = α*b-β-(α*z+a) by linarith only [p]]
  ring

lemma Certificate.dual (c : Certificate I J l D x b z α η γ)
    (s : Witness I J l D x b z) :
    -2*α*(∑ j ∈ J, D j*z j) =
      -2*(∑ j ∈ J, D j * value I γ j) + 2*α*(∑ j ∈ J, b j * value I γ j)
        - (∑ j ∈ J, value I γ j ^ 2) - α^2 := by
  obtain ⟨β,p⟩ := c.price s.fits.nonempty
  have e := sum_congr (s₁:=J) rfl fun j mj =>
    binIdentity _ _ _ _ _ _ _ _ (c.bin mj) (p j mj)
  simp only [sum_sub_distrib,sum_add_distrib,←mul_sum] at e
  have m := s.full
  have t := s.fits.total
  unfold moment at m
  unfold mass at t
  rw [c.square s, c.total s.fits, m, t] at e
  linarith only [e]

lemma Certificate.fixed (c : Certificate I J l D x b z α η γ)
    (s : Witness I J l D x b z) :
    (∑ j ∈ J, b j * value I γ j) = ∑ i ∈ I, l i * x i := by
  have e := incidence I J γ x b
  have zero : (∑ i ∈ I, ∑ k ∈ I, ∑ j ∈ J, γ i k j * (x i + x k - b j)) = 0 := by
    refine sum_eq_zero fun i mi => sum_eq_zero fun k mk => sum_eq_zero fun j mj => ?_
    rcases (c.hg i mi k mk j mj).eq_or_lt with h|h
    · simp [←h]
    · simp [(c.bind i mi k mk j mj h).2.2]
  rw [zero,eq_comm,sub_eq_zero] at e
  simp_rw [mul_comm (b _) _]
  rw [←e]
  apply sum_congr rfl
  intro i mi
  by_cases ne : i = 0
  · simp [ne,s.fits.anchor]
  rw [c.vertex mi ne]

def surplus (I J : Finset ℕ) (l D : Row) (γ : Array3) (i k : ℕ) :=
  ∑ j ∈ J, γ i k j * (level I l i + level I l k - D j)

def net (I J : Finset ℕ) (l D : Row) (γ : Array3) :=
  ∑ i ∈ I, ∑ k ∈ I, (2*surplus I J l D γ i k - weights J γ i k ^ 2)

lemma Certificate.upper (c : Certificate I J l D x b z α η γ)
    (s : Witness I J l D x b z) :
    2*α * gain I J l D x z ≤ net I J l D γ + 2*α*(∑ i ∈ I, l i) -
      2*(∑ i ∈ I, degree I (weights J γ) i * level I l i) - α^2 := by
  have dual := c.dual s
  rw [c.fixed s] at dual
  unfold gain net
  simp only [mul_sub,mul_one,sum_sub_distrib,←mul_sum]
  unfold surplus
  rw [incidence]
  simp_rw [mul_comm (value I γ _) (D _)]
  linarith only [dual,c.penalty s]

lemma totalLevels (I : Finset ℕ) (l : Row) :
    2*(∑ i ∈ I, l i * level I l i) = (∑ i ∈ I, l i)^2 + ∑ i ∈ I, l i ^ 2 := by
  let f : Matrix := fun i k => if k ≤ i then l i * l k else 0
  have t : (∑ i ∈ I, l i * level I l i) = ∑ i ∈ I, ∑ k ∈ I, f i k := by
    simp only [level,mul_sum,mul_ite,mul_zero,f]
  have u : (∑ i ∈ I, ∑ k ∈ I, f k i) = ∑ i ∈ I, ∑ k ∈ I, f i k := sum_comm
  rw [t,two_mul]
  conv_lhs => rhs; rw [←u]
  rw [←sum_add_distrib,sq,sum_mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i mi
  rw [←sum_add_distrib]
  have e : l i ^ 2 = ∑ k ∈ I, if i = k then l k ^ 2 else 0 := by simp [mi]
  rw [e,←sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rcases lt_trichotomy i k with p|rfl|p
  · simp [f,p.not_ge,p.le,p.ne,mul_comm]
  · simp [f,sq]
  · simp [f,p.not_ge,p.le,p.ne']

lemma Certificate.levelCost (c : Certificate I J l D x b z α η γ)
    (s : Witness I J l D x b z) :
    2*α*(∑ i ∈ I, l i) - 2*(∑ i ∈ I, degree I (weights J γ) i * level I l i) - α^2 =
    -(degree I (weights J γ) 0)^2 - ∑ i ∈ I.erase 0, l i ^ 2 := by
  have core : (∑ i ∈ I.erase 0, degree I (weights J γ) i * level I l i) =
      ∑ i ∈ I.erase 0, l i * level I l i := by
    apply sum_congr rfl
    intro i mi
    rw [c.vertex (mem_erase.mp mi).2 (mem_erase.mp mi).1]
  have atZero : level I l 0 = l 0 := by simp [level,s.data.start]
  have e := totalLevels I l
  rw [←add_sum_erase I _ s.data.start,←add_sum_erase I l s.data.start,
      ←add_sum_erase I (fun i => l i ^ 2) s.data.start,atZero] at e
  rw [←add_sum_erase I l s.data.start,
      ←add_sum_erase I (fun i => degree I (weights J γ) i * level I l i) s.data.start,
      atZero,core,← c.root s]
  linarith only [e]

lemma Witness.last (s : Witness I J l D x b z)
    {i k j} (mi : i ∈ I) (mk : k ∈ I) (mj : j ∈ J) (ne : i ≠ 0)
    (eq : b j = x i + x k) : level I l i + level I l k - D j ≤ l i := by
  obtain ⟨a,ma,lt,_,p⟩ := predecessor s.data mi ne
  by_contra! h
  have le := s.pair a ma k mk j mj (by linarith)
  linarith [s.ord a ma i mi lt]

lemma Certificate.edge (c : Certificate I J l D x b z α η γ)
    (s : Witness I J l D x b z) {i k} (mi : i ∈ I) (mk : k ∈ I) :
    surplus I J l D γ i k ≤ (if i = 0 then l k else min (l i) (l k)) * weights J γ i k := by
  unfold weights surplus
  rw [mul_sum]
  apply sum_le_sum
  intro j mj
  rcases (c.hg i mi k mk j mj).eq_or_lt with h|h
  · simp [←h]
  obtain ⟨ne,_,e⟩ := c.bind i mi k mk j mj h
  have right := s.last mk mi mj ne (e.trans (add_comm ..))
  rw [add_comm (level I l k)] at right
  rw [mul_comm (γ i k j)]
  apply mul_le_mul_of_nonneg_right _ h.le
  split
  · exact right
  · exact le_min (s.last mi mk mj (by assumption) e) right

lemma graphAt (S : Finset ℕ) (d a : Row) (w : Matrix)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hw : ∀ i ∈ S, ∀ k ∈ S, 0 ≤ w i k)
    (deg : ∀ i ∈ S, d i = a i + (∑ k ∈ S, w i k) + ∑ k ∈ S, w k i) :
    (∑ i ∈ S, ∑ k ∈ S, (2 * min (d i) (d k) * w i k - w i k ^ 2)) +
      (∑ i ∈ S, (2*d i*a i - d i ^ 2 - a i ^ 2)) ≤ (∑ i ∈ S, a i)^2 := by
  have E := UniformSums.weighted_graph (fun i : ↥S => d i) (fun i => a i) (fun i k => w i k)
    (fun i => ha i i.property) (fun i k => hw i i.property k k.property)
  have h : ∀ i : ↥S, d i = a i + (∑ k : ↥S, w i k) + ∑ k : ↥S, w k i := by
    intro i
    simpa only [univ_eq_attach,sum_attach S (w i),sum_attach S (fun k => w k i)] using deg i i.property
  let f : Matrix := fun i k => 2 * min (d i) (d k) * w i k - w i k ^ 2
  have pair : (∑ i : ↥S, ∑ k : ↥S, f i k) = ∑ i ∈ S, ∑ k ∈ S, f i k := by
    simp only [univ_eq_attach]
    rw [←sum_attach S (fun i => ∑ k ∈ S, f i k)]
    exact sum_congr rfl fun i _ => sum_attach S (f i)
  have e := E h
  rw [pair, univ_eq_attach, sum_attach S (fun i => 2*d i*a i - d i ^ 2 - a i ^ 2),
    sum_attach S a] at e
  exact e

lemma Certificate.sides (c : Certificate I J l D x b z α η γ)
    (d : Data I l) (i) (mi : i ∈ I) :
    degree I (weights J γ) i = weights J γ 0 i +
      (∑ k ∈ I.erase 0, weights J γ i k) + ∑ k ∈ I.erase 0, weights J γ k i := by
  unfold degree rows cols
  rw [←add_sum_erase I _ d.start, ←add_sum_erase I (fun k => weights J γ k i) d.start,
    c.toZero d.start mi]
  ring

lemma Certificate.netUpper (c : Certificate I J l D x b z α η γ)
    (s : Witness I J l D x b z) :
    net I J l D γ ≤ degree I (weights J γ) 0 ^ 2 + ∑ i ∈ I.erase 0, l i ^ 2 := by
  let W := weights J γ
  let K := I.erase 0
  have mem : ∀ {i}, i ∈ K → i ∈ I := fun m => (mem_erase.mp m).2
  have ne : ∀ {i}, i ∈ K → i ≠ 0 := fun m => (mem_erase.mp m).1
  have graph := graphAt K l (W 0) W (fun _ m => c.pos s.data.start (mem m))
    (fun _ m _ n => c.pos (mem m) (mem n))
    (fun i m => (c.vertex (mem m) (ne m)).symm.trans (c.sides s.data i (mem m)))
  have root : degree I W 0 = ∑ k ∈ K, W 0 k := by
    rw [c.sides s.data 0 s.data.start,c.toZero s.data.start s.data.start,zero_add]
    rw [sum_eq_zero (s:=I.erase 0) (f:=fun k => weights J γ k 0)
      (fun _ m => c.toZero s.data.start (mem m)),add_zero]
  let term : Matrix := fun i k => 2*surplus I J l D γ i k - W i k ^ 2
  have rest (i) (mi : i ∈ I) :
      (∑ k ∈ I, term i k) ≤ ∑ k ∈ K, term i k := by
    have e := c.edge s mi s.data.start
    rw [c.toZero s.data.start mi,mul_zero] at e
    rw [←add_sum_erase I _ s.data.start]
    apply add_le_of_nonpos_left
    unfold term W
    rw [c.toZero s.data.start mi]
    linarith
  have head : (∑ k ∈ K, term 0 k) ≤ ∑ k ∈ K, (2*l k*W 0 k - W 0 k ^ 2) := by
    apply sum_le_sum
    intro k mk
    have e := c.edge s s.data.start (mem mk)
    rw [if_pos rfl] at e
    unfold term W
    linarith
  have body : (∑ i ∈ K, ∑ k ∈ K, term i k) ≤
      ∑ i ∈ K, ∑ k ∈ K, (2 * min (l i) (l k) * W i k - W i k ^ 2) := by
    apply sum_le_sum
    intro i mi
    apply sum_le_sum
    intro k mk
    have e := c.edge s (mem mi) (mem mk)
    rw [if_neg (ne mi)] at e
    unfold term W
    linarith
  refine (sum_le_sum rest).trans ?_
  rw [←add_sum_erase I _ s.data.start, root]
  simp only [sum_sub_distrib] at head graph body
  change (∑ k ∈ K, term 0 k) + (∑ i ∈ K, ∑ k ∈ K, term i k) ≤
    (∑ k ∈ K, W 0 k) ^ 2 + ∑ i ∈ K, l i ^ 2
  linarith only [head,graph,body]

theorem Witness.impossible (s : Witness I J l D x b z) : False := by
  obtain ⟨α,η,γ,c⟩ := s.cert
  have pos := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) (c.strict s)) s.win
  linarith only [c.upper s,c.levelCost s,c.netUpper s,pos]

theorem safe (I J : Finset ℕ) : Safe I J := by
  suffices ∀ n : ℕ, ∀ U V : Finset ℕ, U.card + V.card = n → Safe U V from
    this _ I J rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U V size l D x b z d t
    by_contra! win
    obtain ⟨u,v,w,f,g,e⟩ := maximize d t win
    have small : Smaller U V := by
      intro A B lt
      rw [size] at lt
      exact ih _ lt A B rfl
    exact Witness.impossible (I:=U) (J:=V) (l:=l) (D:=D) (x:=u) (b:=v) (z:=w)
      ⟨d,f,small,g,e⟩

/-- Finite ordered thresholds. Strict pair tests suffice and the cumulative weight at
zero may have either sign. Empty bins and repeated input positions are permitted. -/
theorem threshold_bound (d : Data I l) (h : Fits I J l D x b z) :
    (∑ i ∈ I, l i * (1 - x i)) ≤ ∑ j ∈ J, D j * z j :=
  sub_nonpos.mp (safe I J l D x b z d h)

end Duality

/-! ## Integrated tails and the joint inequalities of Chaudhary and Khandelwal -/

section Steps

open Finset
open Filter Topology

variable {x : Row}
variable {G H : ℝ → ℝ}

/-- G(t) = P(S ≥ 2-t), H(t) = E[(S-2+t)₊]. -/
structure Law (G H : ℝ → ℝ) : Prop where
  start : G 0 = 0
  stop : G 2 = 1
  base : H 0 = 0
  mono : Monotone G
  speed : ∀ a b, a ≤ b → G b - G a ≤ 2*(b-a)
  tangent : ∀ a b, H a + (b-a)*G a ≤ H b
  cap : ∀ t, 0 ≤ t → t ≤ 2 → H t ≤ t^2/4

def defect (G H : ℝ → ℝ) (a b : ℝ) :=
  H a + (b-a)*G a + (G b-G a)^2/4 - H b

lemma Law.cut (p : Law G H) {a m b : ℝ} (am : a ≤ m) (mb : m ≤ b) :
    defect G H a b ≤ defect G H a m + defect G H m b := by
  have prod := mul_le_mul_of_nonneg_right (p.speed m b mb) (sub_nonneg.mpr (p.mono am))
  unfold defect
  linarith only [prod]

lemma Law.dyadic (p : Law G H) (n : ℕ) {a b : ℝ} (ab : a ≤ b) :
    defect G H a b ≤ (1/2:ℝ)^n * (b-a)^2 := by
  induction n generalizing a b with
  | zero =>
    rw [pow_zero,one_mul]
    have s := p.speed a b ab
    have e := mul_self_le_mul_self (sub_nonneg.mpr (p.mono ab)) s
    unfold defect
    linarith only [p.tangent a b,e]
  | succ n ih =>
    have u : a ≤ (a+b)/2 := by linarith
    have v : (a+b)/2 ≤ b := by linarith
    refine (p.cut u v).trans ((add_le_add (ih u) (ih v)).trans ?_)
    rw [pow_succ]
    exact le_of_eq (by ring)

/-- Strong bound on each increment. The proof uses bisection and needs
no interchange of integrals. -/
lemma Law.strong (p : Law G H) {a b : ℝ} (ab : a ≤ b) :
    H a + (b-a)*G a + (G b-G a)^2/4 ≤ H b := by
  by_contra! h
  have bad : 0 < defect G H a b := sub_pos.mpr h
  rcases ab.eq_or_lt with rfl|lt
  · simp [defect] at bad
  have pos := pow_pos (sub_pos.mpr lt) 2
  obtain ⟨n,e⟩ := exists_pow_lt_of_lt_one (div_pos bad pos) (by norm_num : (1/2:ℝ) < 1)
  exact (not_lt.mpr (p.dyadic n ab)) ((lt_div_iff₀ pos).mp e)

def line (G H : ℝ → ℝ) (t a : ℝ) :=
  H (min a t) + (t - min a t)*G (min a t)

lemma Law.lineGain (p : Law G H) (t : ℝ) {a b z : ℝ} (ab : a ≤ b)
    (mass : z = (G b - G a)/2) :
    2*t*z - z*(2*b-z) ≤ line G H t b - line G H t a := by
  subst z
  unfold line
  rcases le_total b t with bt|tb
  · rw [min_eq_left bt,min_eq_left (ab.trans bt)]
    linarith only [p.strong ab]
  rw [min_eq_right tb]
  rcases le_total a t with at'|ta
  · rw [min_eq_left at']
    linarith only [p.strong ab,p.tangent b t]
  rw [min_eq_right ta]
  have e := p.speed a b ab
  have f : G b - G a ≤ 4*(b-t) := by linarith
  linarith only [mul_le_mul_of_nonneg_left f (sub_nonneg.mpr (p.mono ab))]

lemma Law.lineMono (p : Law G H) (t : ℝ) : Monotone (line G H t) := by
  intro a b h
  have e := min_le_min_right t h
  unfold line
  linarith only [p.tangent (min a t) (min b t),
    mul_nonneg (sub_nonneg.mpr (min_le_right b t)) (sub_nonneg.mpr (p.mono e))]

variable {n r : ℕ} {y : Row}

structure Knots (n : ℕ) (y : Row) : Prop where
  start : y 0 = 0
  stop : y (n+1) = 2
  mono : ∀ i j, i ≤ j → j ≤ n+1 → y i ≤ y j

def lengths (G : ℝ → ℝ) (y : Row) (j : ℕ) := (G (y (j+1)) - G (y j))/2

lemma Knots.nonneg (k : Knots n y) (p : Law G H) {j} (m : j ∈ range (n+1)) :
    0 ≤ lengths G y j :=
  div_nonneg (sub_nonneg.mpr (p.mono (k.mono _ _ (by omega)
    (Nat.succ_le_of_lt (mem_range.mp m))))) (by norm_num)

lemma Knots.space (k : Knots n y) (p : Law G H) {j} (m : j ∈ range (n+1)) :
    y j + lengths G y j ≤ y (j+1) := by
  unfold lengths
  linarith only [p.speed _ _ (k.mono j (j+1) (by omega) (Nat.succ_le_of_lt (mem_range.mp m)))]

lemma Knots.unit (k : Knots n y) (p : Law G H) : mass (range (n+1)) (lengths G y) = 1 := by
  unfold mass lengths
  simp only [div_eq_mul_inv,←sum_mul]
  rw [sum_range_sub (fun j => G (y j)),k.start,k.stop,p.start,p.stop]
  norm_num

lemma Knots.moments (k : Knots n y) (p : Law G H) {A} (ma : A ⊆ range (n+1)) :
    (mass A (lengths G y))^2 ≤ moment A (fun j => y (j+1)) (lengths G y) := by
  let M := mass A (lengths G y)
  have nn : 0 ≤ M := mul_nonneg (by norm_num) (sum_nonneg fun _ m => k.nonneg p (ma m))
  have ml : M ≤ 1 := by
    refine le_trans ?_ (k.unit p).le
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ma
      (fun _ m _ => k.nonneg p m)) (by norm_num)
  let t := 2*M
  have t0 : 0 ≤ t := by unfold t; linarith
  have t2 : t ≤ 2 := by unfold t; linarith
  have bound : t*M - moment A (fun j => y (j+1)) (lengths G y) ≤ H t := by
    let f := fun j => line G H t (y j)
    calc
      _ = ∑ j ∈ A, (2*t*lengths G y j - lengths G y j*(2*y (j+1)-lengths G y j)) := by
        unfold M mass moment
        rw [sum_sub_distrib,←mul_sum]
        ring
      _ ≤ ∑ j ∈ A, (f (j+1)-f j) := by
        apply sum_le_sum
        intro j mj
        exact p.lineGain t (k.mono j (j+1) (by omega) (mem_range.mp (ma mj))) rfl
      _ ≤ ∑ j ∈ range (n+1), (f (j+1)-f j) := by
        apply sum_le_sum_of_subset_of_nonneg ma
        intro j mj _
        exact sub_nonneg.mpr ((p.lineMono t) (k.mono j (j+1) (by omega) (mem_range.mp mj)))
      _ = H t := by
        rw [sum_range_sub]
        simp [f,k.start,k.stop,line,min_eq_right t2,min_eq_left t0,p.base,p.start]
  change M^2 ≤ _
  have g := bound.trans (p.cap t t0 t2)
  unfold t at g
  linarith only [g]

def stepWeight (i : ℕ) : ℝ := if i = 0 then 0 else 1

lemma stepData (r : ℕ) : Data (range (r+1)) stepWeight :=
  ⟨by simp,fun i _ ne => by simp [stepWeight,ne]⟩

lemma countSteps {i} (m : i ∈ range (r+1)) : level (range (r+1)) stepWeight i = i := by
  calc
    _ = ∑ j ∈ range (i+1), stepWeight j := by
      unfold level
      have u : i < r+1 := mem_range.mp m
      rw [← sum_subset (range_mono (Nat.succ_le_of_lt u))
        (f:=fun k => if k ≤ i then stepWeight k else 0)
        (fun j _ hn => if_neg (by simp at hn; omega))]
      exact sum_congr rfl fun j mj => if_pos (Nat.le_of_lt_succ (mem_range.mp mj))
    _ = _ := by simp [sum_range_succ',stepWeight]

lemma summation (f : Row) (n : ℕ) :
    2*(∑ j ∈ range (n+1), (j:ℝ) * ((f (j+1)-f j)/2)) =
      (n:ℝ)*f (n+1) - ∑ j ∈ range n, f (j+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, sum_range_succ (fun j => f (j+1))]
    push_cast
    ring

structure Test (r : ℕ) (x : Row) : Prop where
  start : x 0 = 0
  mono : ∀ i j, i ≤ j → j ≤ r → x i ≤ x j
  stop : x r ≤ 1

lemma Law.pack (p : Law G H) (h : Test r x) (k : Knots n y) (enough : r+r ≤ n)
    (join : ∀ i ≤ r, ∀ j ≤ r, y (i+j) ≤ x i + x j) :
    Fits (range (r+1)) (range (n+1)) stepWeight (fun j => j) x
      (fun j => y (j+1)) (lengths G y) := by
  refine ⟨h.start,?_,?_,?_,?_,k.unit p,fun _ ma => k.moments p ma,?_⟩
  · intro i mi
    have le := Nat.le_of_lt_succ (mem_range.mp mi)
    exact ⟨h.start ▸ h.mono 0 i (Nat.zero_le i) le, (h.mono i r le le_rfl).trans h.stop⟩
  · exact fun i _ j mj lt => h.mono _ _ lt.le (Nat.le_of_lt_succ (mem_range.mp mj))
  · intro j mj
    have bound := mem_range.mp mj
    have low := k.mono 0 j (Nat.zero_le j) bound.le
    have high := k.mono (j+1) (n+1) bound le_rfl
    rw [k.start] at low
    rw [k.stop] at high
    exact ⟨k.nonneg p mj,by linarith only [k.space p mj,low],high⟩
  · intro i mi j mj lt
    have e := k.mono (i+1) j lt (mem_range.mp mj).le
    linarith only [k.space p mj,e]
  · intro i mi j mj q mq less _ _
    rw [countSteps mi,countSteps mj,←Nat.cast_add] at less
    have lt : q < i+j := by exact_mod_cast less
    have li := Nat.le_of_lt_succ (mem_range.mp mi)
    have lj := Nat.le_of_lt_succ (mem_range.mp mj)
    exact (k.mono (q+1) (i+j) lt (by omega)).trans (join i li j lj)

lemma Law.window (p : Law G H) (h : Test r x) (k : Knots (2*r) y)
    (join : ∀ i ≤ r, ∀ j ≤ r, y (i+j) ≤ x i + x j) :
    (∑ j ∈ range (2*r), G (y (j+1))) ≤ 2 * ∑ i ∈ range r, x (i+1) := by
  have E := threshold_bound (stepData r) (p.pack h k (by omega) join)
  have f := summation (fun j => G (y j)) (2*r)
  rw [k.stop,p.stop,mul_one] at f
  change 2*(∑ j ∈ range (2*r+1), (j:ℝ)*lengths G y j) = _ at f
  rw [sum_range_succ'] at E
  simp [stepWeight,sum_sub_distrib] at E
  push_cast at f
  linarith only [E,f]

/-- Zero-based form of the input and output thresholds in (4.1).
The last input at index r is the extra 1. The last output at index
2r is 2. Neither contributes a term to the corresponding sum. -/
structure Envelope (r : ℕ) (u v : Row) : Prop where
  start : 0 ≤ u 0
  stop : u r = 1
  sorted : ∀ i j, i ≤ j → j ≤ r → u i ≤ u j
  upper : ∀ i ≤ r, ∀ j ≤ r, u i + u j ≤ v (i+j)
  sharp : ∀ q ≤ 2*r, ∃ i ≤ r, ∃ j ≤ r, i+j = q ∧ v q = u i + u j

variable {u v : Row}

lemma Envelope.mono (e : Envelope r u v) (i j : ℕ) (le : i ≤ j) (hi : j ≤ 2*r) :
    v i ≤ v j := by
  obtain ⟨a,ma,b,mb,s,t⟩ := e.sharp i (le.trans hi)
  let c := min r (j-b)
  have ac : a ≤ c := le_min ma (by omega)
  have cr : c ≤ r := min_le_left ..
  have bc : b ≤ j-c := by unfold c; omega
  have br : j-c ≤ r := by unfold c; omega
  have f := e.upper c cr (j-c) br
  rw [show c+(j-c) = j by omega] at f
  rw [t]
  exact (add_le_add (e.sorted a c ac cr) (e.sorted b _ bc br)).trans f

lemma Envelope.endval (e : Envelope r u v) : v (2*r) = 2 := by
  obtain ⟨a,ma,b,mb,s,t⟩ := e.sharp (2*r) le_rfl
  rw [t,show a = r by omega,show b = r by omega,e.stop]
  norm_num

def reflectOut (r : ℕ) (v : Row) (i : ℕ) := if i ≤ 2*r then 2-v (2*r-i) else 2

lemma Envelope.knots (e : Envelope r u v) : Knots (2*r) (reflectOut r v) := by
  refine ⟨by simp [reflectOut,e.endval],by simp [reflectOut],?_⟩
  intro i j ij hj
  unfold reflectOut
  by_cases le : j ≤ 2*r
  · rw [if_pos le,if_pos (ij.trans le)]
    exact sub_le_sub_left (e.mono _ _ (by omega) (by omega)) _
  rw [if_neg le]
  split
  · have g := e.upper 0 (Nat.zero_le r) 0 (Nat.zero_le r)
    have h := e.mono 0 (2*r-i) (Nat.zero_le _) (by omega)
    simp only [zero_add] at g
    linarith only [e.start,h,g]
  · exact le_rfl

/-- The joint tail test for any number of steps, with repetitions. -/
theorem Law.tail (p : Law G H) (e : Envelope r u v) :
    (∑ j ∈ range (2*r), G (2 - v j)) ≤ 2 * ∑ i ∈ range r, (1-u i) := by
  let f : Row := fun i => 1-u (r-i)
  have test : Test r f := by
    refine ⟨by simp [f,e.stop],?_,?_⟩
    · intro i j ij _
      exact sub_le_sub_left (e.sorted (r-j) (r-i) (by omega) (by omega)) _
    · simp [f,e.start]
  have join : ∀ i ≤ r, ∀ j ≤ r, reflectOut r v (i+j) ≤ f i + f j := by
    intro i mi j mj
    have le := e.upper (r-i) (by omega) (r-j) (by omega)
    rw [show r-i+(r-j) = 2*r-(i+j) by omega] at le
    unfold f reflectOut
    rw [if_pos (by omega)]
    linarith only [le]
  have h := p.window test e.knots join
  rw [←sum_range_reflect (fun j => G (2-v j)),←sum_range_reflect (fun i => 1-u i)]
  have left : (∑ j ∈ range (2*r), G (2-v (2*r-1-j))) =
      ∑ j ∈ range (2*r), G (reflectOut r v (j+1)) := by
    apply sum_congr rfl
    intro i mi
    unfold reflectOut
    rw [if_pos (Nat.succ_le_of_lt (mem_range.mp mi)),show 2*r-1-i = 2*r-(i+1) by omega]
  have right : (∑ i ∈ range r, (1-u (r-1-i))) = ∑ i ∈ range r, f (i+1) := by
    apply sum_congr rfl
    intro i _
    unfold f
    rw [show r-1-i = r-(i+1) by omega]
  rwa [left,right]

end Steps

/-! ## Weighted thresholds for arbitrary grid costs -/

section Mesh

open Finset
open Filter Topology

variable {G H : ℝ → ℝ}
variable {n : ℕ}
variable {K : ℝ} {u q : Row}

def node (n i : ℕ) : ℝ := (i:ℝ)/n
def dropAt (u : Row) (i : ℕ) := u (i-1) - u i

lemma nodeMono (n : ℕ) : Monotone (node n) :=
  fun _ _ h => div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

lemma nodeSum (n i j : ℕ) : node n (i+j) = node n i + node n j := by
  simp [node,add_div]

lemma headNode (n : ℕ) : node n 0 = 0 := by simp [node]

lemma lastNode (hn : 0 < n) : node n n = 1 :=
  div_self (by exact_mod_cast hn.ne')

lemma gridKnots (hn : 0 < n) : Knots (2*n-1) (node n) := by
  refine ⟨headNode n,?_,fun _ _ h _ => nodeMono _ h⟩
  rw [show 2*n-1+1 = n+n by omega,nodeSum,lastNode hn]
  norm_num

lemma dropLevel {i : ℕ} (m : i ∈ range (n+1)) :
    level (range (n+1)) (dropAt u) i = u 0 - u i := by
  calc
    _ = ∑ j ∈ range (i+1), dropAt u j := by
      unfold level
      have e : i < n+1 := mem_range.mp m
      rw [← sum_subset (range_mono (Nat.succ_le_of_lt e))
        (f:=fun k => if k ≤ i then dropAt u k else 0)
        (fun j _ hn => if_neg (by simp at hn; omega))]
      exact sum_congr rfl fun _ mj => if_pos (Nat.le_of_lt_succ (mem_range.mp mj))
    _ = _ := by simpa [sum_range_succ',dropAt] using sum_range_sub' u i

lemma telescope (u : Row) (hn : 0 < n) :
    (∑ i ∈ range (n+1), dropAt u i * (1-node n i)) =
      u 0 - (∑ i ∈ range n, u i)/n := by
  let f : Row := fun i => u i * (1-node n i)
  have e (i : ℕ) : dropAt u (i+1) * (1-node n (i+1)) =
      f i - f (i+1) - u i*(1/n) := by
    simp only [f,dropAt,Nat.add_sub_cancel,node]
    push_cast
    ring
  rw [sum_range_succ', show dropAt u 0 = 0 by simp [dropAt],zero_mul,add_zero]
  simp_rw [e]
  rw [sum_sub_distrib,sum_range_sub',←sum_mul]
  simp only [f,lastNode hn,headNode]
  ring

lemma ordinalCost (n : ℕ) :
    2*(∑ i ∈ range n, (i:ℝ)) = (n:ℝ)*(n-1:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    linarith only [ih]

def tilt (u : Row) (K : ℝ) (i : ℕ) := u i - K*i

def target (u q : Row) (K : ℝ) (j : ℕ) := 2*u 0 - q j + K*j

structure GridTest (n : ℕ) (u q : Row) (K : ℝ) : Prop where
  positive : 0 < K
  small : ∀ i < n, u (i+1) < u i + K
  costs : ∀ i ≤ n, ∀ k ≤ n, q (i+k) ≤ u i + u k

lemma GridTest.less (h : GridTest n u q K) {i j} (ij : i ≤ j) (jn : j ≤ n) :
    tilt u K j ≤ tilt u K i := by
  induction j,ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    refine le_trans ?_ (ih (by omega))
    unfold tilt
    push_cast
    linarith only [h.small j jn]

lemma GridTest.data (h : GridTest n u q K) : Data (range (n+1)) (dropAt (tilt u K)) := by
  refine ⟨by simp,?_⟩
  rintro (_|i) m ne
  · exact (ne rfl).elim
  have lt : i < n := by simp at m; omega
  unfold dropAt tilt
  simp only [Nat.succ_sub_one,Nat.cast_succ]
  linarith only [h.small i lt]

lemma GridTest.fits (h : GridTest n u q K) (hn : 0 < n) (p : Law G H) :
    Fits (range (n+1)) (range (2*n)) (dropAt (tilt u K)) (target u q K) (node n)
      (fun j => node n (j+1)) (lengths G (node n)) := by
  have e : 2*n - 1 + 1 = 2*n := by omega
  have k := gridKnots hn
  have unit := k.unit p
  have mom := fun (A : Finset ℕ) => @Knots.moments _ _ _ _ k p A
  rw [e] at unit mom
  refine ⟨headNode n,?_,fun i _ j _ lt => nodeMono _ lt.le,?_,?_,unit,mom,?_⟩
  · intro i mi
    have le := Nat.le_of_lt_succ (mem_range.mp mi)
    exact ⟨(headNode n).symm.le.trans (nodeMono _ (Nat.zero_le i)),
      (nodeMono _ le).trans (lastNode hn).le⟩
  · intro j mj
    rw [←e] at mj
    have low := nodeMono n (Nat.zero_le j)
    have high := k.mono (j+1) _ (mem_range.mp mj) le_rfl
    rw [headNode] at low
    rw [k.stop] at high
    exact ⟨k.nonneg p mj,by linarith only [k.space p mj,low],high⟩
  · intro i _ j mj lt
    rw [←e] at mj
    exact (add_le_add_right (nodeMono n (show i+1 ≤ j from lt)) _).trans (k.space p mj)
  · intro i mi k mk j mj active _ _
    rw [dropLevel mi,dropLevel mk] at active
    rw [←nodeSum]
    by_cases ok : j+1 ≤ i+k
    · exact nodeMono _ ok
    have li := Nat.le_of_lt_succ (mem_range.mp mi)
    have lk := Nat.le_of_lt_succ (mem_range.mp mk)
    have lj := mem_range.mp mj
    let a := min n (j-k)
    have ia : i ≤ a := by unfold a; omega
    have an : a ≤ n := min_le_left ..
    have kg : k ≤ j-a := by unfold a; omega
    have gn : j-a ≤ n := by unfold a; omega
    have c := h.costs a an (j-a) gn
    rw [show a+(j-a) = j by omega] at c
    have f := h.less ia an
    have g := h.less kg gn
    have co : (j:ℝ) = (a:ℝ) + ((j-a:ℕ):ℝ) := by exact_mod_cast (show j = a+(j-a) by omega)
    simp only [tilt,target,Nat.cast_zero,mul_zero,sub_zero] at active f g
    linarith only [c,f,g,active,congrArg (fun z => K*z) co]

lemma Law.gridMean (p : Law G H) (endpt : H 2 = 1) (hn : 0 < n) :
    2*(∑ j ∈ range (2*n), (j:ℝ)*lengths G (node n) j) ≤ n := by
  let f := fun j => G (node n j)
  have last : node n (2*n) = 2 := by rw [two_mul,nodeSum,lastNode hn]; norm_num
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have e : (n:ℝ) ≤ ∑ j ∈ range (2*n), f (j+1) := by
    have step (i : ℕ) :
        (n:ℝ) * (H (node n (i+1)) - H (node n i)) ≤ f (i+1) := by
      have g := p.tangent (node n (i+1)) (node n i)
      rw [nodeSum] at g
      have t := mul_le_mul_of_nonneg_left g hn'.le
      have unit : (n:ℝ)*node n 1 = 1 := by simp [node,hn'.ne']
      unfold f
      rw [nodeSum]
      linarith only [t,congrArg (fun z => z * G (node n i + node n 1)) unit]
    have s := sum_le_sum (s:=range (2*n)) fun i _ => step i
    rwa [←mul_sum,sum_range_sub (fun j => H (node n j)),last,headNode,p.base,
      endpt,sub_zero,mul_one] at s
  have g : 2*(∑ j ∈ range (2*n), (j:ℝ)*lengths G (node n) j) +
      (∑ j ∈ range (2*n), f (j+1)) = (2*n:ℝ)*f (2*n) := by
    have k (j : ℕ) : 2*((j:ℝ)*lengths G (node n) j)+f (j+1) =
        (↑(j+1:ℕ):ℝ)*f (j+1) - (j:ℝ)*f j := by
      unfold f lengths
      push_cast
      ring
    rw [mul_sum,←sum_add_distrib]
    simp_rw [k]
    rw [sum_range_sub (fun i => (i:ℝ)*f i)]
    push_cast
    ring
  rw [show f (2*n) = 1 by unfold f; rw [last,p.stop]] at g
  linarith only [e,g]

lemma tiltTotal (u : Row) (K : ℝ) (hn : 0 < n) :
    (∑ i ∈ range (n+1), dropAt (tilt u K) i * (1-node n i)) =
    u 0 - (∑ i ∈ range n, u i)/n + K*(n-1:ℝ)/2 := by
  rw [telescope _ hn]
  simp only [tilt,Nat.cast_zero,mul_zero,sub_zero,sum_sub_distrib,←mul_sum]
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  field_simp
  linarith only [congrArg (fun a => K*a) (ordinalCost n)]

lemma targetTotal (n : ℕ) (u q z : Row) (K : ℝ)
    (unit : mass (range (2*n)) z = 1) :
    (∑ j ∈ range (2*n), target u q K j * z j) =
      u 0 - (∑ j ∈ range (2*n), q j*z j) + K*(∑ j ∈ range (2*n), (j:ℝ)*z j) := by
  unfold mass at unit
  simp only [target,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,mul_assoc,←mul_sum]
  linarith only [congrArg (fun a => u 0 * a) unit]

/-- The error is one increment of the tilt, regardless of the mesh size. -/
theorem GridTest.bound (h : GridTest n u q K) (hn : 0 < n)
    (p : Law G H) (endpt : H 2 = 1) :
    (∑ j ∈ range (2*n), q j * (2*lengths G (node n) j)) ≤
      2*((∑ i ∈ range n, u i)/n) + K := by
  have fits := h.fits hn p
  have e := threshold_bound h.data fits
  rw [tiltTotal _ _ hn,targetTotal _ _ _ _ _ fits.total] at e
  have b := mul_le_mul_of_nonneg_left (p.gridMean endpt hn) h.positive.le
  simp_rw [mul_left_comm (q _) (2:ℝ),←mul_sum]
  linarith only [b,e]

end Mesh

/-! ## The probability hypotheses and their consequences -/

section Laws

open MeasureTheory Set
open scoped ENNReal

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {t : ℝ}

def tails (μ : Measure ℝ) (t : ℝ) := μ.real (Ici (2-t))
def cost (t s : ℝ) := max (s - (2-t)) 0
def calls (μ : Measure ℝ) (t : ℝ) := ∫ s, cost t s ∂μ

def BoundedDensity (μ : Measure ℝ) :=
  ∀ a b : ℝ, a ≤ b → μ.real (Icc a b) ≤ 2*(b-a)

def Supported (μ : Measure ℝ) := ∀ᵐ s ∂μ, s ∈ Icc (0:ℝ) 2

lemma tailsMono (μ : Measure ℝ) [IsProbabilityMeasure μ] : Monotone (tails μ) := by
  intro a b h
  exact measureReal_mono (Ici_subset_Ici.mpr (sub_le_sub_left h _))

lemma BoundedDensity.speed (d : BoundedDensity μ) (a b : ℝ) (h : a ≤ b) :
    tails μ b - tails μ a ≤ 2*(b-a) := by
  unfold tails
  rw [←measureReal_diff (Ici_subset_Ici.mpr (sub_le_sub_left h (2:ℝ))) measurableSet_Ici]
  have sub : Ici (2-b) \ Ici (2-a) ⊆ Icc (2-b) (2-a) := by
    intro x hx
    exact ⟨hx.1, le_of_not_ge hx.2⟩
  exact (measureReal_mono sub).trans
    ((d (2-b) (2-a) (by linarith)).trans (by linarith))

omit [IsProbabilityMeasure μ] in
lemma Supported.zero (h : Supported μ) (d : BoundedDensity μ) : tails μ 0 = 0 := by
  have e : μ.real (Ici 2) = μ.real (Icc 2 2) := by
    apply measureReal_congr
    filter_upwards [h] with x hx
    exact propext ⟨fun m => ⟨m,hx.2⟩,fun m => m.1⟩
  unfold tails
  rw [sub_zero,e]
  exact le_antisymm ((d 2 2 le_rfl).trans (by norm_num)) ENNReal.toReal_nonneg

lemma Supported.one (h : Supported μ) : tails μ 2 = 1 := by
  have e : μ.real (Ici 0) = μ.real Set.univ := by
    apply measureReal_congr
    filter_upwards [h] with x hx
    exact propext ⟨fun _ => Set.mem_univ x,fun _ => hx.1⟩
  rw [tails,sub_self,e]
  simp [Measure.real]

lemma Supported.intCost (h : Supported μ) (t : ℝ) : Integrable (cost t) μ := by
  have cont : Continuous (cost t) := (continuous_id.sub continuous_const).max continuous_const
  refine (integrable_const (max t 0)).mono' cont.aestronglyMeasurable ?_
  filter_upwards [h] with s hs
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ cost t s from le_max_right ..)]
  exact max_le_max (by linarith [hs.2]) le_rfl

omit [IsProbabilityMeasure μ] in
lemma Supported.base (h : Supported μ) : calls μ 0 = 0 := by
  have e : cost 0 =ᵐ[μ] (fun _ => 0) := by
    filter_upwards [h] with s hs
    exact max_eq_right (by linarith [hs.2])
  rw [calls,integral_congr_ae e,integral_zero]

lemma Supported.subgradient (h : Supported μ) (a b : ℝ) :
    calls μ a + (b-a)*tails μ a ≤ calls μ b := by
  let f : ℝ → ℝ := (Ici (2-a)).indicator 1
  have int : Integrable f μ := (integrable_const (1:ℝ)).indicator measurableSet_Ici
  have point (s : ℝ) : cost a s + (b-a)*f s ≤ cost b s := by
    dsimp [cost,f]
    by_cases m : s ∈ Ici (2-a)
    · rw [indicator_of_mem m,max_eq_left (sub_nonneg.mpr (mem_Ici.mp m))]
      simp only [Pi.one_apply,mul_one]
      exact le_trans (by linarith : s-(2-a)+(b-a) ≤ s-(2-b)) (le_max_left ..)
    rw [indicator_of_notMem m,max_eq_right (sub_nonpos.mpr (le_of_not_ge m)),mul_zero,add_zero]
    exact le_max_right ..
  have e := integral_mono ((h.intCost a).add (int.const_mul (b-a))) (h.intCost b) point
  simp only [Pi.add_apply] at e
  rw [integral_add (h.intCost a) (int.const_mul _),integral_const_mul,
    show (∫ s, f s ∂μ) = tails μ a from integral_indicator_one measurableSet_Ici] at e
  exact e

theorem callLaw (h : Supported μ) (d : BoundedDensity μ)
    (cap : ∀ t, 0 ≤ t → t ≤ 2 → calls μ t ≤ t^2/4) : Law (tails μ) (calls μ) :=
  ⟨h.zero d,h.one,h.base,tailsMono μ,d.speed,h.subgradient,cap⟩

/-- Domination in convex order by the uniform law on [0,2]. -/
def UniformOrder (μ : Measure ℝ) :=
  ∀ f : ℝ → ℝ, Continuous f → ConvexOn ℝ Set.univ f →
    (∫ s, f s ∂μ) ≤ (∫ s in (0:ℝ)..2, f s)/2

lemma uniformCost (lo : 0 ≤ t) (hi : t ≤ 2) :
    (∫ s in (0:ℝ)..2, cost t s)/2 = t^2/4 := by
  have ct : Continuous (cost t) := (continuous_id.sub continuous_const).max continuous_const
  have left : (∫ s in (0:ℝ)..(2-t), cost t s) = 0 := by
    refine (intervalIntegral.integral_congr (g:=fun _ => (0:ℝ)) ?_).trans
      intervalIntegral.integral_zero
    intro s hs
    rw [uIcc_of_le (sub_nonneg.mpr hi)] at hs
    exact max_eq_right (sub_nonpos.mpr hs.2)
  have right : (∫ s in (2-t)..2, cost t s) = ∫ s in (2-t)..2, (s-(2-t)) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (by linarith : 2-t ≤ 2)] at hs
    exact max_eq_left (sub_nonneg.mpr hs.1)
  rw [←intervalIntegral.integral_add_adjacent_intervals
        (ct.intervalIntegrable 0 (2-t)) (ct.intervalIntegrable (2-t) 2),left,right,
    intervalIntegral.integral_sub (f:=fun s => s) (g:=fun _ => 2-t)
      (continuous_id.intervalIntegrable ..)
      (continuous_const.intervalIntegrable ..),integral_id,intervalIntegral.integral_const,
    smul_eq_mul]
  ring

omit [IsProbabilityMeasure μ] in
lemma UniformOrder.bound (h : UniformOrder μ) (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 2) :
    calls μ t ≤ t^2/4 := by
  rw [←uniformCost lo hi]
  apply h (cost t) ((continuous_id.sub continuous_const).max continuous_const)
  exact ((convexOn_id convex_univ).sub (concaveOn_const (2-t) convex_univ)).sup
    (convexOn_const 0 convex_univ)

omit [IsProbabilityMeasure μ] in
lemma UniformOrder.mean (h : UniformOrder μ) : (∫ s, s ∂μ) = 1 := by
  have a := h (fun s => s) continuous_id (convexOn_id convex_univ)
  have b := h (fun s => -s) continuous_id.neg (concaveOn_id convex_univ).neg
  rw [integral_id] at a
  rw [integral_neg,intervalIntegral.integral_neg,integral_id] at b
  linarith only [a,b]

omit [IsProbabilityMeasure μ] in
lemma densityCap {g : ℝ → ℝ≥0∞} (law : μ = volume.withDensity g)
    (bound : ∀ᵐ s ∂volume, g s ≤ 2) : BoundedDensity μ := by
  intro a b ab
  have le : μ (Icc a b) ≤ 2 * volume (Icc a b) := by
    rw [law,withDensity_apply g measurableSet_Icc,←setLIntegral_const]
    exact lintegral_mono_ae (ae_restrict_of_ae bound)
  rw [Real.volume_Icc] at le
  have e := ENNReal.toReal_mono (by finiteness) le
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sub_nonneg.mpr ab)] at e
  simpa [Measure.real] using e

/-- All of (4.1), with the original upper-tail convention. -/
def JointTails (μ : Measure ℝ) :=
  (∫ s, s ∂μ) = 1 ∧ ∀ (r : ℕ) (u v : Row), Envelope r u v →
    (∑ j ∈ Finset.range (2*r), μ.real (Ici (v j))) ≤
      2 * ∑ i ∈ Finset.range r, (1-u i)

theorem tailCriterion (h : Supported μ) (d : BoundedDensity μ) (c : UniformOrder μ) :
    JointTails μ := by
  refine ⟨c.mean,?_⟩
  intro r u v e
  simpa only [tails,sub_sub_cancel] using (callLaw h d c.bound).tail e

theorem density_two (h : Supported μ) {g : ℝ → ℝ≥0∞} (law : μ = volume.withDensity g)
    (bound : ∀ᵐ s ∂volume, g s ≤ 2) (c : UniformOrder μ) :
    JointTails μ :=
  tailCriterion h (densityCap law bound) c

/-- Convex order against the uniform distribution on [0,2].
We only test continuous convex functions integrable under μ. -/
def BelowUniform (μ : Measure ℝ) :=
  Integrable (fun s => s) μ ∧ ∀ f : ℝ → ℝ, Continuous f → ConvexOn ℝ univ f →
    Integrable f μ → (∫ s, f s ∂μ) ≤ (∫ s in (0:ℝ)..2, f s)/2

def distanceToSegment (s : ℝ) := max (max (-s) (s-2)) 0

omit [IsProbabilityMeasure μ] in
lemma BelowUniform.support (h : BelowUniform μ) : Supported μ := by
  let f := distanceToSegment
  have cont : Continuous f :=
    (continuous_id.neg.max (continuous_id.sub continuous_const)).max continuous_const
  have co : ConvexOn ℝ univ f :=
    ((concaveOn_id convex_univ).neg.sup ((convexOn_id convex_univ).sub
      (concaveOn_const 2 convex_univ))).sup (convexOn_const 0 convex_univ)
  have nn : 0 ≤ f := fun _ => le_max_right ..
  have good : Integrable f μ := by
    refine h.1.abs.mono' cont.aestronglyMeasurable ?_
    filter_upwards with s
    rw [Real.norm_eq_abs,abs_of_nonneg (nn s)]
    exact max_le (max_le (neg_le_abs s)
      (by linarith [le_abs_self s] : s-2 ≤ |s|)) (abs_nonneg s)
  have zero : (∫ s in (0:ℝ)..2, f s) = 0 := by
    refine (intervalIntegral.integral_congr (g:=fun _ => (0:ℝ)) ?_).trans
      intervalIntegral.integral_zero
    intro s hs
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 2)] at hs
    exact max_eq_right (max_le (neg_nonpos.mpr hs.1) (sub_nonpos.mpr hs.2))
  have b := h.2 f cont co good
  rw [zero,zero_div] at b
  have ae := (integral_eq_zero_iff_of_nonneg nn good).mp (le_antisymm b (integral_nonneg nn))
  filter_upwards [ae] with s hs
  have l : -s ≤ f s := (le_max_left ..).trans (le_max_left ..)
  have r : s-2 ≤ f s := (le_max_right ..).trans (le_max_left ..)
  change f s = 0 at hs
  exact ⟨by linarith, by linarith⟩

lemma Supported.integrates (h : Supported μ) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f μ := by
  have e : IntegrableOn f (Icc 0 2) μ := hf.continuousOn.integrableOn_compact isCompact_Icc
  unfold IntegrableOn at e
  rwa [Measure.restrict_eq_self_of_ae_mem h] at e

lemma BelowUniform.compare (h : BelowUniform μ) : UniformOrder μ :=
  fun f hf hc => h.2 f hf hc (h.support.integrates hf)

end Laws

/-! ## A positive extension and the three projected laws -/

section Representation

open MeasureTheory Set
open scoped ENNReal
open CompactlySupported CompactlySupportedContinuousMap

variable {V E : Type} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup E] [Module ℝ E] [PartialOrder E] [IsOrderedAddMonoid E]

/-- Force a linear functional to give prescribed values on the range of T.
Working on the product avoids choosing representatives of that range. -/
theorem prescribe (T : V →ₗ[ℝ] E) (L : V →ₗ[ℝ] ℝ)
    (scale : ∀ a : ℝ, 0 < a → ∀ e : E, 0 ≤ e → 0 ≤ a • e)
    (pos : ∀ v, 0 ≤ T v → 0 ≤ L v)
    (cover : ∀ e : E, ∃ v, 0 ≤ e + T v) :
    ∃ F : E →ₚ[ℝ] ℝ, ∀ v, F (T v) = L v := by
  let R : E × V →ₗ[ℝ] E := LinearMap.fst ℝ E V + T.comp (LinearMap.snd ℝ E V)
  let C : ConvexCone ℝ (E × V) := {
    carrier := {x | 0 ≤ R x}
    smul_mem' := by
      intro c hc y hy
      change 0 ≤ R (c • y)
      rw [map_smul]
      exact scale c hc _ hy
    add_mem' := by
      intro x hx y hy
      change 0 ≤ R (x+y)
      rw [map_add]
      exact add_nonneg hx hy }
  let P := LinearMap.ker (LinearMap.fst ℝ E V)
  let f : (E × V) →ₗ.[ℝ] ℝ := ⟨P,L.comp ((LinearMap.snd ℝ E V).comp P.subtype)⟩
  have nonneg : ∀ x : f.domain, (x : E × V) ∈ C → 0 ≤ f x := by
    rintro ⟨⟨a,v⟩,m⟩ h
    have e : a = 0 := m
    change 0 ≤ a + T v at h
    rw [e,zero_add] at h
    exact pos v h
  have dense : ∀ y, ∃ x : f.domain, (x : E × V) + y ∈ C := by
    rintro ⟨a,v⟩
    obtain ⟨u,h⟩ := cover a
    refine ⟨⟨(0,u-v),show (0:E) = 0 from rfl⟩,?_⟩
    change 0 ≤ 0 + a + T (u-v+v)
    rwa [zero_add,sub_add_cancel]
  obtain ⟨g,agrees,nn⟩ := riesz_extension C f nonneg dense
  have positive : ∀ e, 0 ≤ e → 0 ≤ g (e,0) := by
    intro e he
    apply nn
    change 0 ≤ e + T 0
    rwa [map_zero,add_zero]
  let F := PositiveLinearMap.mk₀ (g.comp (LinearMap.inl ℝ E V)) positive
  refine ⟨F,?_⟩
  intro v
  have right : g (0,v) = L v := agrees ⟨(0,v),show (0:E) = 0 from rfl⟩
  have le (x y : E × V) (eq : R x = R y) : g x ≤ g y := by
    have h : y-x ∈ C := by
      change 0 ≤ R (y-x)
      rw [map_sub,eq,sub_self]
    simpa [map_sub,sub_nonneg] using nn _ h
  have eq : R (T v,0) = R (0,v) := by
    change T v + T 0 = 0 + T v
    rw [map_zero,zero_add,add_zero]
  exact (le_antisymm (le _ _ eq) (le _ _ eq.symm)).trans right

variable {K : Type} [TopologicalSpace K] [T2Space K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

theorem represent (T : V →ₗ[ℝ] C_c(K, ℝ)) (L : V →ₗ[ℝ] ℝ)
    (pos : ∀ v, 0 ≤ T v → 0 ≤ L v)
    (unit : ∃ v, L v = 1 ∧ ∀ x : K, T v x = 1) :
    ∃ ν : Measure K, IsProbabilityMeasure ν ∧ ∀ v, (∫ x, T v x ∂ν) = L v := by
  obtain ⟨u,one,unit⟩ := unit
  have cover : ∀ e : C_c(K, ℝ), ∃ v, 0 ≤ e + T v := by
    intro e
    obtain ⟨a,bound⟩ := isCompact_univ.bddBelow_image e.continuous.continuousOn
    refine ⟨(-a) • u,?_⟩
    rw [map_smul]
    intro x
    change (0:ℝ) ≤ e x + -a * T u x
    rw [unit,mul_one]
    have z : a ≤ e x := bound ⟨x,Set.mem_univ _,rfl⟩
    linarith
  have scale : ∀ a : ℝ, 0 < a → ∀ e : C_c(K, ℝ), 0 ≤ e → 0 ≤ a • e := by
    intro a ha e he x
    change ∀ t : K, 0 ≤ e t at he
    exact mul_nonneg ha.le (he x)
  obtain ⟨F,g⟩ := prescribe T L scale pos cover
  let ν := RealRMK.rieszMeasure F
  have eq (v : V) : (∫ x, T v x ∂ν) = L v := (RealRMK.integral_rieszMeasure F _).trans (g v)
  refine ⟨ν,⟨?_⟩,eq⟩
  have h := eq u
  simp only [unit,one,integral_const,smul_eq_mul,mul_one,Measure.real] at h
  exact (ENNReal.toReal_eq_one_iff _).mp h

abbrev Probe := BoundedContinuousFunction ℝ ℝ
abbrev Triple := Probe × Probe × Probe
abbrev Square := (↥(Icc (0:ℝ) 1)) × (↥(Icc (0:ℝ) 1))

def jointCost : Triple →ₗ[ℝ] C_c(Square, ℝ) where
  toFun v := ⟨⟨fun p => v.1 p.1 + v.2.1 p.2 + v.2.2 (p.1.val+p.2.val),
    ((v.1.continuous.comp (continuous_subtype_val.comp continuous_fst)).add
      (v.2.1.continuous.comp (continuous_subtype_val.comp continuous_snd))).add
      (v.2.2.continuous.comp ((continuous_subtype_val.comp continuous_fst).add
        (continuous_subtype_val.comp continuous_snd)))⟩,HasCompactSupport.of_compactSpace _⟩
  map_add' v w := by
    ext p
    change v.1 p.1 + w.1 p.1 + (v.2.1 p.2 + w.2.1 p.2) +
      (v.2.2 (p.1.val+p.2.val) + w.2.2 (p.1.val+p.2.val)) =
      v.1 p.1 + v.2.1 p.2 + v.2.2 (p.1.val+p.2.val) +
      (w.1 p.1 + w.2.1 p.2 + w.2.2 (p.1.val+p.2.val))
    ring
  map_smul' c v := by
    ext p
    change c*v.1 p.1 + c*v.2.1 p.2 + c*v.2.2 (p.1.val+p.2.val) =
      c*(v.1 p.1 + v.2.1 p.2 + v.2.2 (p.1.val+p.2.val))
    ring

def average (μ : Measure ℝ) [IsFiniteMeasure μ] : Probe →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f x ∂μ
  map_add' f g := integral_add (f.integrable μ) (g.integrable μ)
  map_smul' c f := integral_const_mul c f

def budget (U μ : Measure ℝ) [IsFiniteMeasure U] [IsFiniteMeasure μ] : Triple →ₗ[ℝ] ℝ where
  toFun v := average U v.1 + average U v.2.1 + average μ v.2.2
  map_add' v w := by simp only [Prod.fst_add,Prod.snd_add,map_add]; ring
  map_smul' c v := by simp only [Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply,smul_eq_mul]; ring

def flat : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure flat := by
  constructor
  simp [flat,Real.volume_Icc]

def Attained (μ : Measure ℝ) :=
  ∃ π : Measure (ℝ × ℝ), IsProbabilityMeasure π ∧
    π.map Prod.fst = flat ∧ π.map Prod.snd = flat ∧ π.map (fun p => p.1+p.2) = μ

def payoffs (μ : Measure ℝ) :=
  ∀ f g q : Probe, (∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, 0 ≤ f a + g b + q (a+b)) →
    0 ≤ (∫ x, f x ∂flat) + (∫ x, g x ∂flat) + ∫ s, q s ∂μ

def includePair (z : Square) : ℝ × ℝ := (z.1,z.2)

lemma included : Measurable includePair :=
  ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)).measurable

theorem transport {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : payoffs μ) : Attained μ := by
  have pos (v : Triple) (hp : 0 ≤ jointCost v) : 0 ≤ budget flat μ v := by
    change ∀ p : Square, 0 ≤ jointCost v p at hp
    exact h v.1 v.2.1 v.2.2 (fun a ha b hb => hp (⟨a,ha⟩,⟨b,hb⟩))
  have unit : ∃ v, budget flat μ v = 1 ∧ ∀ x : Square, jointCost v x = 1 := by
    refine ⟨(BoundedContinuousFunction.const ℝ 1,0,0),?_,?_⟩
    · change (∫ _ : ℝ, (1:ℝ) ∂flat) + (∫ _ : ℝ, (0:ℝ) ∂flat) + (∫ _ : ℝ, (0:ℝ) ∂μ) = 1
      simp
    · intro x
      exact show (1:ℝ) + 0 + 0 = 1 by norm_num
  obtain ⟨ν,prob,eq⟩ := represent jointCost (budget flat μ) pos unit
  let π := ν.map includePair
  have prob' : IsProbabilityMeasure π := Measure.isProbabilityMeasure_map included.aemeasurable
  refine ⟨π,prob',?_,?_,?_⟩
  · apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    unfold π
    rw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable,
      integral_map (f:=fun p => f p.1) included.aemeasurable (f.continuous.comp continuous_fst).aestronglyMeasurable]
    have r := eq (f,0,0)
    change (∫ x, f x.1 + 0 + 0 ∂ν) = (∫ x, f x ∂flat) + (∫ _, (0:ℝ) ∂flat) + ∫ _, (0:ℝ) ∂μ at r
    simpa only [integral_zero,add_zero] using r
  · apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    unfold π
    rw [integral_map measurable_snd.aemeasurable f.continuous.aestronglyMeasurable,
      integral_map (f:=fun p => f p.2) included.aemeasurable (f.continuous.comp continuous_snd).aestronglyMeasurable]
    have r := eq (0,f,0)
    change (∫ x, 0 + f x.2 + 0 ∂ν) = (∫ _, (0:ℝ) ∂flat) + (∫ x, f x ∂flat) + ∫ _, (0:ℝ) ∂μ at r
    simpa only [integral_zero,zero_add,add_zero] using r
  · apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    unfold π
    rw [integral_map (measurable_fst.add measurable_snd).aemeasurable f.continuous.aestronglyMeasurable,
      integral_map (f:=fun p => f (p.1+p.2)) included.aemeasurable
        (f.continuous.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable]
    have r := eq (0,0,f)
    change (∫ x, 0 + 0 + f (x.1.val + x.2.val) ∂ν) =
      (∫ _, (0:ℝ) ∂flat) + (∫ _, (0:ℝ) ∂flat) + ∫ x, f x ∂μ at r
    simpa only [integral_zero,zero_add] using r

end Representation

/-! ## Uniform approximation of continuous test functions -/

section Limit

open MeasureTheory Set
open scoped ENNReal

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
variable {n m : ℕ} {B ε : ℝ} {f : Probe}

def sample (B : ℝ) (n i : ℕ) := B - node n i
def cell (B : ℝ) (n i : ℕ) := Ico (sample B n (i+1)) (sample B n i)
def gridValue (μ : Measure ℝ) (B : ℝ) (n m : ℕ) (f : Probe) :=
  ∑ i ∈ Finset.range m, f (sample B n i) * μ.real (cell B n i)

structure IntervalLaw (μ : Measure ℝ) (B : ℝ) : Prop where
  low : ∀ᵐ s ∂μ, s ∈ Ici (0:ℝ)
  high : μ (Ici B) = 0

lemma intervalFlat : IntervalLaw flat 1 := by
  constructor
  · have h : ∀ᵐ s ∂flat, s ∈ Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
    filter_upwards [h] with x hx
    exact hx.1
  · have e : Ici (1:ℝ) ∩ Icc 0 1 = {1} := by
      ext x
      simp only [mem_inter_iff,mem_Ici,mem_Icc,mem_singleton_iff]
      constructor
      · exact fun h => le_antisymm h.2.2 h.1
      · rintro rfl
        norm_num
    simp [flat,Measure.restrict_apply measurableSet_Ici,e]

lemma intervalSum (h : Supported μ) (d : BoundedDensity μ) : IntervalLaw μ 2 := by
  refine ⟨?_,(measureReal_eq_zero_iff (by finiteness)).mp ?_⟩
  · filter_upwards [h] with x hx
    exact hx.1
  · simpa only [tails,sub_zero] using h.zero d

lemma sampleAnti (B : ℝ) (n : ℕ) : Antitone (sample B n) :=
  fun _ _ h => sub_le_sub_left (nodeMono _ h) _

lemma sampleStep (B : ℝ) (n i : ℕ) : sample B n i - sample B n (i+1) = 1/(n:ℝ) := by
  simp [sample,node]
  ring

lemma sampleBounds (last : node n m = B) {i} (le : i ≤ m) : sample B n i ∈ Icc (0:ℝ) B := by
  have a := (nodeMono n) le
  have b := (nodeMono n) (Nat.zero_le i)
  rw [last] at a
  rw [headNode] at b
  exact ⟨sub_nonneg.mpr a,sub_le_self _ b⟩

lemma IntervalLaw.split (h : IntervalLaw μ B) (last : node n m = B) (f : Probe) :
    (∑ i ∈ Finset.range m, ∫ s in cell B n i, f s ∂μ) = ∫ s, f s ∂μ := by
  let F : Row := fun i => ∫ s in Ici (sample B n i), f s ∂μ
  have h0 : F 0 = 0 := by
    unfold F
    rw [show sample B n 0 = B by simp [sample,headNode]]
    exact setIntegral_measure_zero (f:=fun s => f s) h.high
  have hm : F m = ∫ s, f s ∂μ := by
    unfold F
    rw [show sample B n m = 0 by simp [sample,last],Measure.restrict_eq_self_of_ae_mem h.low]
  have step (i : ℕ) : (∫ s in cell B n i, f s ∂μ) = F (i+1) - F i := by
    have d : Disjoint (cell B n i) (Ici (sample B n i)) :=
      Set.disjoint_left.mpr fun _ e w => e.2.not_ge w
    have e := setIntegral_union d measurableSet_Ici (f.integrable μ).integrableOn
      (f.integrable μ).integrableOn
    unfold cell at e ⊢
    rw [Ico_union_Ici_eq_Ici (sampleAnti B n (Nat.le_succ i))] at e
    exact eq_sub_of_add_eq e.symm
  simp_rw [step]
  rw [Finset.sum_range_sub,h0,hm,sub_zero]

lemma IntervalLaw.mass (h : IntervalLaw μ B) (last : node n m = B) :
    (∑ i ∈ Finset.range m, μ.real (cell B n i)) = 1 := by
  have e := h.split last (BoundedContinuousFunction.const ℝ 1)
  simpa [setIntegral_const] using e

def Oscillation (n : ℕ) (B ε : ℝ) (f : Probe) :=
  ∀ a ∈ Icc (0:ℝ) B, ∀ b ∈ Icc (0:ℝ) B, |a-b| ≤ 1/n → |f a-f b| < ε

lemma Oscillation.cellBound (e : Oscillation n B ε f) (last : node n m = B)
    {i} (le : i < m) (x : ℝ) (hx : x ∈ cell B n i) :
    |f x - f (sample B n i)| < ε := by
  have lo := sampleBounds last (show i+1 ≤ m from le)
  have hi := sampleBounds last le.le
  refine e _ ⟨lo.1.trans hx.1,hx.2.le.trans hi.2⟩ _ hi ?_
  rw [abs_of_nonpos (sub_nonpos.mpr hx.2.le)]
  linarith only [hx.1,sampleStep B n i]

lemma IntervalLaw.approx (h : IntervalLaw μ B) (last : node n m = B)
    (e : Oscillation n B ε f) :
    gridValue μ B n m f - ε ≤ (∫ s, f s ∂μ) ∧ (∫ s, f s ∂μ) ≤ gridValue μ B n m f + ε := by
  have wt : (∑ i ∈ Finset.range m, ε * μ.real (cell B n i)) = ε := by
    rw [←Finset.mul_sum,h.mass last,mul_one]
  rw [←h.split last f]
  unfold gridValue
  constructor
  · conv_lhs => rhs; rw [←wt]
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i mi
    have c := setIntegral_mono_on (μ:=μ) (s:=cell B n i)
      (integrableOn_const (C:=f (sample B n i) - ε)) (f.integrable μ).integrableOn measurableSet_Ico
      (fun x hx => by linarith [(abs_lt.mp (e.cellBound last (Finset.mem_range.mp mi) x hx)).1])
    rw [setIntegral_const,smul_eq_mul] at c
    linarith only [c]
  · conv_rhs => rhs; rw [←wt]
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i mi
    have c := setIntegral_mono_on (μ:=μ) (s:=cell B n i)
      (f.integrable μ).integrableOn (integrableOn_const (C:=f (sample B n i) + ε)) measurableSet_Ico
      (fun x hx => by linarith [(abs_lt.mp (e.cellBound last (Finset.mem_range.mp mi) x hx)).2])
    rw [setIntegral_const,smul_eq_mul] at c
    linarith only [c]

variable {q : Probe}

def Compare (f q : Probe) := ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, q (a+b) ≤ f a + f b

lemma doubleLast (hn : 0 < n) : node n (2*n) = 2 := by
  rw [two_mul,nodeSum,lastNode hn]
  norm_num

lemma flatGrid (hn : 0 < n) (f : Probe) :
    gridValue flat 1 n n f = (∑ i ∈ Finset.range n, f (sample 1 n i))/n := by
  have mass {i} (m : i < n) : flat.real (cell 1 n i) = 1/n := by
    have low := sampleBounds (lastNode hn) (show i+1 ≤ n from m)
    have high := sampleBounds (lastNode hn) m.le
    have sub : cell 1 n i ⊆ Icc (0:ℝ) 1 := fun _ h => ⟨low.1.trans h.1,h.2.le.trans high.2⟩
    have e : flat.real (cell 1 n i) = volume.real (cell 1 n i) := by
      unfold flat Measure.real
      rw [Measure.restrict_apply (show MeasurableSet (cell 1 n i) from measurableSet_Ico),inter_eq_self_of_subset_left sub]
    rw [e,cell,Real.volume_real_Ico,sampleStep,max_eq_left (by positivity)]
  unfold gridValue
  rw [div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i mi
  rw [mass (Finset.mem_range.mp mi),one_div]

lemma sumGrid (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) (q : Probe) :
    gridValue μ 2 n (2*n) q =
      ∑ j ∈ Finset.range (2*n), q (sample 2 n j)*(2*lengths (tails μ) (node n) j) := by
  unfold gridValue
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (q (sample 2 n j) * ·)
  have e := measureReal_diff (μ:=μ) (Ici_subset_Ici.mpr (sampleAnti 2 n (Nat.le_succ j)))
    measurableSet_Ici
  rw [Ici_diff_Ici] at e
  unfold cell lengths tails
  rw [e]
  unfold sample
  ring

lemma Compare.test (h : Compare f q) (e : Oscillation n 1 ε f) (hn : 0 < n) (hp : 0 < ε) :
    GridTest n (fun i => f (sample 1 n i)) (fun j => q (sample 2 n j)) ε := by
  refine ⟨hp,?_,?_⟩
  · intro i mi
    have u := sampleBounds (lastNode hn) mi.le
    have v := sampleBounds (lastNode hn) (show i+1 ≤ n from mi)
    have d := sampleStep 1 n i
    have w : |sample 1 n i - sample 1 n (i+1)| ≤ 1/n := by
      rw [d,abs_of_nonneg (by positivity)]
    linarith only [(abs_lt.mp (e _ u _ v w)).1]
  · intro i mi j mj
    have r : sample 2 n (i+j) = sample 1 n i + sample 1 n j := by
      unfold sample
      rw [nodeSum]
      ring
    rw [r]
    exact h _ (sampleBounds (lastNode hn) mi) _ (sampleBounds (lastNode hn) mj)

omit [IsProbabilityMeasure μ] in
lemma Supported.calls_end (h : Supported μ) (mean : (∫ s, s ∂μ) = 1) :
    calls μ 2 = 1 := by
  have e : cost 2 =ᵐ[μ] (fun s => s) := by
    filter_upwards [h] with s hs
    simp [cost,max_eq_left hs.1]
  exact (integral_congr_ae e).trans mean

lemma fine (f q : Probe) (hp : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ Oscillation n 1 ε f ∧ Oscillation n 2 ε q := by
  obtain ⟨a,ha,fa⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (f.continuous.continuousOn : ContinuousOn _ (Icc (0:ℝ) 1))) ε hp
  obtain ⟨b,hb,qb⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (q.continuous.continuousOn : ContinuousOn _ (Icc (0:ℝ) 2))) ε hp
  obtain ⟨n,d⟩ := exists_nat_one_div_lt (lt_min ha hb)
  rw [←Nat.cast_succ] at d
  simp only [Real.dist_eq] at fa qb
  exact ⟨n+1,Nat.succ_pos _,fun x hx y hy m => fa x hx y hy (m.trans_lt (lt_min_iff.mp d).1),
    fun x hx y hy m => qb x hx y hy (m.trans_lt (lt_min_iff.mp d).2)⟩

theorem Compare.expected (r : Compare f q) (h : Supported μ) (d : BoundedDensity μ)
    (c : UniformOrder μ) : (∫ s, q s ∂μ) ≤ 2*(∫ x, f x ∂flat) := by
  by_contra! bad
  let ε := ((∫ s, q s ∂μ) - 2*(∫ x, f x ∂flat))/5
  have hp : 0 < ε := div_pos (sub_pos.mpr bad) (by norm_num)
  obtain ⟨n,hn,fa,qa⟩ := fine f q hp
  have bound := (r.test fa hn hp).bound hn (callLaw h d c.bound) (h.calls_end c.mean)
  have left := ((intervalSum h d).approx (doubleLast hn) qa).2
  have right := (intervalFlat.approx (lastNode hn) fa).1
  rw [sumGrid] at left
  rw [flatGrid hn] at right
  linarith only [left,right,bound,hp,show 5*ε = _ by
    exact mul_div_cancel₀ _ (by norm_num : (5:ℝ) ≠ 0)]

end Limit

/-! ## The coupling theorem and its converse -/

section Criterion

open MeasureTheory Set
open scoped ENNReal

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem positivePayoffs (h : Supported μ) (d : BoundedDensity μ) (c : UniformOrder μ) :
    payoffs μ := by
  intro f g q p
  let u := (1/2:ℝ) • (f + g)
  have cond : Compare u (-q) := by
    intro a ma b mb
    change -q (a+b) ≤ 1/2*(f a + g a) + 1/2*(f b + g b)
    have r := p b mb a ma
    rw [add_comm b a] at r
    linarith only [p a ma b mb,r]
  have e := cond.expected h d c
  change average μ (-q) ≤ 2 * average flat ((1/2:ℝ) • (f+g)) at e
  rw [map_neg,map_smul,map_add,smul_eq_mul] at e
  change 0 ≤ average flat f + average flat g + average μ q
  linarith only [e]

/-- At density at most two, domination by twice a standard uniform
is sufficient to realize the prescribed distribution as a sum. -/
theorem exists_coupling (h : Supported μ) (d : BoundedDensity μ) (c : UniformOrder μ) :
    Attained μ :=
  transport (positivePayoffs h d c)

theorem suffices_density_two (h : Supported μ) {g : ℝ → ℝ≥0∞}
    (law : μ = volume.withDensity g) (bound : ∀ᵐ s ∂volume, g s ≤ 2)
    (c : UniformOrder μ) :
    ∃ π : Measure (ℝ × ℝ), IsProbabilityMeasure π ∧
      π.map Prod.fst = volume.restrict (Icc 0 1) ∧ π.map Prod.snd = volume.restrict (Icc 0 1) ∧
      π.map (fun p => p.1+p.2) = μ :=
  exists_coupling h (densityCap law bound) c

variable {π : Measure (ℝ × ℝ)} {φ : (ℝ × ℝ) → ℝ} {f : ℝ → ℝ}

lemma uniformImage (c : Continuous f) (m : Measurable φ) (h : π.map φ = flat) :
    Integrable (fun p => f (2*φ p)) π ∧
    (∫ p, f (2*φ p) ∂π) = (∫ s in (0:ℝ)..2, f s)/2 := by
  let w := fun s : ℝ => f (2*s)
  have cw : Continuous w := c.comp (continuous_const.mul continuous_id)
  have int : Integrable w (π.map φ) := by
    rw [h]
    exact cw.continuousOn.integrableOn_compact isCompact_Icc
  refine ⟨int.comp_measurable m,?_⟩
  have e := integral_map (μ:=π) m.aemeasurable cw.aestronglyMeasurable
  rw [h,flat,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)] at e
  unfold w at e
  rw [intervalIntegral.integral_comp_mul_left f (by norm_num : (2:ℝ) ≠ 0),
    mul_zero,mul_one,smul_eq_mul] at e
  rw [←e]
  ring

lemma inSegment (m : Measurable φ) (h : π.map φ = flat) :
    ∀ᵐ p ∂π, φ p ∈ Icc (0:ℝ) 1 := by
  apply ae_of_ae_map m.aemeasurable (p:=fun s => s ∈ Icc (0:ℝ) 1)
  rw [h]
  exact ae_restrict_mem measurableSet_Icc

lemma Attained.below (a : Attained μ) : BelowUniform μ := by
  obtain ⟨π,prob,x,y,sum⟩ := a
  have m : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
  have s : Supported μ := by
    rw [←sum]
    apply (ae_map_iff m.aemeasurable measurableSet_Icc).mpr
    filter_upwards [inSegment measurable_fst x,inSegment measurable_snd y] with p h g
    exact ⟨add_nonneg h.1 g.1,by linarith [h.2,g.2]⟩
  refine ⟨s.integrates continuous_id,?_⟩
  intro f c co int
  obtain ⟨i,u⟩ := uniformImage c measurable_fst x
  obtain ⟨j,v⟩ := uniformImage c measurable_snd y
  have point (p : ℝ × ℝ) : f (p.1+p.2) ≤ 1/2*f (2*p.1) + 1/2*f (2*p.2) := by
    have e := co.2 (mem_univ (2*p.1)) (mem_univ (2*p.2)) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simp only [smul_eq_mul] at e
    rwa [show (1:ℝ)/2*(2*p.1)+1/2*(2*p.2) = p.1+p.2 by ring] at e
  rw [←sum,integral_map m.aemeasurable c.aestronglyMeasurable]
  rw [←sum] at int
  have b := integral_mono (int.comp_measurable m)
    ((i.const_mul (1/2)).add (j.const_mul (1/2))) point
  simp only [Pi.add_apply,Function.comp_apply] at b
  rw [integral_add (i.const_mul _) (j.const_mul _),integral_const_mul,integral_const_mul,u,v] at b
  linarith only [b]

/-- The probability grid argument uses the interval bound alone. -/
theorem interval_criterion (d : BoundedDensity μ) :
    Attained μ ↔ BelowUniform μ :=
  ⟨Attained.below,fun c => exists_coupling c.support d c.compare⟩

/-- Problem 5.1. No independence or prior support assumption. -/
theorem density_two_iff {g : ℝ → ℝ≥0∞}
    (law : μ = volume.withDensity g) (bound : ∀ᵐ s ∂volume, g s ≤ 2) :
    (∃ π : Measure (ℝ × ℝ), IsProbabilityMeasure π ∧
      π.map Prod.fst = volume.restrict (Icc 0 1) ∧ π.map Prod.snd = volume.restrict (Icc 0 1) ∧
      π.map (fun p => p.1+p.2) = μ) ↔
    (Integrable (fun s => s) μ ∧ ∀ f : ℝ → ℝ, Continuous f → ConvexOn ℝ univ f →
      Integrable f μ → (∫ s, f s ∂μ) ≤ (∫ s in (0:ℝ)..2, f s)/2) :=
  interval_criterion (densityCap law bound)

end Criterion

end Packing

end

#print axioms UniformSums.weighted_graph
#print axioms Packing.threshold_bound
#print axioms Packing.density_two
#print axioms Packing.density_two_iff
