/- GID: D5/S3/Topology/QuasiMetric/AgyingiGaba83
   generality: G
   mirror-B: D5/B/S3/Topology/QuasiMetric/AgyingiGaba83
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=none
   digest: Bounded Smyth completeness and iteration in q-hyperconvex spaces. -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Directed
import Mathlib.Order.ULift
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The unbounded analogue of Agyingi–Gaba, arXiv:2611.32417v2, Theorem 6.5. -/

noncomputable section

open Set

universe u v w

namespace D5.S3.Topology.QuasiMetric.AgyingiGaba83

/-- The order is the specialization order of the finite directed distance. -/
structure Space (X : Type u) [PartialOrder X] where
  d : X → X → ℝ
  nonneg : ∀ x y, 0 ≤ d x y
  triangle : ∀ x y z, d x z ≤ d x y + d y z
  zero_iff : ∀ x y, d x y = 0 ↔ x ≤ y
  hyperconvex : ∀ (S : Set (X × ℝ × ℝ)),
    (∀ p ∈ S, 0 ≤ p.2.1 ∧ 0 ≤ p.2.2) →
    (∀ p ∈ S, ∀ q ∈ S, d p.1 q.1 ≤ p.2.1 + q.2.2) →
    ∃ z, ∀ p ∈ S, d p.1 z ≤ p.2.1 ∧ d z p.1 ≤ p.2.2

namespace Space

variable {X : Type u} [PartialOrder X] (Q : Space X)

def Bounded (S : Set X) : Prop :=
  ∃ R : ℝ, ∀ x ∈ S, ∀ y ∈ S, Q.d x y ≤ R

def Nonexpansive (f : X → X) : Prop :=
  ∀ x y, Q.d (f x) (f y) ≤ Q.d x y

variable {I : Type v} [Preorder I]

def LeftKCauchy (x : I → X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a, ∀ i, a ≤ i → ∀ j, i ≤ j → Q.d (x i) (x j) < ε

def SymmConverges (x : I → X) (s : X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a, ∀ i, a ≤ i → Q.d (x i) s < ε ∧ Q.d s (x i) < ε

/-- The two tail inequalities express equality with the tail limsup, allowing
unbounded initial segments. -/
def YonedaLimit (x : I → X) (s : X) : Prop :=
  ∀ y ε, 0 < ε →
    (∃ a, ∀ i, a ≤ i → Q.d (x i) y ≤ Q.d s y + ε) ∧
    (∀ a, ∃ i, a ≤ i ∧ Q.d s y ≤ Q.d (x i) y + ε)

def SeqConvergence : Prop :=
  ∀ x : ℕ → X, Monotone x → Q.Bounded (range x) →
    ∃ s, IsLUB (range x) s ∧ Q.SymmConverges x s

def BoundedSmyth : Prop :=
  ∀ (I : Type v) [Preorder I] [Nonempty I] [IsDirectedOrder I] (x : I → X),
    Q.Bounded (range x) → Q.LeftKCauchy x → ∃ s, Q.SymmConverges x s

def DirectedConvergence : Prop :=
  ∀ S : Set X, S.Nonempty → DirectedOn (· ≤ ·) S → Q.Bounded S →
    ∃ s, IsLUB S s ∧ Q.SymmConverges (Subtype.val : S → X) s

def PreservesDirected : Prop :=
  ∀ f, Q.Nonexpansive f → ∀ S : Set X, S.Nonempty → DirectedOn (· ≤ ·) S →
    ∀ s, IsLUB S s → IsLUB (f '' S) (f s)

def PreservesSeq : Prop :=
  ∀ f, Q.Nonexpansive f → ∀ x : ℕ → X, Monotone x →
    ∀ s, IsLUB (range x) s → IsLUB (f '' range x) (f s)

def YonedaContinuous : Prop :=
  ∀ f, Q.Nonexpansive f →
    ∀ (I : Type v) [Preorder I] [Nonempty I] [IsDirectedOrder I] (x : I → X),
      Q.LeftKCauchy x → ∀ s, Q.YonedaLimit x s → Q.YonedaLimit (f ∘ x) (f s)

def BoundedYonedaContinuous : Prop :=
  ∀ f, Q.Nonexpansive f →
    ∀ (I : Type v) [Preorder I] [Nonempty I] [IsDirectedOrder I] (x : I → X),
      Q.Bounded (range x) → Q.LeftKCauchy x → ∀ s,
        Q.YonedaLimit x s → Q.YonedaLimit (f ∘ x) (f s)

private theorem diag (x : X) : Q.d x x = 0 := (Q.zero_iff x x).2 le_rfl

private theorem le_of_small {x y : X} (h : ∀ ε : ℝ, 0 < ε → Q.d x y ≤ ε) :
    x ≤ y :=
  (Q.zero_iff x y).1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => by
    simpa using h ε hε) (Q.nonneg _ _))

private theorem small_mono {f : X → X} (hf : Q.Nonexpansive f) : Monotone f := by
  intro x y h
  apply (Q.zero_iff _ _).1
  exact le_antisymm ((hf _ _).trans_eq ((Q.zero_iff _ _).2 h)) (Q.nonneg _ _)

private theorem balls {J : Type w} (c : J → X) (r t : J → ℝ)
    (hr : ∀ j, 0 ≤ r j) (ht : ∀ j, 0 ≤ t j)
    (h : ∀ i j, Q.d (c i) (c j) ≤ r i + t j) :
    ∃ z, ∀ j, Q.d (c j) z ≤ r j ∧ Q.d z (c j) ≤ t j := by
  obtain ⟨z, hz⟩ := Q.hyperconvex (range fun j => (c j, r j, t j))
    (by rintro _ ⟨j, rfl⟩; exact ⟨hr j, ht j⟩)
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact h i j)
  exact ⟨z, fun j => hz _ ⟨j, rfl⟩⟩

private theorem bounded_of_interval {S : Set X} {a s : X}
    (lower : a ∈ lowerBounds S) (upper : s ∈ upperBounds S) : Q.Bounded S := by
  refine ⟨Q.d s a, ?_⟩
  intro x hx y hy
  have hxs := (Q.zero_iff x s).2 (upper hx)
  have hay := (Q.zero_iff a y).2 (lower hy)
  have hxy := Q.triangle x s y
  have hsy := Q.triangle s a y
  linarith

/-- The metric formula for bounded joins (Agyingi–Gaba, Theorem 3.1). -/
private theorem exists_lub_formula {S : Set X} (hn : S.Nonempty) (hb : Q.Bounded S) :
    ∃ s, IsLUB S s ∧ ∀ y, Q.d s y = sSup ((fun x => Q.d x y) '' S) := by
  classical
  obtain ⟨a, ha⟩ := hn
  obtain ⟨R, hR⟩ := hb
  let t (y : X) := sSup ((fun x => Q.d x y) '' S)
  have ht (x) (hx : x ∈ S) (y) : Q.d x y ≤ t y :=
    le_csSup ⟨R + Q.d a y, by
      rintro _ ⟨z, hz, rfl⟩
      exact (Q.triangle z a y).trans (add_le_add_left (hR z hz a ha) _)⟩
      ⟨x, hx, rfl⟩
  let r (y : X) := if y ∈ S then 0 else Q.d y a
  obtain ⟨s, hs⟩ := Q.balls id r t
    (fun y => by
      dsimp [r]
      split
      · exact le_rfl
      · exact Q.nonneg _ _)
    (fun y => (Q.nonneg a y).trans (ht a ha y))
    (fun x y => by
      change Q.d x y ≤ r x + t y
      by_cases hx : x ∈ S
      · simpa [r, hx] using ht x hx y
      · simpa [r, hx] using (Q.triangle x a y).trans (add_le_add_right (ht a ha y) _))
  have upper : s ∈ upperBounds S := fun x hx => (Q.zero_iff _ _).1 <|
    le_antisymm (by simpa [r, hx] using (hs x).1) (Q.nonneg _ _)
  have image_nonempty (y : X) : ((fun x => Q.d x y) '' S).Nonempty :=
    ⟨Q.d a y, ⟨a, ha, rfl⟩⟩
  have formula (y : X) : Q.d s y = t y := le_antisymm (hs y).2 <|
    csSup_le (image_nonempty y) (by
      rintro _ ⟨x, hx, rfl⟩
      simpa [(Q.zero_iff _ _).2 (upper hx)] using Q.triangle x s y)
  refine ⟨s, ⟨upper, ?_⟩, formula⟩
  intro y hy
  apply (Q.zero_iff _ _).1
  rw [formula]
  exact le_antisymm (csSup_le (image_nonempty y) (by
    rintro _ ⟨x, hx, rfl⟩
    exact ((Q.zero_iff _ _).2 (hy hx)).le)) (le_trans (Q.nonneg _ _) (ht a ha y))

/-- Finite copowers (Agyingi–Gaba, Proposition 3.3). -/
private theorem exists_copower (s : X) (r : ℝ) (hr : 0 ≤ r) :
    ∃ z, Q.d s z ≤ r ∧ ∀ y, Q.d z y = max (Q.d s y - r) 0 := by
  obtain ⟨z, hz⟩ := Q.balls id (fun y => Q.d y s + r) (fun y => max (Q.d s y - r) 0)
    (fun y => add_nonneg (Q.nonneg _ _) hr) (fun _ => le_max_right _ _)
    (fun x y => by
      have := le_max_left (Q.d s y - r) 0
      have := Q.triangle x s y
      show Q.d x y ≤ Q.d x s + r + max (Q.d s y - r) 0
      linarith)
  have hsz : Q.d s z ≤ r := by simpa [Q.diag] using (hz s).1
  exact ⟨z, hsz, fun y => le_antisymm (hz y).2 (max_le (by
    have := Q.triangle s z y
    linarith) (Q.nonneg _ _))⟩

private theorem image_bounded {f : X → X} (hf : Q.Nonexpansive f) {S : Set X}
    (h : Q.Bounded S) : Q.Bounded (f '' S) := by
  obtain ⟨R, hR⟩ := h
  refine ⟨R, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (hf _ _).trans (hR x hx y hy)

omit [Preorder I] in
private theorem bounded_range_antitone {J : Type w} {x : I → X} (h : Q.Bounded (range x))
    (g : J → I) : Q.Bounded (range (x ∘ g)) := by
  obtain ⟨R, hR⟩ := h
  exact ⟨R, fun _ ⟨i, hi⟩ _ ⟨j, hj⟩ =>
    hR _ ⟨g i, hi⟩ _ ⟨g j, hj⟩⟩

private theorem mono_leftK {x : I → X} [Nonempty I] (hx : Monotone x) :
    Q.LeftKCauchy x := by
  intro ε hε
  exact ⟨Classical.choice ‹Nonempty I›, fun i _ j hij =>
    ((Q.zero_iff _ _).2 (hx hij)).trans_lt hε⟩

private theorem symm_lub {x : I → X} [IsDirectedOrder I] (hx : Monotone x)
    {s : X} (hs : Q.SymmConverges x s) : IsLUB (range x) s := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    apply Q.le_of_small
    intro ε hε
    obtain ⟨a, ha⟩ := hs ε hε
    obtain ⟨j, hij, haj⟩ := exists_ge_ge i a
    have h := Q.triangle (x i) (x j) s
    rw [(Q.zero_iff _ _).2 (hx hij), zero_add] at h
    exact h.trans (ha j haj).1.le
  · intro y hy
    apply Q.le_of_small
    intro ε hε
    obtain ⟨a, ha⟩ := hs ε hε
    have h := Q.triangle s (x a) y
    rw [(Q.zero_iff _ _).2 (hy (mem_range_self a)), add_zero] at h
    exact h.trans (ha a le_rfl).2.le

private theorem symm_map {f : X → X} (hf : Q.Nonexpansive f) {x : I → X} {s : X}
    (h : Q.SymmConverges x s) : Q.SymmConverges (f ∘ x) (f s) := by
  intro ε hε
  obtain ⟨a, ha⟩ := h ε hε
  exact ⟨a, fun i hi => ⟨(hf _ _).trans_lt (ha i hi).1, (hf _ _).trans_lt (ha i hi).2⟩⟩

private theorem seq_smyth (h : Q.SeqConvergence) {x : ℕ → X}
    (hb : Q.Bounded (range x)) (hx : Q.LeftKCauchy x) :
    ∃ s, Q.SymmConverges x s := by
  let e (n : ℕ) : ℝ := (1 / 2) ^ n
  have ep (n) : 0 < e n := by dsimp [e]; positivity
  have es (n) : e (n + 1) = e n / 2 := by rw [show e (n + 1) = e n * (1 / 2) from pow_succ _ _]; ring
  have eb (n) : e n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  choose cut hcut using fun n => hx (e n) (ep n)
  let k : ℕ → ℕ := Nat.rec (cut 0) (fun n a => max (cut (n + 1)) (a + 1))
  have hk (n) : cut n ≤ k n := by cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_left _ _
  have km : Monotone k := monotone_nat_of_le_succ fun n =>
    (Nat.le_succ _).trans (le_max_right _ _)
  have ki (n) : n ≤ k n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact (Nat.succ_le_succ ih).trans (le_max_right _ _)
  choose q hq hform using fun n => Q.exists_copower (x (k n)) (2 * e n) (by positivity)
  have hforward (n) : Q.d (q n) (x (k n)) = 0 := by
    rw [hform, Q.diag, max_eq_right (by linarith [ep n])]
  have hmono : Monotone q := monotone_nat_of_le_succ fun n => by
    apply (Q.zero_iff _ _).1
    rw [hform, max_eq_right]
    have := hcut n _ (hk n) _ (km (Nat.le_succ n))
    have := Q.triangle (x (k n)) (x (k (n + 1))) (q (n + 1))
    linarith [hq (n + 1), es n]
  obtain ⟨R, hR⟩ := hb
  have bq : Q.Bounded (range q) := by
    refine ⟨R + 2, ?_⟩
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    have := Q.triangle (q i) (x (k i)) (q j)
    have := Q.triangle (x (k i)) (x (k j)) (q j)
    linarith [hforward i, hR _ (mem_range_self (k i)) _ (mem_range_self (k j)), hq j, eb j]
  obtain ⟨s, _, hs⟩ := h q hmono bq
  refine ⟨s, ?_⟩
  intro ε hε
  obtain ⟨a, ha⟩ := hs (ε / 4) (by positivity)
  obtain ⟨b, hb₀⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 4 by positivity)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have anti : Antitone e := antitone_nat_of_succ_le fun n => by
    rw [es]; linarith [ep n]
  have hb (m) (hm : b ≤ m) : e m < ε / 4 := (anti hm).trans_lt hb₀
  let n := max a b
  have close (m) (hm : n ≤ m) :
      Q.d (x (k m)) s < 3 * ε / 4 ∧ Q.d s (x (k m)) < ε / 4 := by
    obtain ⟨h₁, h₂⟩ := ha m ((le_max_left _ _).trans hm)
    have he := hb m ((le_max_right _ _).trans hm)
    constructor
    · linarith [Q.triangle (x (k m)) (q m) s, hq m]
    · linarith [Q.triangle s (q m) (x (k m)), hforward m]
  refine ⟨k n, fun j hj => ?_⟩
  have hn := close n le_rfl
  have hj' := close j ((ki n).trans hj)
  have hem := hb n (le_max_right _ _)
  have h₁ := hcut n (k n) (hk n) j hj
  have h₂ := hcut n j ((hk n).trans hj) (k j) (ki j)
  constructor
  · linarith [Q.triangle (x j) (x (k j)) s]
  · linarith [Q.triangle s (x (k n)) (x j)]

private theorem net_smyth (h : Q.SeqConvergence) [Nonempty I] [IsDirectedOrder I]
    {x : I → X} (hb : Q.Bounded (range x)) (hx : Q.LeftKCauchy x) :
    ∃ s, Q.SymmConverges x s := by
  classical
  have reverse : ∀ ε : ℝ, 0 < ε →
      ∃ a, ∀ i, a ≤ i → ∀ j, i ≤ j → Q.d (x j) (x i) < ε := by
    intro ε hε
    by_contra! hbad
    choose i hai j hij hdist using hbad
    let e (n : ℕ) : ℝ := (1 / 2) ^ n
    have ep (n) : 0 < e n := by dsimp [e]; positivity
    obtain ⟨cut₀, hcut₀⟩ := hx (ε / 2) (by positivity)
    choose cut hcut using fun n => hx (e n) (ep n)
    have step (n : ℕ) (b : I) (hb : cut₀ ≤ b) :
        ∃ c : I, b ≤ c ∧ cut n ≤ c ∧ ε / 2 ≤ Q.d (x c) (x b) := by
      obtain ⟨a, hba, hca⟩ := exists_ge_ge b (cut n)
      have hbi := hba.trans (hai a)
      refine ⟨j a, hbi.trans (hij a), (hca.trans (hai a)).trans (hij a), ?_⟩
      linarith [hdist a, hcut₀ b hb (i a) hbi, Q.triangle (x (j a)) (x b) (x (i a))]
    choose next hstep hlate hgap using fun n (b : {i // cut₀ ≤ i}) => step n b.1 b.2
    let a : ℕ → {i // cut₀ ≤ i} :=
      Nat.rec ⟨cut₀, le_rfl⟩ (fun n b => ⟨next n b, b.2.trans (hstep n b)⟩)
    let k (n : ℕ) : I := (a n).1
    have km : Monotone k := monotone_nat_of_le_succ fun n => hstep n (a n)
    have hleft : Q.LeftKCauchy (x ∘ k) := by
      intro δ hδ
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
      exact ⟨n + 1, fun i hi j hij =>
        (hcut n _ ((hlate n (a n)).trans (km hi)) _ (km hij)).trans hn⟩
    obtain ⟨s, hs⟩ := Q.seq_smyth h (Q.bounded_range_antitone hb k) hleft
    obtain ⟨n, hn⟩ := hs (ε / 4) (by positivity)
    have he := (hn n le_rfl).2
    have ho := (hn (n + 1) (Nat.le_succ _)).1
    change Q.d s (x (k n)) < ε / 4 at he
    change Q.d (x (k (n + 1))) s < ε / 4 at ho
    have gap : ε / 2 ≤ Q.d (x (k (n + 1))) (x (k n)) := hgap n (a n)
    linarith [Q.triangle (x (k (n + 1))) s (x (k n))]
  have cauchy : ∀ ε : ℝ, 0 < ε → ∃ a, ∀ i, a ≤ i → ∀ j, a ≤ j → Q.d (x i) (x j) < ε := by
    intro ε hε
    obtain ⟨a, ha⟩ := hx (ε / 2) (by positivity)
    obtain ⟨b, hb⟩ := reverse (ε / 2) (by positivity)
    obtain ⟨c, hac, hbc⟩ := exists_ge_ge a b
    refine ⟨c, fun i hi j hj => ?_⟩
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    linarith [Q.triangle (x i) (x k) (x j), ha i (hac.trans hi) k hik, hb j (hbc.trans hj) k hjk]
  let e (n : ℕ) : ℝ := (1 / 2) ^ n
  choose cut hcut using fun n => cauchy (e n) (by dsimp [e]; positivity)
  obtain ⟨s, hs⟩ := Q.balls (x ∘ cut) e e
    (fun n => by dsimp [e]; positivity) (fun n => by dsimp [e]; positivity)
    (fun i j => by
      obtain ⟨k, hi, hj⟩ := exists_ge_ge (cut i) (cut j)
      change Q.d (x (cut i)) (x (cut j)) ≤ e i + e j
      linarith [Q.triangle (x (cut i)) (x k) (x (cut j)),
        hcut i (cut i) le_rfl k hi, hcut j k hj (cut j) le_rfl])
  refine ⟨s, ?_⟩
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 2 by positivity)
    (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨cut n, fun j hj => ?_⟩
  obtain ⟨h₁, h₂⟩ := hs n
  change Q.d (x (cut n)) s ≤ e n at h₁
  change Q.d s (x (cut n)) ≤ e n at h₂
  change e n < ε / 2 at hn
  constructor
  · linarith [Q.triangle (x j) (x (cut n)) s, hcut n j hj (cut n) le_rfl]
  · linarith [Q.triangle s (x (cut n)) (x j), hcut n (cut n) le_rfl j hj]

private theorem symm_yoneda {x : I → X} {s : X} [IsDirectedOrder I]
    (hs : Q.SymmConverges x s) : Q.YonedaLimit x s := by
  intro y ε hε
  obtain ⟨a, ha⟩ := hs ε hε
  refine ⟨⟨a, fun i hi => ?_⟩, fun b => ?_⟩
  · linarith [Q.triangle (x i) s y, (ha i hi).1]
  · obtain ⟨i, hbi, hai⟩ := exists_ge_ge b a
    exact ⟨i, hbi, by linarith [Q.triangle s (x i) y, (ha i hai).2]⟩

private theorem yoneda_unique {x : I → X} {s t : X}
    (hs : Q.YonedaLimit x s) (ht : Q.YonedaLimit x t) : s = t := by
  have ord {a b : X} (ha : Q.YonedaLimit x a) (hb : Q.YonedaLimit x b) : a ≤ b := by
    apply Q.le_of_small
    intro ε hε
    obtain ⟨i, hi⟩ := (hb b (ε / 2) (by positivity)).1
    obtain ⟨j, hij, hj⟩ := (ha b (ε / 2) (by positivity)).2 i
    linarith [hi j hij, Q.diag b]
  exact le_antisymm (ord hs ht) (ord ht hs)

private theorem mono_yoneda {x : I → X} [Nonempty I] [IsDirectedOrder I]
    (hm : Monotone x) (hb : Q.Bounded (range x)) {s : X} (hs : IsLUB (range x) s) :
    Q.YonedaLimit x s := by
  obtain ⟨t, ht, hform⟩ := Q.exists_lub_formula (range_nonempty x) hb
  have hst := hs.unique ht
  subst t
  intro y ε hε
  refine ⟨⟨Classical.choice ‹Nonempty I›, fun i _ => ?_⟩, fun a => ?_⟩
  · have h := Q.triangle (x i) s y
    rw [(Q.zero_iff _ _).2 (hs.1 (mem_range_self i)), zero_add] at h
    linarith
  · by_contra! bad
    have bound : Q.d s y ≤ Q.d s y - ε := by
      conv_lhs => rw [hform y]
      apply csSup_le ((range_nonempty x).image _)
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      obtain ⟨j, hij, haj⟩ := exists_ge_ge i a
      have hdist := Q.triangle (x i) (x j) y
      rw [(Q.zero_iff _ _).2 (hm hij), zero_add] at hdist
      linarith [bad j haj]
    linarith

private theorem yoneda_tail_bounded [IsDirectedOrder I] {x : I → X} {s : X}
    (hx : Q.LeftKCauchy x) (hs : Q.YonedaLimit x s) :
    ∃ a R, ∀ i, a ≤ i → ∀ j, a ≤ j → Q.d (x i) (x j) ≤ R := by
  obtain ⟨a, ha⟩ := (hs s 1 zero_lt_one).1
  obtain ⟨b, hb⟩ := hx 1 zero_lt_one
  obtain ⟨c, hac, hbc⟩ := exists_ge_ge a b
  refine ⟨c, Q.d s (x c) + 2, fun i hi j hj => ?_⟩
  linarith [Q.triangle (x i) s (x j), Q.triangle s (x c) (x j),
    ha i (hac.trans hi), hb c hbc j hj, Q.diag s]

private theorem yoneda_of_seq (h : Q.SeqConvergence) : Q.YonedaContinuous.{u, v} := by
  classical
  intro f hf J _ _ _ x hx s hs
  obtain ⟨a, R, ha⟩ := Q.yoneda_tail_bounded hx hs
  let y (i : J) := if a ≤ i then x i else x a
  have eq (i : J) (hi : a ≤ i) : y i = x i := ite_eq_left hi
  have hy : Q.Bounded (range y) := by
    have mem (i : J) : ∃ k, a ≤ k ∧ y i = x k := by
      by_cases hi : a ≤ i
      · exact ⟨i, hi, eq i hi⟩
      · exact ⟨a, le_rfl, ite_eq_right hi⟩
    refine ⟨R, ?_⟩
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    obtain ⟨k, hk, ei⟩ := mem i
    obtain ⟨l, hl, ej⟩ := mem j
    rw [ei, ej]
    exact ha k hk l hl
  have hky : Q.LeftKCauchy y := by
    intro ε hε
    obtain ⟨b, hb⟩ := hx ε hε
    obtain ⟨c, hac, hbc⟩ := exists_ge_ge a b
    refine ⟨c, fun i hi j hij => ?_⟩
    rw [eq i (hac.trans hi), eq j (hac.trans (hi.trans hij))]
    exact hb i (hbc.trans hi) j hij
  obtain ⟨t, ht⟩ := Q.net_smyth h hy hky
  have hxt : Q.SymmConverges x t := by
    intro ε hε
    obtain ⟨b, hb⟩ := ht ε hε
    obtain ⟨c, hac, hbc⟩ := exists_ge_ge a b
    exact ⟨c, fun i hi => by simpa only [eq i (hac.trans hi)] using hb i (hbc.trans hi)⟩
  rw [Q.yoneda_unique hs (Q.symm_yoneda hxt)]
  exact Q.symm_yoneda (Q.symm_map hf hxt)

private theorem seq_of_preserves (h : Q.PreservesSeq) : Q.SeqConvergence := by
  intro x hm hb
  obtain ⟨s, hs, _⟩ := Q.exists_lub_formula (range_nonempty x) hb
  refine ⟨s, hs, ?_⟩
  have hzero (n : ℕ) : Q.d (x n) s = 0 := (Q.zero_iff _ _).2 (hs.1 (mem_range_self n))
  unfold SymmConverges
  by_contra! bad
  obtain ⟨δ, hδ, gap⟩ := bad
  have hgap (n : ℕ) : δ ≤ Q.d s (x n) := by
    obtain ⟨j, hj, hbad⟩ := gap n
    have ht := Q.triangle s (x n) (x j)
    rw [(Q.zero_iff _ _).2 (hm hj), add_zero] at ht
    simpa [hzero, hδ] using (show δ ≤ Q.d s (x n) from
      (by simpa [hzero, hδ] using hbad : δ ≤ Q.d s (x j)).trans ht)
  let r (y : X) := min δ (Q.d s y)
  have hr (y : X) : 0 ≤ r y := le_min hδ.le (Q.nonneg _ _)
  choose c hc hform using fun y : X => Q.exists_copower s (r y) (hr y)
  have hne : Q.Nonexpansive c := by
    intro a b
    rw [hform]
    apply max_le _ (Q.nonneg _ _)
    have hdiff : r b ≤ r a + Q.d a b := by
      dsimp [r]
      by_cases h : δ ≤ Q.d s a
      · rw [min_eq_left h]
        linarith [min_le_left δ (Q.d s b), Q.nonneg a b]
      · rw [min_eq_right (le_of_not_ge h)]
        exact (min_le_right _ _).trans (Q.triangle s a b)
    linarith [hc b]
  have hrs : r s = 0 := by simp [r, Q.diag, hδ.le]
  have hcs : c s = s := by
    apply le_antisymm
    · exact (Q.zero_iff _ _).1 (by simp [hform, hrs, Q.diag])
    · exact (Q.zero_iff _ _).1 (le_antisymm (hrs ▸ hc s) (Q.nonneg _ _))
  have hz (n : ℕ) : r (x n) = δ := min_eq_left (hgap n)
  have constant (n : ℕ) : c (x n) = c (x 0) := by
    apply le_antisymm
    · apply (Q.zero_iff _ _).1
      rw [hform, hz, max_eq_right]
      linarith [hc (x 0), hz 0]
    · apply (Q.zero_iff _ _).1
      rw [hform, hz, max_eq_right]
      linarith [hc (x n), hz n]
  have image : c '' range x = {c (x 0)} := by
    ext y
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact mem_singleton_iff.2 (constant n)
    · rintro rfl
      exact ⟨x 0, mem_range_self 0, rfl⟩
  have hp := h c hne x hm s hs
  rw [image, hcs] at hp
  have heq := hp.unique (isLUB_singleton : IsLUB {c (x 0)} (c (x 0)))
  have hv := hform (x 0) (x 0)
  rw [hz, max_eq_left (sub_nonneg.mpr (hgap 0)), ← heq] at hv
  linarith

private theorem directed_of_seq (h : Q.SeqConvergence) : Q.DirectedConvergence := by
  intro S hn hd hb
  let : Nonempty S := ⟨⟨_, hn.choose_spec⟩⟩
  let : IsDirectedOrder S := ⟨fun i j => by
    obtain ⟨k, hk, hik, hjk⟩ := hd i.1 i.2 j.1 j.2
    exact ⟨⟨k, hk⟩, hik, hjk⟩⟩
  let x : S → X := Subtype.val
  have hr : range x = S := Subtype.range_coe
  have hm : Monotone x := fun _ _ h => h
  obtain ⟨s, hs⟩ := Q.net_smyth h (hr.symm ▸ hb) (Q.mono_leftK hm)
  exact ⟨s, hr ▸ Q.symm_lub hm hs, hs⟩

private theorem preserves_of_directed (h : Q.DirectedConvergence) : Q.PreservesDirected := by
  intro f hf S hn hd s hs
  obtain ⟨a, ha⟩ := hn
  let T : Set X := {x ∈ S | a ≤ x}
  have ht : T.Nonempty := ⟨a, ha, le_rfl⟩
  have htD : DirectedOn (· ≤ ·) T := by
    intro x hx y hy
    obtain ⟨z, hz, hxz, hyz⟩ := hd x hx.1 y hy.1
    exact ⟨z, ⟨hz, hx.2.trans hxz⟩, hxz, hyz⟩
  have htB : Q.Bounded T := Q.bounded_of_interval
    (fun _ hx => hx.2) (fun _ hx => hs.1 hx.1)
  have cofinal (x : X) (hx : x ∈ S) : ∃ z ∈ T, x ≤ z := by
    obtain ⟨z, hz, hxz, haz⟩ := hd x hx a ha
    exact ⟨z, ⟨hz, haz⟩, hxz⟩
  have htL : IsLUB T s := by
    refine ⟨fun _ hx => hs.1 hx.1, fun b hb => hs.2 ?_⟩
    intro x hx
    obtain ⟨z, hz, hxz⟩ := cofinal x hx
    exact hxz.trans (hb hz)
  obtain ⟨t, ht', hc⟩ := h T ht htD htB
  rw [← htL.unique ht'] at hc
  let : IsDirectedOrder T := ⟨fun i j => by
    obtain ⟨k, hk, hik, hjk⟩ := htD i.1 i.2 j.1 j.2
    exact ⟨⟨k, hk⟩, hik, hjk⟩⟩
  have hfM := Q.small_mono hf
  have hm : Monotone (f ∘ (Subtype.val : T → X)) := fun _ _ hij => hfM hij
  have hi : IsLUB (f '' T) (f s) := by
    simpa only [range_comp, Subtype.range_coe] using Q.symm_lub hm (Q.symm_map hf hc)
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hxz⟩ := cofinal x hx
    exact (hfM hxz).trans (hi.1 (mem_image_of_mem f hz))
  · intro b hb
    apply hi.2
    rintro _ ⟨z, hz, rfl⟩
    exact hb (mem_image_of_mem f hz.1)

private theorem preservesSeq_of_directed (h : Q.PreservesDirected) : Q.PreservesSeq := by
  intro f hf x hm s hs
  exact h f hf _ (range_nonempty x) (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ⟨x (max i j), mem_range_self _, hm (le_max_left _ _), hm (le_max_right _ _)⟩) s hs

private theorem seq_of_smyth (h : Q.BoundedSmyth.{u, v}) : Q.SeqConvergence := by
  intro x hm hb
  let y : ULift.{v} ℕ → X := x ∘ ULift.down
  have hr : range y = range x := by
    rw [show y = x ∘ ULift.down from rfl, range_comp, ULift.down_surjective.range_eq,
      image_univ]
  have hy : Monotone y := fun _ _ h => hm h
  obtain ⟨s, hs⟩ := h _ y (hr.symm ▸ hb) (Q.mono_leftK hy)
  refine ⟨s, hr ▸ Q.symm_lub hy hs, fun ε hε => ?_⟩
  obtain ⟨a, ha⟩ := hs ε hε
  exact ⟨a.down, fun n hn => ha (ULift.up n) hn⟩

private theorem preservesSeq_of_yoneda (h : Q.BoundedYonedaContinuous.{u, v}) : Q.PreservesSeq := by
  intro f hf x hm s hs
  have hb : Q.Bounded (range x) := Q.bounded_of_interval (by
    rintro _ ⟨n, rfl⟩
    exact hm (Nat.zero_le n)) hs.1
  let y : ULift.{v} ℕ → X := x ∘ ULift.down
  have hr : range y = range x := by
    rw [show y = x ∘ ULift.down from rfl, range_comp, ULift.down_surjective.range_eq,
      image_univ]
  have hy : Monotone y := fun _ _ h => hm h
  have hyf : Monotone (f ∘ y) := (Q.small_mono hf).comp hy
  have hrf : range (f ∘ y) = f '' range x := by rw [range_comp, hr]
  have hby : Q.Bounded (range y) := hr.symm ▸ hb
  have hbf : Q.Bounded (range (f ∘ y)) := hrf.symm ▸ Q.image_bounded hf hb
  have hlim := h f hf _ y hby (Q.mono_leftK hy) s (Q.mono_yoneda hy hby (hr.symm ▸ hs))
  obtain ⟨t, ht, _⟩ := Q.exists_lub_formula (range_nonempty (f ∘ y)) hbf
  rw [Q.yoneda_unique hlim (Q.mono_yoneda hyf hbf ht)]
  exact hrf ▸ ht

private theorem orbit (h : Q.SeqConvergence) {f : X → X} (hf : Q.Nonexpansive f)
    (a : X) (ha : a ≤ f a) (hb : Q.Bounded (range fun n : ℕ => f^[n] a)) :
    ∃ s, IsLUB (range fun n : ℕ => f^[n] a) s ∧
      Q.SymmConverges (fun n : ℕ => f^[n] a) s ∧
      IsLeast {z | a ≤ z ∧ f z = z} s := by
  let x (n : ℕ) := f^[n] a
  have step (n : ℕ) : x (n + 1) = f (x n) := Function.iterate_succ_apply' f n a
  have hm : Monotone x := monotone_nat_of_le_succ fun n => by
    induction n with
    | zero => exact ha
    | succ n ih =>
      calc
        x (n + 1) = f (x n) := step n
        _ ≤ f (x (n + 1)) := Q.small_mono hf ih
        _ = x (n + 2) := (step (n + 1)).symm
  obtain ⟨s, hs, hc⟩ := h x hm hb
  have shift : Q.SymmConverges (f ∘ x) s := by
    intro ε hε
    obtain ⟨n, hn⟩ := hc ε hε
    exact ⟨n, fun m hm => by
      simpa only [Function.comp_apply, step] using hn (m + 1) (hm.trans (Nat.le_succ m))⟩
  refine ⟨s, hs, hc, ⟨hs.1 (mem_range_self 0), ?_⟩, ?_⟩
  · exact Q.yoneda_unique (Q.symm_yoneda (Q.symm_map hf hc)) (Q.symm_yoneda shift)
  · intro z hz
    apply hs.2
    rintro _ ⟨n, rfl⟩
    induction n with
    | zero => exact hz.1
    | succ n ih => rw [step, ← hz.2]; exact Q.small_mono hf ih

end Space

variable {X : Type u} [PartialOrder X] (Q : Space X)

/-- Agyingi–Gaba Problem 8.3. The convergence clauses (i)–(iii) concern bounded
sequences, nets, and sets. Clauses (iv) and (v) concern all existing ambient
suprema, and Yoneda continuity is unrestricted. A bounded orbit from a
postfixed point converges to the least fixed point above that point. -/
theorem problem8_3 :
    (Q.SeqConvergence ↔ Q.BoundedSmyth.{u, v}) ∧
    (Q.SeqConvergence ↔ Q.DirectedConvergence) ∧
    (Q.SeqConvergence ↔ Q.PreservesDirected) ∧
    (Q.SeqConvergence ↔ Q.PreservesSeq) ∧
    (Q.SeqConvergence ↔ Q.BoundedYonedaContinuous.{u, v}) ∧
    (Q.SeqConvergence ↔ Q.YonedaContinuous.{u, v}) ∧
    (Q.SeqConvergence → ∀ f, Q.Nonexpansive f → ∀ a, a ≤ f a →
      Q.Bounded (range fun n : ℕ => f^[n] a) →
      ∃ s, IsLUB (range fun n : ℕ => f^[n] a) s ∧
        Q.SymmConverges (fun n : ℕ => f^[n] a) s ∧ IsLeast {z | a ≤ z ∧ f z = z} s) :=
  ⟨⟨fun h _ _ _ _ _ hb hx => Q.net_smyth h hb hx, Q.seq_of_smyth⟩,
    ⟨Q.directed_of_seq, fun h => Q.seq_of_preserves (Q.preservesSeq_of_directed
      (Q.preserves_of_directed h))⟩,
    ⟨fun h => Q.preserves_of_directed (Q.directed_of_seq h),
      fun h => Q.seq_of_preserves (Q.preservesSeq_of_directed h)⟩,
    ⟨fun h => Q.preservesSeq_of_directed (Q.preserves_of_directed (Q.directed_of_seq h)),
      Q.seq_of_preserves⟩,
    ⟨fun h f hf J _ _ _ x _ hx s hs => Q.yoneda_of_seq h f hf J x hx s hs,
      fun h => Q.seq_of_preserves (Q.preservesSeq_of_yoneda h)⟩,
    ⟨Q.yoneda_of_seq, fun h => Q.seq_of_preserves (Q.preservesSeq_of_yoneda
      fun f hf J _ _ _ x _ hx s hs => h f hf J x hx s hs)⟩,
    fun h _ hf a ha hb => Q.orbit h hf a ha hb⟩


end D5.S3.Topology.QuasiMetric.AgyingiGaba83
