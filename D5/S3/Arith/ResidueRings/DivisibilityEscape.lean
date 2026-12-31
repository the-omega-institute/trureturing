/- GID: D5/S3/Arith/ResidueRings/DivisibilityEscape
   generality: G
   mirror-B: D5/B/S3/Arith/ResidueRings/DivisibilityEscape
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: CRT support fibers count divisibility collisions and the gain over a residue. -/

import D5.S3.ConceptDynamics.InformationEscape.Laws
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Divisibility at a factor records whether its CRT coordinate vanishes.
A residue retains the whole coordinate. All pair counts are ordered. -/

set_option autoImplicit false
noncomputable section

namespace D5.S3.Arith.ResidueRings.DivisibilityEscape

open D5.S3.ConceptDynamics.InformationEscape
open D5.S3.ConceptDynamics.CIRPT
open Finset

abbrev arena (n : ℕ) [NeZero n] : Arena := ⟨ZMod n, inferInstance, inferInstance⟩

variable {n : ℕ} [NeZero n]

private theorem escaped (C : Catalog.{0, 0, 0} (arena n)) (T : Finset C.Index)
    (x y : ZMod n) :
    (x, y) ∈ C.escapePairs T ↔ x ≠ y ∧ C.indistinguishable T x y := by
  simp only [Catalog.escapePairs, offDiagonalPairs, mem_filter, mem_univ, true_and]

/-- Restore the diagonal before partitioning the collision relation by its common label. -/
private theorem collisions (C : Catalog.{0, 0, 0} (arena n)) (T : Finset C.Index)
    {Y : Type} [DecidableEq Y] (f : ZMod n → Y) (s : Finset Y) (hs : ∀ x, f x ∈ s)
    (hk : ∀ x y, C.indistinguishable T x y ↔ f x = f y) :
    C.escapeNumerator T + n =
      ∑ a ∈ s, (univ.filter fun x => f x = a).card ^ 2 := by
  let P : Finset (ZMod n × ZMod n) := C.escapePairs T ∪ univ.diag
  have mem (x y : ZMod n) : (x, y) ∈ P ↔ f x = f y := by
    unfold P
    rw [mem_union, escaped C T x y, hk, mem_diag]
    by_cases h : x = y <;> simp [h]
  have dis : Disjoint (C.escapePairs T) (univ : Finset (ZMod n)).diag := by
    apply disjoint_left.mpr
    rintro ⟨x, y⟩ h d
    exact ((escaped C T x y).mp h).1 (mem_diag.mp d).2
  have maps : (P : Set (ZMod n × ZMod n)).MapsTo (fun z => f z.1) s :=
    fun z _ => hs z.1
  calc
    _ = P.card := by
      unfold P
      rw [card_union_of_disjoint dis, diag_card,
        card_univ, ZMod.card]; rfl
    _ = _ := by
      rw [card_eq_sum_card_fiberwise maps]
      apply sum_congr rfl
      intro a _
      rw [sq, ← card_product]
      congr 1
      ext ⟨x, y⟩
      simp only [mem_filter, mem, mem_product, mem_univ, true_and]
      exact ⟨fun h => ⟨h.2, h.1.symm.trans h.2⟩, fun h => ⟨h.1.trans h.2.symm, h.1⟩⟩

private abbrev cut {Y : Type} [DecidableEq Y] (f : ZMod n → Y)
    (L : Prop) (h : L) : TheoremUnit.{0, 0} (arena n) :=
  ⟨⟨Unit, inferInstance, inferInstance, fun _ => ⟨.cut, cutKernel f⟩⟩, L, h⟩

/-- The index p observes divisibility of the canonical representative by p. -/
abbrev window (S : Finset ℕ) [NeZero (∏ p ∈ S, p)] :
    Catalog.{0, 0, 0} (arena (∏ p ∈ S, p)) :=
  ⟨↥S, inferInstance, inferInstance, fun p =>
    cut (fun x => decide (p.val ∣ x.val))
      (∀ x : ZMod (∏ i ∈ S, i), (x.val : ZMod p.val) = 0 ↔ p.val ∣ x.val)
      (fun _ => ZMod.natCast_eq_zero_iff _ _)⟩

private theorem fiber (S : Finset ℕ) [NeZero (∏ p ∈ S, p)]
    (hc : (S : Set ℕ).Pairwise Nat.Coprime) (D : Finset ℕ) (hd : D ⊆ S) :
    (univ.filter fun x : ZMod (∏ i ∈ S, i) => S.filter (fun p => ¬ p ∣ x.val) = D).card =
      ∏ p ∈ D, (p - 1) := by
  let : ∀ p : ↥S, NeZero p.val := fun p => ⟨fun h => by
    have dv := dvd_prod_of_mem (fun i => i) p.property
    change p.val ∣ (∏ i ∈ S, i) at dv
    rw [h, zero_dvd_iff] at dv
    exact NeZero.ne _ dv⟩
  let e := (ZMod.ringEquivCongr (prod_coe_sort S (fun i => i)).symm).trans
    (ZMod.prodEquivPi (fun i : ↥S => i.val) fun i j ne =>
      hc i.property j.property (fun h => ne (Subtype.ext h)))
  let A (i : ↥S) : Finset (ZMod i.val) := if i.val ∈ D then univ.erase 0 else {0}
  have localMem (x : ZMod (∏ i ∈ S, i)) (i : ↥S) :
      e x i ∈ A i ↔ (¬ i.val ∣ x.val ↔ i.val ∈ D) := by
    have hz : e x i = 0 ↔ i.val ∣ x.val := by
      have hx := (congrArg e (ZMod.natCast_zmod_val x).symm).trans (map_natCast e x.val)
      rw [hx, Pi.natCast_apply, ZMod.natCast_eq_zero_iff]
    by_cases hi : i.val ∈ D <;> simp [A, hi, hz]
  calc
    _ = (Fintype.piFinset A).card := by
      apply card_equiv e.toEquiv
      intro x
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset,
        RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, localMem]
      constructor
      · intro h i
        rw [← h, mem_filter, and_iff_right i.property]
      · intro h
        ext i
        exact mem_filter.trans ⟨fun hi => (h ⟨i, hi.1⟩).mp hi.2,
          fun hi => ⟨hd hi, (h ⟨i, hd hi⟩).mpr hi⟩⟩
    _ = ∏ i : ↥S, (if i.val ∈ D then i.val - 1 else 1) := by
      rw [Fintype.card_piFinset]
      apply prod_congr rfl
      intro i _
      by_cases hi : i.val ∈ D <;> simp [A, hi, ZMod.card]
    _ = _ := by
      rw [prod_coe_sort S (fun i => if i ∈ D then i - 1 else 1), ← prod_filter,
        filter_mem_eq_inter, inter_eq_right.mpr hd]

/-- Each nonzero support contributes the square of its fiber size before
the diagonal is removed. For prime factors, the only allowed size at closure is two. -/
theorem window_escape (S : Finset ℕ) [NeZero (∏ p ∈ S, p)]
    (hc : (S : Set ℕ).Pairwise Nat.Coprime) :
    let C := window S
    C.escapeNumerator C.fullIndexSet = (∏ p ∈ S, ((p - 1) ^ 2 + 1)) - (∏ p ∈ S, p) ∧
    (C.escapeNumerator C.fullIndexSet = 0 ↔ ∀ p ∈ S, p ≤ 2) ∧
    ∀ D ⊆ S, (univ.filter fun x : ZMod (∏ i ∈ S, i) =>
      S.filter (fun p => ¬ p ∣ x.val) = D).card = ∏ p ∈ D, (p - 1) := by
  let C := window S
  let f := fun x : ZMod (∏ i ∈ S, i) => S.filter (fun p => ¬ p ∣ x.val)
  have hk (x y) : C.indistinguishable C.fullIndexSet x y ↔ f x = f y := by
    rw [C.indistinguishable_iff_forall]
    constructor
    · intro h
      ext p
      by_cases hp : p ∈ S
      · have he : decide (p ∣ x.val) = decide (p ∣ y.val) :=
          h ⟨p, hp⟩ (mem_univ _) ()
        simp [f, hp, show p ∣ x.val ↔ p ∣ y.val by simpa using he]
      · simp [f, hp]
    · intro h i _ _
      have he := Finset.ext_iff.mp h i.val
      change decide (i.val ∣ x.val) = decide (i.val ∣ y.val)
      simp only [f, mem_filter, i.property, true_and] at he
      simpa using (not_iff_not.mp he)
  have count := collisions C C.fullIndexSet f S.powerset
    (fun _ => mem_powerset.mpr (filter_subset _ _)) hk
  have total : C.escapeNumerator C.fullIndexSet + (∏ p ∈ S, p) =
      ∏ p ∈ S, ((p - 1) ^ 2 + 1) := by
    rw [count, prod_add_one]
    apply sum_congr rfl
    intro D hd
    rw [show (univ.filter fun x => f x = D).card = _ from fiber S hc D (mem_powerset.mp hd),
      prod_pow]
  refine ⟨Nat.eq_sub_of_add_eq total, ?_, fiber S hc⟩
  have pos (p) (hp : p ∈ S) : 0 < p := Nat.pos_of_dvd_of_pos
    (dvd_prod_of_mem (fun i => i) hp) (NeZero.pos (∏ i ∈ S, i))
  change C.escapeNumerator C.fullIndexSet = 0 ↔ _
  constructor
  · intro hz p hp
    by_contra! h
    have lt := prod_lt_prod₀ (f := fun i => i) (g := fun i => (i - 1) ^ 2 + 1) pos
      (fun i _ => by have := Nat.le_self_pow (by decide : 2 ≠ 0) (i - 1); omega)
      ⟨p, hp, by
        have : 2 ≤ p - 1 := by omega
        nlinarith [Nat.sub_add_cancel (show 1 ≤ p by omega)]⟩
    rw [hz, zero_add] at total
    exact lt.ne total
  · intro h
    have he : (∏ p ∈ S, ((p - 1) ^ 2 + 1)) = ∏ p ∈ S, p := by
      apply prod_congr rfl
      intro i hi
      have := h i hi
      have := pos i hi
      interval_cases i <;> rfl
    exact Nat.add_right_cancel (total.trans (he.trans (zero_add _).symm))

variable {p q : ℕ} [NeZero p] [NeZero q]

/-- False returns the residue modulo q. True tests divisibility by p. -/
abbrev mixed (p q : ℕ) [NeZero p] [NeZero q] :
    Catalog.{0, 0, 0} (arena (p * q)) :=
  ⟨Bool, inferInstance, inferInstance, fun
    | false => cut (fun x => (x.val : ZMod q))
        (∀ x : ZMod (p * q), (x.val : ZMod q).val = x.val % q)
        (fun _ => ZMod.val_natCast _ _)
    | true => cut (fun x => decide (p ∣ x.val))
        (∀ x : ZMod (p * q), (x.val : ZMod p) = 0 ↔ p ∣ x.val)
        (fun _ => ZMod.natCast_eq_zero_iff _ _)⟩

omit [NeZero p] [NeZero q] in
private theorem arithmetic (a b c u v : ℕ)
    (ha : a + p * q = q * p ^ 2)
    (hb : b + p * q = q * ((p - 1) ^ 2 + 1))
    (hc : c + p * q = ((p - 1) * q) ^ 2 + q ^ 2)
    (hu : a = b + u) (hv : c = b + v) :
    a = q * p * (p - 1) ∧ b = q * (p - 1) * (p - 2) ∧
    u = 2 * q * (p - 1) ∧ v = q * (q - 1) * ((p - 1) ^ 2 + 1) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp at ha hb hc ⊢
    omega
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp at ha hb
    omega
  have va : q * p * (p - 1) + p * q = q * p ^ 2 := by
    rw [Nat.mul_sub, mul_one, mul_comm p q, Nat.sub_add_cancel (by
      exact Nat.le_mul_of_pos_right _ hp)]
    ring
  have vb : q * (p - 1) * (p - 2) + p * q = q * ((p - 1) ^ 2 + 1) := by
    rcases p with _|(_|k)
    · omega
    · simp
    · change q * (k + 1) * k + (k + 2) * q = q * ((k + 1) ^ 2 + 1)
      ring
  have vu : q * ((p - 1) ^ 2 + 1) + 2 * q * (p - 1) = q * p ^ 2 := by
    rw [← Nat.sub_add_cancel hp]
    simp only [Nat.add_sub_cancel]
    ring
  have vv : q * ((p - 1) ^ 2 + 1) + q * (q - 1) * ((p - 1) ^ 2 + 1) =
      ((p - 1) * q) ^ 2 + q ^ 2 := by
    rw [← Nat.sub_add_cancel hq]
    simp only [Nat.add_sub_cancel]
    ring
  omega

universe v

/-- Exact counts for both deletions and a criterion for a further bundle
to separate all the pairs surviving the two observations. -/
theorem residue_refinement (h : p.Coprime q) :
    let C := mixed p q
    C.escapeNumerator (C.without true) = q * p * (p - 1) ∧
    C.escapeNumerator C.fullIndexSet = q * (p - 1) * (p - 2) ∧
    C.escapeRate C.fullIndexSet =
      ((q * (p - 1) * (p - 2) : ℕ) : ℚ) / ((p * q * (p * q - 1) : ℕ) : ℚ) ∧
    (C.escapeNumerator C.fullIndexSet = 0 ↔ p ≤ 2) ∧
    C.uniqueCaptureCount true = 2 * q * (p - 1) ∧
    C.uniqueCaptureCount false = q * (q - 1) * ((p - 1) ^ 2 + 1) ∧
    (CatalogIrredundant C ↔ 1 < p ∧ 1 < q) ∧
    ∀ B : PrimitiveBundle.{0, v} (ZMod (p * q)),
      ((C.escapePairs C.fullIndexSet).filter (fun z => B.agrees z.1 z.2)).card = 0 ↔
        ∀ (r : ZMod q) (a b : ZMod p), a ≠ 0 → b ≠ 0 →
          B.agrees ((ZMod.chineseRemainder h).symm (a, r))
            ((ZMod.chineseRemainder h).symm (b, r)) → a = b := by
  let C := mixed p q
  let e := ZMod.chineseRemainder h
  let R (x : ZMod (p * q)) := (e x).2
  let d (x : ZMod p) := decide (x = 0)
  let D (x : ZMod (p * q)) := d (e x).1
  have coord (x : ZMod (p * q)) : e x = ((x.val : ZMod p), (x.val : ZMod q)) := by
    exact (congrArg e (ZMod.natCast_zmod_val x).symm).trans (map_natCast e x.val)
  have add (x y) : (C.theoremAt false).primitives.agrees x y ↔ R x = R y := by
    simp only [R, coord]
    exact ⟨fun t => t (), fun t _ => t⟩
  have div (x y) : (C.theoremAt true).primitives.agrees x y ↔ D x = D y := by
    have eq : (C.theoremAt true).primitives.agrees x y ↔
        decide (p ∣ x.val) = decide (p ∣ y.val) := ⟨fun t => t (), fun t _ => t⟩
    simp only [eq, D, d, coord, ZMod.natCast_eq_zero_iff]
  have full (x y) : C.indistinguishable C.fullIndexSet x y ↔ (R x, D x) = (R y, D y) := by
    rw [C.indistinguishable_iff_forall, Prod.mk.injEq, ← add, ← div]
    exact ⟨fun t => ⟨t false (mem_univ _), t true (mem_univ _)⟩,
      fun t i _ => by
        cases i
        · exact t.1
        · exact t.2⟩
  have left (x y) : C.indistinguishable (C.without true) x y ↔ R x = R y := by
    rw [C.indistinguishable_iff_forall, ← add]
    refine ⟨fun t => t false ((C.mem_without_iff _ _).mpr Bool.false_ne_true), ?_⟩
    intro t i hi
    cases i
    · exact t
    · exact ((C.mem_without_iff _ _).mp hi rfl).elim
  have right (x y) : C.indistinguishable (C.without false) x y ↔ D x = D y := by
    rw [C.indistinguishable_iff_forall, ← div]
    refine ⟨fun t => t true ((C.mem_without_iff _ _).mpr (Ne.symm Bool.false_ne_true)), ?_⟩
    intro t i hi
    cases i
    · exact ((C.mem_without_iff _ _).mp hi rfl).elim
    · exact t
  let A (b : Bool) : Finset (ZMod p) := univ.filter (fun a => d a = b)
  have ac : A false = univ.erase 0 := by ext; simp [A, d]
  have az : A true = {0} := by ext; simp [A, d]
  have ha := collisions C (C.without true) R univ (fun _ => mem_univ _) left
  have hb := collisions C C.fullIndexSet (fun x => (R x, D x)) univ (fun _ => mem_univ _) full
  have hc := collisions C (C.without false) D univ (fun _ => mem_univ _) right
  have ra (r : ZMod q) : (univ.filter fun x => R x = r).card = p := by
    calc
      _ = ((univ : Finset (ZMod p)) ×ˢ {r}).card := by
        apply card_equiv e.toEquiv
        intro x
        rw [mem_filter, mem_product, mem_singleton]
        simp [R]
      _ = _ := by simp [ZMod.card]
  have rb (r : ZMod q) (b : Bool) :
      (univ.filter fun x => (R x, D x) = (r, b)).card = (A b).card := by
    calc
      _ = (A b ×ˢ {r}).card := by
        apply card_equiv e.toEquiv
        intro x
        rw [mem_filter, mem_product, mem_singleton]
        simp [R, D, A, and_comm]
      _ = _ := by simp
  have rc (b : Bool) : (univ.filter fun x => D x = b).card = (A b).card * q := by
    calc
      _ = (A b ×ˢ (univ : Finset (ZMod q))).card := by
        apply card_equiv e.toEquiv
        intro x
        simp [D, A]
      _ = _ := by simp [ZMod.card]
  rw [Fintype.sum_prod_type] at hb
  simp only [ra, sum_const, card_univ, ZMod.card, smul_eq_mul] at ha
  simp only [rb, Fintype.sum_bool, az, ac, card_singleton, card_erase_of_mem (mem_univ _),
    card_univ, ZMod.card, one_pow, sum_const, smul_eq_mul, add_comm 1] at hb
  simp only [rc, Fintype.sum_bool, az, ac, card_singleton, card_erase_of_mem (mem_univ _),
    card_univ, ZMod.card, one_mul, add_comm (q ^ 2)] at hc
  obtain ⟨ea, eb, eu, ev⟩ := arithmetic (p := p) (q := q) _ _ _ _ _ ha hb hc
    (C.escapeNumerator_without_eq true) (C.escapeNumerator_without_eq false)
  refine ⟨ea, eb, ?_, ?_, eu, ev, ?_, ?_⟩
  · change C.escapeRate C.fullIndexSet = _
    rw [Catalog.escapeRate, eb, escapeDenominator_eq,
      show (arena (p * q)).card = p * q from ZMod.card _]
  · change C.escapeNumerator C.fullIndexSet = 0 ↔ _
    rw [eb]
    simp only [Nat.mul_eq_zero, NeZero.ne q, false_or, Nat.sub_eq_zero_iff_le]
    omega
  · change CatalogIrredundant C ↔ _
    rw [catalogIrredundant_iff_forall_pos]
    have hq := NeZero.pos q
    have hu : 0 < C.uniqueCaptureCount true ↔ 1 < p := by
      rw [eu, mul_pos_iff_of_pos_left (by omega)]
      omega
    have hv : 0 < C.uniqueCaptureCount false ↔ 1 < q := by
      rw [ev, mul_pos_iff_of_pos_right (by omega), mul_pos_iff_of_pos_left hq]
      omega
    exact ⟨fun t => ⟨hu.mp (t true), hv.mp (t false)⟩, fun t i => by
      cases i
      · exact hv.mpr t.2
      · exact hu.mpr t.1⟩
  · intro B
    rw [card_eq_zero, filter_eq_empty_iff]
    constructor
    · intro t r a b na nb eq
      by_contra ne
      refine @t (e.symm (a, r), e.symm (b, r)) ?_ eq
      rw [escaped, full]
      simp [R, D, d, ne, na, nb]
    · rintro t ⟨x, y⟩ xy eq
      obtain ⟨ne, k⟩ := (escaped C C.fullIndexSet x y).mp xy
      obtain ⟨hr, hd⟩ := Prod.mk.inj (show (R x, D x) = (R y, D y) from (full x y).mp k)
      have same : (e x).1 = 0 ↔ (e y).1 = 0 := by simpa [D, d] using hd
      apply ne
      apply e.injective
      refine Prod.ext ?_ hr
      by_cases hx : (e x).1 = 0
      · exact hx.trans (same.mp hx).symm
      · apply t (e x).2 _ _ hx (mt same.mpr hx)
        change (e x).2 = (e y).2 at hr
        change B.agrees (e.symm ((e x).1, (e x).2)) (e.symm ((e y).1, (e x).2))
        rw [show ((e y).1, (e x).2) = e y from Prod.ext rfl hr]
        simpa [e] using eq

example : (arena 1).State := 0

/- In a prime window the nonzero product and pairwise coprimality are automatic. -/
example (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p) :
    let _ : NeZero (∏ p ∈ S, p) := ⟨(prod_pos (f := fun i => i) fun p h => (hp p h).pos).ne'⟩
    let C := window S
    C.escapeNumerator C.fullIndexSet = 0 ↔ ∀ p ∈ S, p = 2 := by
  let _ : NeZero (∏ p ∈ S, p) := ⟨(prod_pos (f := fun i => i) fun p h => (hp p h).pos).ne'⟩
  have hc : (S : Set ℕ).Pairwise Nat.Coprime :=
    fun {_} hx {_} hy => (Nat.coprime_primes (hp _ hx) (hp _ hy)).mpr
  exact (window_escape S hc).2.1.trans
    ⟨fun h p hmem => (h p hmem).antisymm (hp p hmem).two_le,
     fun h p hmem => (h p hmem).le⟩

example (hp : Nat.Prime p) (h : p.Coprime q) :
    (mixed p q).escapeNumerator (mixed p q).fullIndexSet = 0 ↔ p = 2 :=
  (residue_refinement.{0} h).2.2.2.1.trans
    ⟨fun le => le.antisymm hp.two_le, fun eq => eq.le⟩

example :
    let _ : NeZero (∏ p ∈ (∅ : Finset ℕ), p) := ⟨by simp⟩
    (window ∅).escapeNumerator (window ∅).fullIndexSet = 0 :=
  by
    let _ : NeZero (∏ p ∈ (∅ : Finset ℕ), p) := ⟨by simp⟩
    exact (window_escape ∅ (by simp)).2.1.mpr (by simp)

example : (mixed 2 1).escapeNumerator (mixed 2 1).fullIndexSet = 0 ∧
    ¬ CatalogIrredundant (mixed 2 1) := by
  obtain ⟨_, _, _, h, _, _, k, _⟩ := residue_refinement.{0} (p := 2) (q := 1) (by decide)
  exact ⟨h.mpr le_rfl, fun h' => (lt_irrefl 1) (k.mp h').2⟩

example : (mixed 3 2).escapeNumerator (mixed 3 2).fullIndexSet = 4 ∧
    CatalogIrredundant (mixed 3 2) := by
  obtain ⟨_, h, _, _, _, _, k, _⟩ := residue_refinement.{1} (p := 3) (q := 2) (by decide)
  exact ⟨h, k.mpr (by decide)⟩

#print axioms window_escape
#print axioms residue_refinement

end D5.S3.Arith.ResidueRings.DivisibilityEscape
