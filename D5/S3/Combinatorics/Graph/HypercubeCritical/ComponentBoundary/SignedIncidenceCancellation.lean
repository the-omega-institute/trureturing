/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignedIncidenceCancellation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignedIncidenceCancellation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Archive.Sensitivity]
   utility: none
   digest: An incidence loss of two determines one opposite-sign pair. -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.NatAbs

/-! Omega original.

For each row, positive and negative incidences are finite sets of actual incidence
labels. The signed row mass is their difference in cardinalities; `Int.natAbs`
measures its absolute value in natural numbers. If total incidence count exceeds
total absolute row mass by two, exactly one row is mixed, and its minority has
cardinality one. This row lies outside every specified set of monochromatic rows.
Deleting one positive and one negative incidence there preserves every signed
row mass and leaves all surviving incidences aligned with their row signs.

The incidence reduction is motivated by the rooted `(12,18)` proposal in
https://github.com/the-omega-institute/trureturing-requests/issues/1924#issuecomment-7601714119.
The triangle specialization produces the four distinct sides of the quadrilateral
formed by the two triangles at the cancelled diagonal.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.SignedIncidenceCancellation

open scoped BigOperators

variable {Row Incidence : Type*}

/-- The integral boundary contribution of one signed incidence row. -/
def signedRowMass (positive negative : Finset Incidence) : ℤ :=
  (positive.card : ℤ) - (negative.card : ℤ)

/-- A row has at most one incidence sign; the empty row is allowed. -/
def Monochromatic (positive negative : Finset Incidence) : Prop :=
  positive = ∅ ∨ negative = ∅

/-- Every actual incidence has the strict sign of the specified row mass.
In particular, a zero-mass aligned row has no incidences. -/
def Aligned (mass : ℤ) (positive negative : Finset Incidence) : Prop :=
  (∀ a ∈ positive, 0 < mass) ∧ (∀ a ∈ negative, mass < 0)

private theorem row_count_decomposition (positive negative : Finset Incidence) :
    positive.card + negative.card =
      (signedRowMass positive negative).natAbs + 2 * min positive.card negative.card := by
  unfold signedRowMass
  by_cases h : positive.card ≤ negative.card
  · rw [Int.natAbs_natCast_sub_natCast_of_le h, min_eq_left h]
    omega
  · have h' : negative.card ≤ positive.card := by omega
    rw [Int.natAbs_natCast_sub_natCast_of_ge h', min_eq_right h']
    omega

private theorem monochromatic_of_min_eq_zero {positive negative : Finset Incidence}
    (h : min positive.card negative.card = 0) : Monochromatic positive negative := by
  have hzero : positive.card = 0 ∨ negative.card = 0 := by omega
  rcases hzero with hp | hn
  · exact Or.inl (Finset.card_eq_zero.mp hp)
  · exact Or.inr (Finset.card_eq_zero.mp hn)

private theorem aligned_of_monochromatic {positive negative : Finset Incidence}
    (h : Monochromatic positive negative) :
    Aligned (signedRowMass positive negative) positive negative := by
  rcases h with hp | hn
  · subst positive
    constructor
    · intro a ha
      exact (Finset.notMem_empty a ha).elim
    · intro a ha
      have hcard : 0 < negative.card := Finset.card_pos.mpr ⟨a, ha⟩
      unfold signedRowMass
      simp only [Finset.card_empty]
      omega
  · subst negative
    constructor
    · intro a ha
      have hcard : 0 < positive.card := Finset.card_pos.mpr ⟨a, ha⟩
      unfold signedRowMass
      simp only [Finset.card_empty]
      omega
    · intro a ha
      exact (Finset.notMem_empty a ha).elim

section DecidableEquality

variable [DecidableEq Row] [DecidableEq Incidence]

/-- Delete the specified incidence at one row and leave every other row unchanged. -/
def eraseAt (family : Row → Finset Incidence) (row : Row) (a : Incidence)
    (i : Row) : Finset Incidence :=
  if i = row then (family i).erase a else family i

/-- Actual incidence data for the loss-two normal form. The two erased labels
are distinct, their row is the unique mixed row, and all residual row masses
are unchanged. Alignment is measured against the original signed row masses. -/
structure LossTwoNormalForm (I occupied : Finset Row)
    (positive negative : Row → Finset Incidence) where
  row : Row
  row_mem : row ∈ I
  row_not_occupied : row ∉ occupied
  minority_one : min (positive row).card (negative row).card = 1
  unique_mixed : ∀ i ∈ I,
    ((positive i).Nonempty ∧ (negative i).Nonempty) ↔ i = row
  positiveIncidence : Incidence
  negativeIncidence : Incidence
  positive_mem : positiveIncidence ∈ positive row
  negative_mem : negativeIncidence ∈ negative row
  incidences_distinct : positiveIncidence ≠ negativeIncidence
  other_rows_aligned : ∀ i ∈ I, i ≠ row →
    Aligned (signedRowMass (positive i) (negative i)) (positive i) (negative i)
  mass_preserved : ∀ i,
    signedRowMass (eraseAt positive row positiveIncidence i)
        (eraseAt negative row negativeIncidence i) =
      signedRowMass (positive i) (negative i)
  remaining_monochromatic : ∀ i ∈ I,
    Monochromatic (eraseAt positive row positiveIncidence i)
      (eraseAt negative row negativeIncidence i)
  remaining_aligned : ∀ i ∈ I,
    Aligned (signedRowMass (positive i) (negative i))
      (eraseAt positive row positiveIncidence i) (eraseAt negative row negativeIncidence i)
  removed_exactly_two :
    (∑ i ∈ I, ((eraseAt positive row positiveIncidence i).card +
      (eraseAt negative row negativeIncidence i).card)) + 2 =
      ∑ i ∈ I, ((positive i).card + (negative i).card)

private theorem erase_opposite_pair {positive negative : Finset Incidence}
    {p n : Incidence} (hp : p ∈ positive) (hn : n ∈ negative)
    (hminority : min positive.card negative.card = 1) :
    signedRowMass (positive.erase p) (negative.erase n) = signedRowMass positive negative ∧
      Monochromatic (positive.erase p) (negative.erase n) := by
  have hp_card := Finset.card_erase_add_one hp
  have hn_card := Finset.card_erase_add_one hn
  constructor
  · unfold signedRowMass
    omega
  · have hone : positive.card = 1 ∨ negative.card = 1 := by omega
    rcases hone with hp_one | hn_one
    · exact Or.inl (Finset.card_eq_zero.mp (by omega))
    · exact Or.inr (Finset.card_eq_zero.mp (by omega))

/-- A total loss of two forces one opposite-sign incidence pair at a unique row.
That row has minority count exactly one and cannot be among the specified
monochromatic occupied rows. Erasing the selected pair preserves the boundary,
removes exactly two incidences, and leaves every row monochromatic and aligned.
No structure on row labels and no geometric realization hypothesis is required. -/
theorem loss_two_signed_incidence_normal_form (I occupied : Finset Row)
    (positive negative : Row → Finset Incidence)
    (hdisjoint : ∀ i ∈ I, Disjoint (positive i) (negative i))
    (hoccupied : ∀ i ∈ occupied, Monochromatic (positive i) (negative i))
    (hloss : (∑ i ∈ I, ((positive i).card + (negative i).card)) =
      (∑ i ∈ I, (signedRowMass (positive i) (negative i)).natAbs) + 2) :
    Nonempty (LossTwoNormalForm I occupied positive negative) := by
  let minority (i : Row) : ℕ := min (positive i).card (negative i).card
  have hdecomposition : (∑ i ∈ I, ((positive i).card + (negative i).card)) =
      (∑ i ∈ I, (signedRowMass (positive i) (negative i)).natAbs) +
        2 * (∑ i ∈ I, minority i) := by
    calc
      _ = ∑ i ∈ I, ((signedRowMass (positive i) (negative i)).natAbs +
          2 * minority i) := by
        apply Finset.sum_congr rfl
        intro i _hi
        exact row_count_decomposition (positive i) (negative i)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hsum : ∑ i ∈ I, minority i = 1 := by omega
  have hsum_pos : 0 < ∑ i ∈ I, minority i := by omega
  obtain ⟨r, hr, hr_pos⟩ := Finset.sum_pos_iff.mp hsum_pos
  have hr_le : minority r ≤ ∑ i ∈ I, minority i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hr
  have hr_one : minority r = 1 := by omega
  have hrest : ∑ i ∈ I.erase r, minority i = 0 := by
    have hsplit := Finset.sum_erase_add I minority hr
    omega
  have hother (i : Row) (hi : i ∈ I) (hir : i ≠ r) : minority i = 0 := by
    have hi_erase : i ∈ I.erase r := Finset.mem_erase.mpr ⟨hir, hi⟩
    have hle : minority i ≤ ∑ j ∈ I.erase r, minority j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi_erase
    omega
  have hmono_other (i : Row) (hi : i ∈ I) (hir : i ≠ r) :
      Monochromatic (positive i) (negative i) :=
    monochromatic_of_min_eq_zero (hother i hi hir)
  have hp_bound : minority r ≤ (positive r).card := min_le_left _ _
  have hn_bound : minority r ≤ (negative r).card := min_le_right _ _
  have hp_nonempty : (positive r).Nonempty := Finset.card_pos.mp (by omega)
  have hn_nonempty : (negative r).Nonempty := Finset.card_pos.mp (by omega)
  have hr_not_occupied : r ∉ occupied := by
    intro hro
    rcases hoccupied r hro with hp_empty | hn_empty
    · exact hp_nonempty.ne_empty hp_empty
    · exact hn_nonempty.ne_empty hn_empty
  have hunique (i : Row) (hi : i ∈ I) :
      ((positive i).Nonempty ∧ (negative i).Nonempty) ↔ i = r := by
    constructor
    · intro hmix
      by_contra hir
      have hzero := hother i hi hir
      have hp_pos := hmix.1.card_pos
      have hn_pos := hmix.2.card_pos
      dsimp only [minority] at hzero
      omega
    · intro hir
      subst i
      exact ⟨hp_nonempty, hn_nonempty⟩
  obtain ⟨p, hp⟩ := hp_nonempty
  obtain ⟨n, hn⟩ := hn_nonempty
  have hpn : p ≠ n := by
    intro hpn
    subst n
    exact (Finset.disjoint_left.mp (hdisjoint r hr)) hp hn
  have hcancel := erase_opposite_pair hp hn hr_one
  let positive' := eraseAt positive r p
  let negative' := eraseAt negative r n
  have hmass (i : Row) : signedRowMass (positive' i) (negative' i) =
      signedRowMass (positive i) (negative i) := by
    by_cases hir : i = r
    · subst i
      simpa [positive', negative', eraseAt] using hcancel.1
    · simp [positive', negative', eraseAt, hir]
  have hmono (i : Row) (hi : i ∈ I) : Monochromatic (positive' i) (negative' i) := by
    by_cases hir : i = r
    · subst i
      simpa [positive', negative', eraseAt] using hcancel.2
    · simpa only [positive', negative', eraseAt, ite_eq_right hir] using hmono_other i hi hir
  have haligned (i : Row) (hi : i ∈ I) :
      Aligned (signedRowMass (positive i) (negative i)) (positive' i) (negative' i) := by
    have h := aligned_of_monochromatic (hmono i hi)
    rw [hmass i] at h
    exact h
  have hcount (i : Row) (hi : i ∈ I) : (positive' i).card + (negative' i).card =
      (signedRowMass (positive i) (negative i)).natAbs := by
    have h := row_count_decomposition (positive' i) (negative' i)
    have hz : min (positive' i).card (negative' i).card = 0 := by
      rcases hmono i hi with hp_empty | hn_empty
      · simp [hp_empty]
      · simp [hn_empty]
    simpa only [hz, mul_zero, add_zero, hmass i] using h
  have htotal : (∑ i ∈ I, ((positive' i).card + (negative' i).card)) =
      ∑ i ∈ I, (signedRowMass (positive i) (negative i)).natAbs :=
    Finset.sum_congr rfl hcount
  refine ⟨{
    row := r
    row_mem := hr
    row_not_occupied := hr_not_occupied
    minority_one := hr_one
    unique_mixed := hunique
    positiveIncidence := p
    negativeIncidence := n
    positive_mem := hp
    negative_mem := hn
    incidences_distinct := hpn
    other_rows_aligned := fun i hi hir => aligned_of_monochromatic (hmono_other i hi hir)
    mass_preserved := hmass
    remaining_monochromatic := hmono
    remaining_aligned := haligned
    removed_exactly_two := ?_
  }⟩
  change (∑ i ∈ I, ((positive' i).card + (negative' i).card)) + 2 = _
  rw [htotal]
  exact hloss.symm


private theorem triangle_at_edge {Vertex : Type*} [DecidableEq Vertex]
    {edge triangle : Finset Vertex} (hsub : edge ⊆ triangle)
    (hedge : edge.card = 2) (htriangle : triangle.card = 3) :
    ∃ tip ∉ edge, triangle = insert tip edge := by
  have hcard : (triangle \ edge).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, htriangle, hedge]
  obtain ⟨tip, htip⟩ := Finset.card_eq_one.mp hcard
  have hmem : tip ∈ triangle \ edge := by rw [htip]; exact Finset.mem_singleton_self _
  refine ⟨tip, (Finset.mem_sdiff.mp hmem).2, ?_⟩
  rw [← Finset.sdiff_union_of_subset hsub, htip, Finset.singleton_union]

/-- The pair erased by a loss of two consists of two triangles sharing the
cancelled diagonal. Their other edges have four distinct vertex pairs. -/
theorem loss_two_triangle_quadrilateral {Vertex : Type*} [DecidableEq Vertex]
    (rows occupied : Finset (Finset Vertex))
    (positive negative : Finset Vertex → Finset (Finset Vertex))
    (hdisjoint : ∀ edge ∈ rows, Disjoint (positive edge) (negative edge))
    (hoccupied : ∀ edge ∈ occupied, Monochromatic (positive edge) (negative edge))
    (hedge : ∀ edge ∈ rows, edge.card = 2)
    (htriangle : ∀ edge ∈ rows, ∀ triangle ∈ positive edge ∪ negative edge,
      edge ⊆ triangle ∧ triangle.card = 3)
    (hloss : (∑ edge ∈ rows, ((positive edge).card + (negative edge).card)) =
      (∑ edge ∈ rows, (signedRowMass (positive edge) (negative edge)).natAbs) + 2) :
    ∃ form : LossTwoNormalForm rows occupied positive negative,
      ∃ a b c d : Vertex,
        form.row = {a, b} ∧
        form.positiveIncidence = {c, a, b} ∧
        form.negativeIncidence = {d, a, b} ∧
        form.positiveIncidence ∩ form.negativeIncidence = form.row ∧
        ({ {a, c}, {c, b}, {b, d}, {d, a} } : Finset (Finset Vertex)).card = 4 := by
  obtain ⟨form⟩ := loss_two_signed_incidence_normal_form rows occupied positive negative
    hdisjoint hoccupied hloss
  have hrow_size := hedge form.row form.row_mem
  obtain ⟨a, b, hab, hrow⟩ := Finset.card_eq_two.mp hrow_size
  obtain ⟨hp_sub, hp_size⟩ := htriangle form.row form.row_mem form.positiveIncidence
    (Finset.mem_union_left _ form.positive_mem)
  obtain ⟨hn_sub, hn_size⟩ := htriangle form.row form.row_mem form.negativeIncidence
    (Finset.mem_union_right _ form.negative_mem)
  obtain ⟨c, hc, hp⟩ := triangle_at_edge hp_sub hrow_size hp_size
  obtain ⟨d, hd, hn⟩ := triangle_at_edge hn_sub hrow_size hn_size
  have hcd : c ≠ d := by
    intro h
    exact form.incidences_distinct (by rw [hp, hn, h])
  have hac : a ≠ c := Ne.symm (fun h => hc (by simp [hrow, h]))
  have hbc : b ≠ c := Ne.symm (fun h => hc (by simp [hrow, h]))
  have had : a ≠ d := Ne.symm (fun h => hd (by simp [hrow, h]))
  have hbd : b ≠ d := Ne.symm (fun h => hd (by simp [hrow, h]))
  refine ⟨form, a, b, c, d, hrow, hp.trans (by rw [hrow]), hn.trans (by rw [hrow]), ?_, ?_⟩
  · ext x
    simp only [hp, hn, Finset.mem_inter, Finset.mem_insert]
    exact ⟨fun ⟨h₁, h₂⟩ => h₁.elim
        (fun hxc => h₂.elim (fun hxd => (hcd (hxc.symm.trans hxd)).elim) id) id,
      fun h => ⟨Or.inr h, Or.inr h⟩⟩
  · have pair_ne {x y z w : Vertex} (hxz : x ≠ z) (hxw : x ≠ w) :
        ({x, y} : Finset Vertex) ≠ {z, w} := by
      intro h
      have hmem : x ∈ ({z, w} : Finset Vertex) := by rw [← h]; exact Finset.mem_insert_self _ _
      simpa [hxz, hxw] using hmem
    have h₁ : ({a,c} : Finset Vertex) ≠ {c,b} := pair_ne hac hab
    have h₂ : ({a,c} : Finset Vertex) ≠ {b,d} := pair_ne hab had
    have h₃ : ({a,c} : Finset Vertex) ≠ {d,a} := by
      rw [Finset.pair_comm a c]
      exact pair_ne hcd hac.symm
    have h₄ : ({c,b} : Finset Vertex) ≠ {b,d} := pair_ne hbc.symm hcd
    have h₅ : ({c,b} : Finset Vertex) ≠ {d,a} := pair_ne hcd hac.symm
    have h₆ : ({b,d} : Finset Vertex) ≠ {d,a} := pair_ne hbd hab.symm
    have htail : ({b,d} : Finset Vertex) ∉ ({ {d,a} } : Finset (Finset Vertex)) := by simpa
    have hmiddle : ({c,b} : Finset Vertex) ∉ ({ {b,d}, {d,a} } : Finset (Finset Vertex)) := by
      simp [h₄, h₅]
    have hhead : ({a,c} : Finset Vertex) ∉ ({ {c,b}, {b,d}, {d,a} } : Finset (Finset Vertex)) := by
      simp [h₁, h₂, h₃]
    rw [Finset.card_insert_of_notMem hhead, Finset.card_insert_of_notMem hmiddle,
      Finset.card_insert_of_notMem htail, Finset.card_singleton]

/-- The two cancelled triangles carry a unit circulation around the four
remaining sides. The orientation is opposite to the positive triangle's
coefficient on the common diagonal. -/
theorem loss_two_oriented_quadrilateral {Vertex : Type*} [DecidableEq Vertex]
    (rows occupied : Finset (Finset Vertex))
    (positive negative : Finset Vertex → Finset (Finset Vertex))
    (flow : Finset Vertex → Vertex → Vertex → ℤ)
    (hdisjoint : ∀ edge ∈ rows, Disjoint (positive edge) (negative edge))
    (hoccupied : ∀ edge ∈ occupied, Monochromatic (positive edge) (negative edge))
    (hedge : ∀ edge ∈ rows, edge.card = 2)
    (htriangle : ∀ edge ∈ rows, ∀ triangle ∈ positive edge ∪ negative edge,
      edge ⊆ triangle ∧ triangle.card = 3)
    (hskew : ∀ t x y, flow t y x = -flow t x y)
    (hclosed : ∀ t x, (∑ y ∈ t, flow t x y) = 0)
    (hsupport : ∀ t x y, y ∉ t → flow t x y = 0)
    (hdiagonal : ∀ a b : Vertex, a ≠ b → ({a, b} : Finset Vertex) ∈ rows →
      ∀ p ∈ positive {a, b}, ∀ n ∈ negative {a, b},
        flow n a b = -flow p a b ∧ (flow p a b = 1 ∨ flow p a b = -1))
    (hloss : (∑ edge ∈ rows, ((positive edge).card + (negative edge).card)) =
      (∑ edge ∈ rows, (signedRowMass (positive edge) (negative edge)).natAbs) + 2) :
    ∃ form : LossTwoNormalForm rows occupied positive negative,
      ∃ a b c d : Vertex,
        form.row = {a, b} ∧
        form.positiveIncidence = {c, a, b} ∧
        form.negativeIncidence = {d, a, b} ∧
        form.positiveIncidence ∩ form.negativeIncidence = form.row ∧
        ({ {a, c}, {c, b}, {b, d}, {d, a} } : Finset (Finset Vertex)).card = 4 ∧
        let total := fun x y => flow form.positiveIncidence x y + flow form.negativeIncidence x y
        let phase := -flow form.positiveIncidence a b
        (phase = 1 ∨ phase = -1) ∧ total a b = 0 ∧
        total a c = phase ∧ total c b = phase ∧ total b d = phase ∧ total d a = phase := by
  obtain ⟨form, a, b, c, d, hr, hp, hn, hi, h4⟩ :=
    loss_two_triangle_quadrilateral rows occupied positive negative
      hdisjoint hoccupied hedge htriangle hloss
  have hab : a ≠ b := Finset.card_pair_eq_two_iff.mp (by simpa only [← hr] using hedge form.row form.row_mem)
  have hc : c ∉ form.row := by
    intro hm
    have heq : form.positiveIncidence = form.row := by
      rw [hp, ← hr, Finset.insert_eq_of_mem hm]
    have hsize := (htriangle form.row form.row_mem form.positiveIncidence
      (Finset.mem_union_left _ form.positive_mem)).2
    rw [heq, hedge form.row form.row_mem] at hsize
    omega
  have hd : d ∉ form.row := by
    intro hm
    have heq : form.negativeIncidence = form.row := by
      rw [hn, ← hr, Finset.insert_eq_of_mem hm]
    have hsize := (htriangle form.row form.row_mem form.negativeIncidence
      (Finset.mem_union_right _ form.negative_mem)).2
    rw [heq, hedge form.row form.row_mem] at hsize
    omega
  have hcd : c ≠ d := by
    intro heq
    exact form.incidences_distinct (by rw [hp, hn, heq])
  have hzero (t : Finset Vertex) (x : Vertex) : flow t x x = 0 := by
    have hz := hskew t x x
    omega
  have hp_a := hclosed form.positiveIncidence a
  have hp_b := hclosed form.positiveIncidence b
  have hn_a := hclosed form.negativeIncidence a
  have hn_b := hclosed form.negativeIncidence b
  have hn_c : c ∉ form.negativeIncidence := by simpa [hn, hcd, ← hr] using hc
  have hp_d : d ∉ form.positiveIncidence := by simpa [hp, hcd.symm, ← hr] using hd
  have hrow_mem := form.row_mem
  have hp_mem := form.positive_mem
  have hn_mem := form.negative_mem
  rw [hr] at hrow_mem hp_mem hn_mem
  obtain ⟨hdiag, hunit⟩ := hdiagonal a b hab hrow_mem _ hp_mem _ hn_mem
  have hsum (t : Finset Vertex) {v : Vertex} (hv : v ∉ form.row)
      (ht : t = insert v form.row) (x : Vertex) :
      (∑ y ∈ t, flow t x y) = flow t x v + flow t x a + flow t x b := by
    let value := flow t x
    change (∑ y ∈ t, value y) = value v + value a + value b
    rw [ht, Finset.sum_insert hv, hr, Finset.sum_insert (by simpa using hab),
      Finset.sum_singleton, add_assoc]
  have hpa := hsum form.positiveIncidence hc (hp.trans (by rw [hr])) a
  have hpb := hsum form.positiveIncidence hc (hp.trans (by rw [hr])) b
  have hna := hsum form.negativeIncidence hd (hn.trans (by rw [hr])) a
  have hnb := hsum form.negativeIncidence hd (hn.trans (by rw [hr])) b
  rw [hpa, hzero] at hp_a
  rw [hpb, hzero, hskew _ a b] at hp_b
  rw [hna, hzero] at hn_a
  rw [hnb, hzero, hskew _ a b] at hn_b
  refine ⟨form, a, b, c, d, hr, hp, hn, hi, h4, ?_⟩
  dsimp
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
  · rw [hsupport _ _ _ hn_c]
    omega
  · rw [hskew _ b c, hskew _ b c, hsupport _ _ _ hn_c]
    omega
  · rw [hsupport _ _ _ hp_d]
    omega
  · rw [hskew _ a d, hskew _ a d, hsupport _ _ _ hp_d]
    omega

end DecidableEquality

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.SignedIncidenceCancellation
