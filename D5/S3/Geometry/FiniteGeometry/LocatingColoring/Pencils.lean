/- GID: D5/S3/Geometry/FiniteGeometry/LocatingColoring/Pencils
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/LocatingColoring/Pencils
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Separating point profiles by a finite pencil count. -/

module

public import Mathlib.Combinatorics.Configuration
public import Mathlib.Data.Nat.Log

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-! # Line colors distinguishing points of a finite projective plane -/

@[expose] public section

namespace D5.S3.Geometry.FiniteGeometry.LocatingColoring

open Configuration Configuration.ProjectivePlane Finset
open Function

set_option autoImplicit false

noncomputable section

variable {P L : Type*} [Membership P L] [ProjectivePlane P L]

/-- The set of colors on the lines incident with a point. -/
def lineColorProfile {C : Type*} (color : L → C) (x : P) : Set C :=
  {c | ∃ l : L, x ∈ l ∧ color l = c}

private def center (B l : L) (hl : l ≠ B) : {b : P // b ∈ B} :=
  ⟨HasPoints.mkPoint hl, (HasPoints.mkPoint_ax hl).2⟩

private theorem center_eq {B l : L} (hl : l ≠ B) (b : {b : P // b ∈ B})
    (hb : b.val ∈ l) : center B l hl = b :=
  Subtype.ext ((Nondegenerate.eq_or_eq (HasPoints.mkPoint_ax hl).1 hb
    (HasPoints.mkPoint_ax hl).2 b.2).resolve_right hl)

private theorem pencil_card [Finite P] [Finite L] (B : L) (b : {b : P // b ∈ B}) :
    Nat.card {l : L // b.val ∈ l ∧ l ≠ B} = order P L := by
  classical
  let := Fintype.ofFinite L
  rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun l : L => b.val ∈ l) (· ≠ B)),
    Nat.card_eq_fintype_card, Fintype.card_subtype_compl
      (fun l : {l : L // b.val ∈ l} => l.val = B),
    ← Nat.card_eq_fintype_card]
  change lineCount L b.val - _ = _
  rw [lineCount_eq]
  have hs : Fintype.card {l : {l : L // b.val ∈ l} // l.val = B} = 1 := by
    simpa only [Subtype.ext_iff] using
      (Fintype.card_subtype_eq (⟨B, b.2⟩ : {l : L // b.val ∈ l}))
  omega

private def primary {k : ℕ} (B : L) (b : Fin k ↪ {p : P // p ∈ B})
    (ω : L → Bool) (i : Fin k) (x : P) : Prop :=
  ∃ l : L, x ∈ l ∧ (b i).val ∈ l ∧ l ≠ B ∧ ω l = true

/-- Restricting a family of assignments to the complement of a set of coordinates
bounds its size when the restriction is injective. -/
private theorem card_bad_le {L : Type*} [Fintype L] (pivots : Finset L)
    (bad : Finset (L → Bool))
    (recover : ∀ a ∈ bad, ∀ b ∈ bad, (∀ l ∉ pivots, a l = b l) → a = b) :
    bad.card ≤ 2 ^ (Fintype.card L - pivots.card) := by
  classical
  have h := Fintype.card_le_of_injective
    (fun a : bad => fun l : {l : L // l ∉ pivots} => a.val l.val)
    (fun a b hab => Subtype.ext (recover a.val a.2 b.val b.2
      (fun l hl => congrFun hab ⟨l, hl⟩)))
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_subtype_compl (· ∈ pivots)] using h

private theorem exists_primary [Fintype P] [Finite L] {k : ℕ} (B : L)
    (b : Fin (k + 1) ↪ {p : P // p ∈ B})
    (hcount : Fintype.card P ^ 2 < 2 ^ k) :
    ∃ ω : L → Bool, ∀ x y : P, x ∉ B → x ≠ y →
      ∃ i, ¬ (primary B b ω i x ↔ primary B b ω i y) := by
  classical
  let := Fintype.ofFinite L
  let bad (xy : P × P) : Finset (L → Bool) :=
    univ.filter fun ω => xy.1 ∉ B ∧ xy.1 ≠ xy.2 ∧
      ∀ i, primary B b ω i xy.1 ↔ primary B b ω i xy.2
  have hbad (xy : P × P) : (bad xy).card ≤ 2 ^ (Fintype.card L - k) := by
    rcases xy with ⟨x, y⟩
    by_cases hxy : x ∉ B ∧ x ≠ y
    · let join (i : Fin (k + 1)) : L :=
        HasLines.mkLine (ne_of_mem_of_not_mem (b i).2 hxy.1).symm
      have hjoin (i : Fin (k + 1)) : x ∈ join i ∧ (b i).val ∈ join i :=
        HasLines.mkLine_ax (ne_of_mem_of_not_mem (b i).2 hxy.1).symm
      have hne (i : Fin (k + 1)) : join i ≠ B := fun h => hxy.1 (h ▸ (hjoin i).1)
      have huniq (i : Fin (k + 1)) {l : L} (hx : x ∈ l) (hb : (b i).val ∈ l) : l = join i :=
        (Nondegenerate.eq_or_eq hx hb (hjoin i).1 (hjoin i).2).resolve_left
          (ne_of_mem_of_not_mem (b i).2 hxy.1).symm
      have hinj : Injective join := by
        intro i j hij
        apply b.injective
        exact (center_eq (hne i) (b i) (hjoin i).2).symm.trans
          (center_eq (hne i) (b j) (hij ▸ (hjoin j).2))
      let good : Finset (Fin (k + 1)) := univ.filter fun i => y ∉ join i
      have hcompl : goodᶜ.card ≤ 1 := by
        apply Finset.card_le_one_iff.mpr
        intro i j hi hj
        have hyi : y ∈ join i := by simpa [good] using hi
        have hyj : y ∈ join j := by simpa [good] using hj
        exact hinj ((Nondegenerate.eq_or_eq (hjoin i).1 hyi (hjoin j).1 hyj).resolve_left hxy.2)
      let pivots := good.image join
      have hpivots : k ≤ pivots.card := by
        rw [Finset.card_compl, Fintype.card_fin] at hcompl
        rw [Finset.card_image_of_injective _ hinj]
        omega
      have hsee (ω : L → Bool) (i : Fin (k + 1)) : primary B b ω i x ↔ ω (join i) = true := by
        constructor
        · rintro ⟨l, hx, hb, _, hw⟩
          rwa [huniq i hx hb] at hw
        · exact fun hw => ⟨join i, (hjoin i).1, (hjoin i).2, hne i, hw⟩
      have hbound := card_bad_le pivots (bad (x, y)) (by
        intro a ha d hd hagree
        have ha' := (mem_filter.mp ha).2.2.2
        have hd' := (mem_filter.mp hd).2.2.2
        funext l
        by_cases hl : l ∈ pivots
        · obtain ⟨i, _, rfl⟩ := mem_image.mp hl
          have hy (t : L) (hyt : y ∈ t) : t ∉ pivots := by
            intro ht
            obtain ⟨j, hj, rfl⟩ := mem_image.mp ht
            exact (mem_filter.mp hj).2 hyt
          have transfer : primary B b a i y ↔ primary B b d i y := by
            constructor
            · rintro ⟨t, hyt, hb, ht, hbit⟩
              exact ⟨t, hyt, hb, ht, hagree t (hy t hyt) ▸ hbit⟩
            · rintro ⟨t, hyt, hb, ht, hbit⟩
              exact ⟨t, hyt, hb, ht, (hagree t (hy t hyt)).symm ▸ hbit⟩
          exact Bool.eq_iff_iff.mpr
            ((hsee a i).symm.trans ((ha' i).trans (transfer.trans
              ((hd' i).symm.trans (hsee d i)))))
        · exact hagree l hl)
      exact hbound.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hpivots _))
    · rw [show bad (x, y) = ∅ from Finset.filter_eq_empty_iff.mpr
        (fun _ _ h => hxy ⟨h.1, h.2.1⟩)]
      simp
  have hk : k ≤ Fintype.card L := by
    have hc := Fintype.card_le_of_injective b b.injective
    rw [Fintype.card_fin] at hc
    have hs := Fintype.card_le_of_injective _ (@Subtype.val_injective P (· ∈ B))
    have hp := card_points_eq_card_lines P L
    omega
  let forbidden := (univ : Finset (P × P)).biUnion bad
  have hlt : forbidden.card < Fintype.card (L → Bool) := calc
    _ ≤ ∑ xy : P × P, (bad xy).card := card_biUnion_le
    _ ≤ ∑ _xy : P × P, 2 ^ (Fintype.card L - k) :=
      sum_le_sum fun xy _ => hbad xy
    _ = Fintype.card P ^ 2 * 2 ^ (Fintype.card L - k) := by simp [pow_two]
    _ < 2 ^ k * 2 ^ (Fintype.card L - k) :=
      Nat.mul_lt_mul_of_pos_right hcount (by positivity)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hk, Fintype.card_fun, Fintype.card_bool]
  obtain ⟨ω, _, hω⟩ := exists_mem_notMem_of_card_lt_card (s := forbidden)
    (t := univ) (by simpa using hlt)
  refine ⟨ω, fun x y hx hxy => ?_⟩
  by_contra! h
  exact hω (mem_biUnion.mpr ⟨(x, y), mem_univ _, mem_filter.mpr
    ⟨mem_univ _, hx, hxy, h⟩⟩)

/-- Primary pencil markers separate pairs involving an off-base point.
Binary words on the pencils without primary markers separate the base points. -/
theorem exists_injective_lineColorProfile [Finite P] [Finite L] {h : ℕ}
    (hcenters : 4 * h + 1 ≤ order P L + 1) (hpencil : h ≤ order P L)
    (hwords : order P L + 1 ≤ 2 ^ h) :
    ∃ color : L → Option (Fin (4 * h + 1) ⊕ Fin h),
      Injective (lineColorProfile (P := P) color) := by
  classical
  let := Fintype.ofFinite P
  obtain ⟨_, _, _, B, _, _, _⟩ := ProjectivePlane.exists_config (P := P) (L := L)
  let Base := {p : P // p ∈ B}
  have hbase : Nat.card Base = order P L + 1 := pointCount_eq P B
  obtain ⟨b⟩ : Nonempty (Fin (4 * h + 1) ↪ Base) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hbase]
    exact hcenters
  have hcount : Fintype.card P ^ 2 < 2 ^ (4 * h) := by
    have hn : Fintype.card P < (order P L + 1) ^ 2 := by
      rw [card_points P L]
      have hq := one_lt_order P L
      nlinarith
    calc
      _ < ((order P L + 1) ^ 2) ^ 2 := Nat.pow_lt_pow_left hn (by decide)
      _ = (order P L + 1) ^ 4 := by rw [← pow_mul]
      _ ≤ (2 ^ h) ^ 4 := Nat.pow_le_pow_left hwords 4
      _ = _ := by rw [← pow_mul, Nat.mul_comm h 4]
  obtain ⟨ω, hω⟩ := exists_primary B b hcount
  obtain ⟨code⟩ : Nonempty (Base ↪ (Fin h → Bool)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [← Nat.card_eq_fintype_card (α := Base), hbase]
    simpa using hwords
  let := Fintype.ofFinite L
  have pickExists (z : Base) : Nonempty (Fin h ↪ {l : L // z.val ∈ l ∧ l ≠ B}) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, pencil_card B z]
    exact hpencil
  let pick (z : Base) := (pickExists z).some
  let active (z : Base) : Prop := ∃ i, primary B b ω i z.val
  let marked (l : L) : Fin (4 * h + 1) ⊕ Fin h → Prop
    | .inl i => (b i).val ∈ l ∧ l ≠ B ∧ ω l = true
    | .inr j => ∃ z : Base, ¬active z ∧ (pick z j).val = l ∧ code z j = true
  have single (l : L) (c d) (hc : marked l c) (hd : marked l d) : c = d := by
    cases c with
    | inl i =>
      rcases hc with ⟨hi, hne, hbit⟩
      cases d with
      | inl j =>
        rcases hd with ⟨hj, _, _⟩
        exact congrArg Sum.inl (b.injective
          ((center_eq hne (b i) hi).symm.trans (center_eq hne (b j) hj)))
      | inr j =>
        obtain ⟨z, hz, rfl, _⟩ := hd
        exact (hz ⟨i, _, (pick z j).2.1, hi, hne, hbit⟩).elim
    | inr j =>
      obtain ⟨z, hz, rfl, _⟩ := hc
      cases d with
      | inl i =>
        rcases hd with ⟨hi, hne, hbit⟩
        exact (hz ⟨i, _, (pick z j).2.1, hi, hne, hbit⟩).elim
      | inr i =>
        obtain ⟨w, _, heq, _⟩ := hd
        have hne := (pick z j).2.2
        have hzw : z = w := (center_eq hne z (pick z j).2.1).symm.trans
          (center_eq hne w (heq ▸ (pick w i).2.1))
        subst w
        exact congrArg Sum.inr ((pick z).injective (Subtype.ext heq.symm))
  let color (l : L) := if e : ∃ c, marked l c then some e.choose else none
  have color_iff (l : L) (c) : color l = some c ↔ marked l c := by
    change (if e : ∃ d, marked l d then some e.choose else none) = some c ↔ _
    by_cases e : ∃ d, marked l d
    · rw [dite_eq_left e, Option.some.injEq]
      exact ⟨fun he => he ▸ e.choose_spec, fun hc => single l _ _ e.choose_spec hc⟩
    · rw [dite_eq_right e]
      constructor
      · intro he
        cases he
      · exact fun hc => (e ⟨c, hc⟩).elim
  have primary_iff (x : P) (i : Fin (4 * h + 1)) :
      some (.inl i) ∈ lineColorProfile color x ↔ primary B b ω i x := by
    change (∃ l, x ∈ l ∧ color l = some (.inl i)) ↔ _
    simp only [color_iff, marked, primary]
  have auxiliary_iff (z : Base) (j : Fin h) :
      some (.inr j) ∈ lineColorProfile color z.val ↔ ¬active z ∧ code z j = true := by
    change (∃ l : L, z.val ∈ l ∧ color l = some (.inr j)) ↔ _
    simp only [color_iff, marked]
    constructor
    · rintro ⟨l, hl, w, hw, rfl, hbit⟩
      have hne := (pick w j).2.2
      have hzw : z = w := (center_eq hne z hl).symm.trans
        (center_eq hne w (pick w j).2.1)
      exact hzw ▸ ⟨hw, hbit⟩
    · rintro ⟨hz, hbit⟩
      exact ⟨_, (pick z j).2.1, z, hz, rfl, hbit⟩
  have primary_unique (z : Base) (i : Fin (4 * h + 1))
      (hz : primary B b ω i z.val) : z = b i := by
    obtain ⟨l, hl, hi, hne, _⟩ := hz
    exact (center_eq hne z hl).symm.trans (center_eq hne (b i) hi)
  have off_base (x y : P) (hx : x ∉ B) (hxy : lineColorProfile color x =
      lineColorProfile color y) : x = y := by
    by_contra hne
    obtain ⟨i, hi⟩ := hω x y hx hne
    exact hi ((primary_iff x i).symm.trans
      ((Set.ext_iff.mp hxy _).trans (primary_iff y i)))
  refine ⟨color, ?_⟩
  intro x y hxy
  by_cases hx : x ∈ B
  · by_cases hy : y ∈ B
    · let z : Base := ⟨x, hx⟩
      let w : Base := ⟨y, hy⟩
      have samePrimary (i : Fin (4 * h + 1)) :
          primary B b ω i z.val ↔ primary B b ω i w.val :=
        (primary_iff x i).symm.trans ((Set.ext_iff.mp hxy _).trans (primary_iff y i))
      by_cases hz : active z
      · obtain ⟨i, hi⟩ := hz
        exact congrArg Subtype.val
          ((primary_unique z i hi).trans (primary_unique w i ((samePrimary i).mp hi)).symm)
      · have hw : ¬active w := fun ⟨i, hi⟩ => hz ⟨i, (samePrimary i).mpr hi⟩
        suffices hzw : z = w from congrArg Subtype.val hzw
        apply code.injective
        funext j
        apply Bool.eq_iff_iff.mpr
        have hj : some (.inr j) ∈ lineColorProfile color z.val ↔
            some (.inr j) ∈ lineColorProfile color w.val := Set.ext_iff.mp hxy _
        rwa [auxiliary_iff, auxiliary_iff, and_iff_right hz, and_iff_right hw] at hj
    · exact (off_base y x hy hxy.symm).symm
  · exact off_base x y hx hxy

end

end D5.S3.Geometry.FiniteGeometry.LocatingColoring
