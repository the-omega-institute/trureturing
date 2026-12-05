/- GID: D5/S3/Combinatorics/Poset/LinearExtensionInversionClassification
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/LinearExtensionInversionClassification
   mirror-E: none(waiver:general-structural-theorem)
   anchors: [D5/L/Hamming/andornolacina2026linearextensions]
   utility: kind=none
   digest: Classify weak-inversion orders by acyclic assignments on at most three incomparable pairs. -/

import Mathlib.Order.Extension.Linear
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.InformationTheory.Hamming
import Mathlib.Combinatorics.SimpleGraph.Metric

set_option autoImplicit false

open Relation

namespace D5.S3.Combinatorics.Poset.LinearExtensionInversionClassification

universe u
variable {α : Type u} [PartialOrder α]

/-- A strict total order extending the strict order of the given poset. -/
structure Extension (α : Type u) [PartialOrder α] where
  precedes : α → α → Prop
  irrefl : ∀ a, ¬ precedes a a
  trans : ∀ {a b c}, precedes a b → precedes b c → precedes a c
  total : ∀ {a b}, a ≠ b → precedes a b ∨ precedes b a
  extendsOrder : ∀ {a b}, a < b → precedes a b

namespace Extension

private theorem asymm (E : Extension α) {a b : α} (h : E.precedes a b) :
    ¬ E.precedes b a := fun h' => E.irrefl a (E.trans h h')

private theorem ne (E : Extension α) {a b : α} (h : E.precedes a b) : a ≠ b :=
  fun eq => E.irrefl a (eq ▸ h)

private theorem extensionality {E F : Extension α}
    (h : ∀ a b, E.precedes a b ↔ F.precedes a b) : E = F := by
  cases E
  cases F
  congr
  exact funext₂ fun a b => propext (h a b)

private theorem of_acyclic (r : α → α → Prop)
    (hc : ∀ a, ¬ TransGen r a a) (hp : ∀ {a b}, a < b → r a b) :
    ∃ E : Extension α, ∀ {a b}, r a b → E.precedes a b := by
  let horder : IsPartialOrder α (ReflTransGen r) := {
    refl := fun _ => .refl
    trans := fun _ _ _ => ReflTransGen.trans
    antisymm := fun a b hab hba => by
      rcases reflTransGen_iff_eq_or_transGen.mp hab with h | h
      · exact h.symm
      exact (hc a (h.trans_left hba)).elim }
  obtain ⟨s, hs, hsub⟩ := extend_partialOrder (ReflTransGen r)
  let _ := hs
  let E : Extension α :=
    { precedes := fun a b => s a b ∧ a ≠ b
      irrefl := fun _ h => h.2 rfl
      trans := by
        intro a b c hab hbc
        refine ⟨_root_.trans hab.1 hbc.1, fun h => hab.2 ?_⟩
        exact antisymm hab.1 (h ▸ hbc.1)
      total := by
        intro a b hab
        rcases total_of s a b with h | h
        · exact Or.inl ⟨h, hab⟩
        · exact Or.inr ⟨h, hab.symm⟩
      extendsOrder := fun h =>
        ⟨hsub _ _ (.single (hp h)), ne_of_lt h⟩ }
  exact ⟨E, fun {a b} h => ⟨hsub a b (.single h), fun h' => hc a (.single (h' ▸ h))⟩⟩

end Extension

/-- The ambient extension chooses one ordered representative for each unordered incomparable pair. -/
def Coord (A : Extension α) :=
  { p : α × α // A.precedes p.1 p.2 ∧ ¬ p.1 ≤ p.2 ∧ ¬ p.2 ≤ p.1 }

namespace Coord

variable {A : Extension α}

def left (e : Coord A) : α := e.val.1
def right (e : Coord A) : α := e.val.2

private theorem ne (e : Coord A) : e.left ≠ e.right := A.ne e.property.1

private theorem incomparable (e : Coord A) : ¬ e.left ≤ e.right ∧ ¬ e.right ≤ e.left :=
  e.property.2

private theorem eq_of_endpoints {e f : Coord A} (hl : e.left = f.left) (hr : e.right = f.right) :
    e = f := Subtype.ext (Prod.ext hl hr)

private theorem not_swapped {e f : Coord A} (hl : e.left = f.right) (hr : e.right = f.left) :
    False := A.asymm e.property.1 (by
    change A.precedes e.right e.left
    rw [hr, hl]
    exact f.property.1)

private theorem represents {a b : α} (hab : ¬ a ≤ b) (hba : ¬ b ≤ a) :
    ∃ e : Coord A, (e.left = a ∧ e.right = b) ∨ (e.left = b ∧ e.right = a) := by
  have hne : a ≠ b := fun eq => hab (le_of_eq eq)
  rcases A.total hne with h | h
  · exact ⟨⟨(a,b), h, hab, hba⟩, Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨⟨(b,a), h, hba, hab⟩, Or.inr ⟨rfl,rfl⟩⟩

end Coord

section Patterns

variable {A : Extension α} (R : Extension α)

noncomputable def bits (E : Extension α) (e : Coord A) : Bool := by
  classical
  exact decide (E.precedes e.left e.right ≠ R.precedes e.left e.right)

private theorem bits_false_iff (E : Extension α) (e : Coord A) :
    bits R E e = false ↔ (E.precedes e.left e.right ↔ R.precedes e.left e.right) := by
  classical
  simp [bits, eq_iff_iff]

/-- The forward orientation of the representative under the prescribed bit. -/
def forward (b : Bool) (e : Coord A) : Prop := R.precedes e.left e.right ↔ b = false

private theorem forward_bits (E : Extension α) (e : Coord A) :
    forward R (bits R E e) e ↔ E.precedes e.left e.right := by
  rw [forward, bits_false_iff]
  tauto

private theorem precedes_rev_iff (E : Extension α) (e : Coord A) :
    E.precedes e.right e.left ↔ ¬ E.precedes e.left e.right := by
  exact ⟨fun h => E.asymm h, fun hn => (E.total e.ne).resolve_left hn⟩

/-- The selected incomparable orientations. -/
def prescribed (S : Finset (Coord A)) (b : Coord A → Bool) (x y : α) : Prop :=
  ∃ e ∈ S,
    (x = e.left ∧ y = e.right ∧ forward R (b e) e) ∨
    (x = e.right ∧ y = e.left ∧ ¬ forward R (b e) e)

/-- The full relation augmented by the selected incomparable orientations. -/
def augmented (S : Finset (Coord A)) (b : Coord A → Bool) (x y : α) : Prop :=
  x < y ∨ prescribed R S b x y

/-- The vertices of the local test graph. -/
def endpoint (S : Finset (Coord A)) (x : α) : Prop :=
  ∃ e ∈ S, x = e.left ∨ x = e.right

/-- The test on the endpoints of the selected pairs. -/
def Allowed (S : Finset (Coord A)) (b : Coord A → Bool) : Prop :=
  ∀ x, ¬ TransGen (fun a b' => endpoint S a ∧ endpoint S b' ∧ augmented R S b a b') x x

private theorem augmented_iff_on_coord (S : Finset (Coord A)) (b : Coord A → Bool)
    (e : Coord A) :
    augmented R S b e.left e.right ↔ e ∈ S ∧ forward R (b e) e := by
  constructor
  · rintro (h | ⟨f, hf, h | h⟩)
    · exact (e.incomparable.1 h.le).elim
    · have eq := Coord.eq_of_endpoints h.1 h.2.1
      exact eq ▸ ⟨hf, h.2.2⟩
    · exact (Coord.not_swapped h.1 h.2.1).elim
  · rintro ⟨he,h⟩
    exact Or.inr ⟨e,he,Or.inl ⟨rfl,rfl,h⟩⟩

private theorem prescribed_endpoints {S : Finset (Coord A)} {b : Coord A → Bool}
    {x y : α} (h : prescribed R S b x y) : endpoint S x ∧ endpoint S y := by
  rcases h with ⟨e, he, h | h⟩
  · exact ⟨⟨e, he, Or.inl h.1⟩, ⟨e, he, Or.inr h.2.1⟩⟩
  · exact ⟨⟨e, he, Or.inr h.1⟩, ⟨e, he, Or.inl h.2.1⟩⟩

/-- A path between selected endpoints compresses to a path in the local test graph. -/
private theorem compress {S : Finset (Coord A)} {b : Coord A → Bool} {x y : α}
    (h : TransGen (augmented R S b) x y) (hx : endpoint S x) (hy : endpoint S y) :
    TransGen (fun a c => endpoint S a ∧ endpoint S c ∧ augmented R S b a c) x y := by
  let localEdge a c := endpoint S a ∧ endpoint S c ∧ augmented R S b a c
  have splitPath : ∀ {y}, ReflTransGen (augmented R S b) x y →
      ∃ z, endpoint S z ∧ ReflTransGen localEdge x z ∧ (z = y ∨ z < y) := by
    intro y hw
    induction hw with
    | refl => exact ⟨x, hx, .refl, Or.inl rfl⟩
    | @tail m n _ edge ih =>
        obtain ⟨z, hz, hw, hlast⟩ := ih
        rcases edge with h | h
        · exact ⟨z, hz, hw, Or.inr (hlast.elim (· ▸ h) (lt_trans · h))⟩
        · obtain ⟨hm, hn⟩ := prescribed_endpoints R h
          have hp : ReflTransGen localEdge x m := hlast.elim (· ▸ hw)
            (fun hlt => hw.tail ⟨hz, hm, Or.inl hlt⟩)
          exact ⟨n, hn, hp.tail ⟨hm, hn, Or.inr h⟩, Or.inl rfl⟩
  obtain ⟨z, hp, hlast⟩ := TransGen.tail'_iff.mp h
  obtain ⟨w, hw, hwalk, rfl | hlt⟩ := splitPath hp
  · exact .tail' hwalk ⟨hw, hy, hlast⟩
  rcases hlast with he | he
  · exact .tail' hwalk ⟨hw, hy, Or.inl (lt_trans hlt he)⟩
  · have hz := (prescribed_endpoints R he).1
    exact .tail' (hwalk.tail ⟨hw, hz, Or.inl hlt⟩) ⟨hz, hy, Or.inr he⟩

private theorem augmented_acyclic {S : Finset (Coord A)} {b : Coord A → Bool}
    (h : Allowed R S b) : ∀ x, ¬ TransGen (augmented R S b) x x := by
  intro x hc
  have strictOnCycle : ∀ {y}, TransGen (augmented R S b) x y →
      ReflTransGen (augmented R S b) y x → x < y := by
    intro y hp
    induction hp with
    | single edge =>
        intro back
        rcases edge with edge | edge
        · exact edge
        · have hx := (prescribed_endpoints R edge).1
          exact (h x (compress R (.head' (Or.inr edge) back) hx hx)).elim
    | @tail z y head edge ih =>
        intro back
        rcases edge with edge | edge
        · exact lt_trans (ih (back.head (Or.inl edge))) edge
        · have hz := (prescribed_endpoints R edge).1
          exact (h z (compress R (.head' (Or.inr edge) (back.trans head.to_reflTransGen))
            hz hz)).elim
  exact (lt_irrefl x) (strictOnCycle hc .refl)

private theorem bits_eq_iff_forward (E : Extension α) (e : Coord A) (v : Bool) :
    bits R E e = v ↔ (E.precedes e.left e.right ↔ forward R v e) := by
  have h := forward_bits R E e
  cases hv : bits R E e <;> cases v <;> simp_all [forward]
  tauto

/-- A pattern passes the endpoint test exactly when it is the restriction of an extension. -/
theorem allowed_iff_extension (S : Finset (Coord A)) (b : Coord A → Bool) :
    Allowed R S b ↔ ∃ E : Extension α, ∀ e ∈ S, bits R E e = b e := by
  constructor
  · intro h
    obtain ⟨E, hE⟩ := Extension.of_acyclic (augmented R S b) (augmented_acyclic R h)
      (fun lt => Or.inl lt)
    refine ⟨E, fun e he => (bits_eq_iff_forward R E e (b e)).2 ⟨?_, ?_⟩⟩
    · intro hpre
      by_contra hn
      exact E.asymm hpre (hE (Or.inr ⟨e, he, Or.inr ⟨rfl, rfl, hn⟩⟩))
    · exact fun hf => hE ((augmented_iff_on_coord R S b e).2 ⟨he, hf⟩)
  · rintro ⟨E, hE⟩ x hx
    have hsub : (fun a c => endpoint S a ∧ endpoint S c ∧ augmented R S b a c) ≤ E.precedes := by
      intro a c hed
      rcases hed.2.2 with hc | ⟨e, he, hf | hr⟩
      · exact E.extendsOrder hc
      · rw [hf.1, hf.2.1]
        exact (bits_eq_iff_forward R E e _ |>.1 (hE e he)).2 hf.2.2
      · rw [hr.1, hr.2.1, precedes_rev_iff]
        exact fun hpre => hr.2.2 ((bits_eq_iff_forward R E e _ |>.1 (hE e he)).1 hpre)
    let _ : IsTrans α E.precedes := ⟨fun _ _ _ => E.trans⟩
    have path := TransGen.mono hsub _ _ hx
    rw [transGen_eq_self] at path
    exact E.irrefl x path


instance [Finite α] : Finite (Coord A) := by unfold Coord; infer_instance

noncomputable instance [Finite α] : Fintype (Coord A) := Fintype.ofFinite _

private theorem bits_injective : Function.Injective (bits (A := A) R) := by
  intro E F hEF
  apply Extension.extensionality
  intro x y
  by_cases heq : x = y
  · subst y
    exact iff_of_false (E.irrefl _) (F.irrefl _)
  by_cases hxy : x ≤ y
  · exact iff_of_true (E.extendsOrder (lt_of_le_of_ne hxy heq))
      (F.extendsOrder (lt_of_le_of_ne hxy heq))
  by_cases hyx : y ≤ x
  · exact iff_of_false (E.asymm (E.extendsOrder (lt_of_le_of_ne hyx (Ne.symm heq))))
      (F.asymm (F.extendsOrder (lt_of_le_of_ne hyx (Ne.symm heq))))
  obtain ⟨e, h | h⟩ := Coord.represents (A := A) hxy hyx
  · rw [← h.1, ← h.2]
    rw [← forward_bits R E e, ← forward_bits R F e, hEF]
  · rw [← h.1, ← h.2, precedes_rev_iff, precedes_rev_iff]
    rw [← forward_bits R E e, ← forward_bits R F e, hEF]

private theorem full_edge_support [Finite α] (b : Coord A → Bool) {x y : α}
    (h : augmented R Finset.univ b x y) :
    ∃ S : Finset (Coord A), S.card ≤ 1 ∧
      ∀ E : Extension α, (∀ e ∈ S, bits R E e = b e) → E.precedes x y := by
  classical
  rcases h with h | ⟨e, _, hf | hr⟩
  · exact ⟨∅, by simp, fun E _ => E.extendsOrder h⟩
  · refine ⟨{e}, by simp, fun E hE => ?_⟩
    rw [hf.1, hf.2.1]
    exact ((bits_eq_iff_forward R E e _).1 (hE e (by simp))).2 hf.2.2
  · refine ⟨{e}, by simp, fun E hE => ?_⟩
    rw [hr.1, hr.2.1, precedes_rev_iff]
    exact fun hpre => hr.2.2 (((bits_eq_iff_forward R E e _).1 (hE e (by simp))).1 hpre)

/-- The full assignments passing every test on at most three pairs are exactly the extensions. -/
theorem three_tests_iff [Finite α] (b : Coord A → Bool) :
    (∀ S : Finset (Coord A), S.card ≤ 3 → Allowed R S b) ↔
      ∃ E : Extension α, bits R E = b := by
  classical
  constructor
  · intro tests
    let orient := augmented R Finset.univ b
    have hasym : ∀ {x y}, orient x y → ¬ orient y x := by
      intro x y hxy hyx
      obtain ⟨S, hS, hs⟩ := full_edge_support R b hxy
      obtain ⟨T, hT, ht⟩ := full_edge_support R b hyx
      have hcard : (S ∪ T).card ≤ 3 := by
        have := Finset.card_union_le S T
        omega
      obtain ⟨E, hE⟩ := (allowed_iff_extension R _ b).1 (tests _ hcard)
      exact E.asymm (hs E (fun e he => hE e (by simp [he])))
        (ht E (fun e he => hE e (by simp [he])))
    have htotal : ∀ {x y}, x ≠ y → orient x y ∨ orient y x := by
      intro x y hne
      by_cases hxy : x ≤ y
      · exact Or.inl (Or.inl (lt_of_le_of_ne hxy hne))
      by_cases hyx : y ≤ x
      · exact Or.inr (Or.inl (lt_of_le_of_ne hyx hne.symm))
      obtain ⟨e, he⟩ := Coord.represents (A := A) hxy hyx
      have h : orient e.left e.right ∨ orient e.right e.left :=
        (em (forward R (b e) e)).imp
          (fun h => Or.inr ⟨e, by simp, Or.inl ⟨rfl, rfl, h⟩⟩)
          (fun h => Or.inr ⟨e, by simp, Or.inr ⟨rfl, rfl, h⟩⟩)
      rcases he with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> rw [hl, hr] at h
      · exact h
      · exact h.symm
    have htrans : ∀ {x y z}, orient x y → orient y z → orient x z := by
      intro x y z hxy hyz
      have no_triangle : ¬ orient z x := by
        intro hzx
        obtain ⟨S, hS, hs⟩ := full_edge_support R b hxy
        obtain ⟨T, hT, ht⟩ := full_edge_support R b hyz
        obtain ⟨U, hU, hu⟩ := full_edge_support R b hzx
        have hcard : ((S ∪ T) ∪ U).card ≤ 3 := by
          have := Finset.card_union_le (S ∪ T) U
          have := Finset.card_union_le S T
          omega
        obtain ⟨E, hE⟩ := (allowed_iff_extension R _ b).1 (tests _ hcard)
        have hxy' := hs E (fun e he => hE e (by simp [he]))
        have hyz' := ht E (fun e he => hE e (by simp [he]))
        have hzx' := hu E (fun e he => hE e (by simp [he]))
        exact E.asymm (E.trans hxy' hyz') hzx'
      have hne : x ≠ z := by
        intro eq
        subst z
        exact hasym hxy hyz
      exact (htotal hne).resolve_right no_triangle
    let E : Extension α :=
      { precedes := orient
        irrefl := fun x h => hasym (x := x) h h
        trans := htrans
        total := htotal
        extendsOrder := Or.inl }
    refine ⟨E, funext fun e => (bits_eq_iff_forward R E e _).2 ?_⟩
    exact (augmented_iff_on_coord R Finset.univ b e).trans (by simp)
  · rintro ⟨E, rfl⟩ S _
    exact (allowed_iff_extension R S _).2 ⟨E, fun _ _ => rfl⟩

end Patterns
section Swaps

variable [Finite α]
variable {A : Extension α}

private def OrderView (_E : Extension α) := α

private noncomputable instance Extension.linearOrder (E : Extension α) : LinearOrder (OrderView E) := by
  classical
  refine
    { le := fun x y => x = y ∨ E.precedes x y
      lt := E.precedes
      le_refl := fun _ => Or.inl rfl
      le_trans := ?_
      le_antisymm := ?_
      le_total := ?_
      lt_iff_le_not_ge := ?_
      toDecidableLE := Classical.decRel _
      toDecidableEq := Classical.decEq _
      toDecidableLT := Classical.decRel _ }
  · intro x y z hxy hyz
    rcases hxy with rfl | hxy
    · exact hyz
    rcases hyz with rfl | hyz
    · exact Or.inr hxy
    exact Or.inr (E.trans hxy hyz)
  · intro x y
    exact ⟨fun h => ⟨Or.inr h, fun hn => hn.elim (E.ne h ∘ Eq.symm) (E.asymm h)⟩,
      fun ⟨h, hn⟩ => h.elim (fun eq => (hn (Or.inl eq.symm)).elim) id⟩
  · intro x y hxy hyx
    rcases hxy with h | h
    · exact h
    exact (hyx.elim (E.ne h ∘ Eq.symm) (E.asymm h)).elim
  · intro x y
    by_cases h : x = y
    · exact Or.inl (Or.inl h)
    exact (E.total h).imp Or.inr Or.inr

private theorem has_adjacent_reversal {E F : Extension α} (h : E ≠ F) :
    ∃ x y, E.precedes x y ∧ (∀ z, E.precedes x z → ¬ E.precedes z y) ∧ F.precedes y x := by
  classical
  let _ : Finite (OrderView E) := ‹Finite α›
  let _ : LocallyFiniteOrder (OrderView E) :=
    LocallyFiniteOrder.ofFiniteIcc (fun _ _ => Set.toFinite _)
  by_contra! hn
  have hCov : ∀ {x y : OrderView E}, x ⋖ y → F.precedes x y := by
    intro x y hc
    have hxy : E.precedes x y := hc.1
    exact (F.total (E.ne hxy)).resolve_right
      (hn x y hxy (fun z => fun hz => @hc.2 z hz))
  have hchain : ∀ {x y : OrderView E}, TransGen (· ⋖ ·) x y → F.precedes x y := by
    intro x y reach
    induction reach with
    | single h => exact hCov h
    | tail _ h ih => exact F.trans ih (hCov h)
  have hsub : ∀ {x y}, E.precedes x y → F.precedes x y :=
    fun {x y} hxy => by
      have hl : @LT.lt (OrderView E) _ x y := hxy
      exact hchain (transGen_covBy_of_lt hl)
  apply h
  apply Extension.extensionality
  intro x y
  refine ⟨hsub, fun hf => ?_⟩
  exact (E.total (F.ne hf)).resolve_right (fun he => F.asymm hf (hsub he))

omit [Finite α] in
private theorem incomparable_of_reversal {E F : Extension α} {a b : α}
    (h : E.precedes a b) (h' : F.precedes b a) : ¬ a ≤ b ∧ ¬ b ≤ a := by
  exact ⟨fun hab => F.asymm h' (F.extendsOrder (lt_of_le_of_ne hab (E.ne h))),
    fun hba => E.asymm h (E.extendsOrder (lt_of_le_of_ne hba (E.ne h).symm))⟩

/-- Reverse adjacent incomparable elements, retaining every other comparison. -/
private def flip (E F : Extension α) {a b : α}
    (hab : E.precedes a b) (hAdj : ∀ z, E.precedes a z → ¬ E.precedes z b)
    (hba : F.precedes b a) : Extension α := by
  classical
  have hne := E.ne hab
  have hInc := incomparable_of_reversal hab hba
  let rel x y := (x = b ∧ y = a) ∨ (E.precedes x y ∧ ¬ (x = a ∧ y = b))
  refine ⟨rel, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases hx with ⟨rfl, heq⟩ | ⟨hn, _⟩
    · exact hne heq.symm
    · exact E.irrefl x hn
  · intro x y z hxy hyz
    rcases hxy with ⟨rfl, rfl⟩ | ⟨hxy, hxy'⟩ <;>
      rcases hyz with ⟨h1, h2⟩ | ⟨hyz, hyz'⟩
    · exact (hne h1).elim
    · have hz : x ≠ z := fun hz => hyz' ⟨rfl, hz.symm⟩
      have hbz := (E.total hz).resolve_right (hAdj z hyz)
      exact Or.inr ⟨hbz, fun he => hne he.1.symm⟩
    · subst y
      subst z
      have hx : x ≠ a := fun hx => hxy' ⟨hx, rfl⟩
      have hxa := (E.total hx).resolve_right (fun ha => hAdj x ha hxy)
      exact Or.inr ⟨hxa, fun he => hx he.1⟩
    · refine Or.inr ⟨E.trans hxy hyz, ?_⟩
      rintro ⟨rfl, rfl⟩
      exact hAdj y hxy hyz
  · intro x y hxy
    rcases E.total hxy with h | h
    · by_cases q : x = a ∧ y = b
      · exact Or.inr (Or.inl ⟨q.2, q.1⟩)
      · exact Or.inl (Or.inr ⟨h, q⟩)
    · by_cases q : y = a ∧ x = b
      · exact Or.inl (Or.inl ⟨q.2, q.1⟩)
      · exact Or.inr (Or.inr ⟨h, q⟩)
  · intro x y h
    refine Or.inr ⟨E.extendsOrder h, ?_⟩
    rintro ⟨rfl, rfl⟩
    exact hInc.1 h.le

omit [Finite α] in
private theorem flip_other (R : Extension α) {E F : Extension α} {a b : α}
    (hab : E.precedes a b) (hAdj : ∀ z, E.precedes a z → ¬ E.precedes z b)
    (hba : F.precedes b a) {e f : Coord A}
    (he : (e.left = a ∧ e.right = b) ∨ (e.left = b ∧ e.right = a))
    (hf : f ≠ e) : bits R (flip E F hab hAdj hba) f = bits R E f := by
  apply (bits_eq_iff_forward R _ f _).2
  rw [forward_bits]
  change ((f.left = b ∧ f.right = a) ∨
      (E.precedes f.left f.right ∧ ¬ (f.left = a ∧ f.right = b))) ↔
    E.precedes f.left f.right
  have hforbid : ∀ (x y : α), ((f.left = x ∧ f.right = y) ∧
      ((e.left = x ∧ e.right = y) ∨ (e.left = y ∧ e.right = x))) → False := by
    rintro x y ⟨⟨hfx,hfy⟩, ⟨hex,hey⟩ | ⟨hey,hex⟩⟩
    · exact hf (Coord.eq_of_endpoints (hfx.trans hex.symm) (hfy.trans hey.symm))
    · exact Coord.not_swapped (hfx.trans hex.symm) (hfy.trans hey.symm)
  have h1 : ¬ (f.left = b ∧ f.right = a) :=
    fun h => hforbid b a ⟨h, he.elim Or.inr Or.inl⟩
  have h2 : ¬ (f.left = a ∧ f.right = b) :=
    fun h => hforbid a b ⟨h, he⟩
  simp [h1, h2]

/-- Reversing two adjacent entries changes precisely their mutual comparison. -/
def AdjacentSwap (E F : Extension α) (a b : α) : Prop :=
  E.precedes a b ∧ (∀ z, E.precedes a z → ¬ E.precedes z b) ∧
  ∀ x y, F.precedes x y ↔
    (x = b ∧ y = a) ∨ (E.precedes x y ∧ ¬ (x = a ∧ y = b))

omit [Finite α] in
private theorem swap_changes (R : Extension α) {E F : Extension α} {a b : α}
    (h : AdjacentSwap E F a b) :
    ∃ e : Coord A, ((e.left = a ∧ e.right = b) ∨ (e.left = b ∧ e.right = a)) ∧
      bits R E e ≠ bits R F e ∧
      ∀ f : Coord A, f ≠ e → bits R F f = bits R E f := by
  have hba : F.precedes b a := (h.2.2 b a).2 (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨e, he⟩ := Coord.represents (A := A) (incomparable_of_reversal h.1 hba).1
    (incomparable_of_reversal h.1 hba).2
  refine ⟨e, he, ?_, ?_⟩
  · intro eq
    have hiff : E.precedes e.left e.right ↔ F.precedes e.left e.right := by
      rw [← forward_bits R E e, ← forward_bits R F e, eq]
    rcases he with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rw [hl, hr] at hiff
      exact F.asymm hba (hiff.1 h.1)
    · rw [hl, hr] at hiff
      exact E.asymm h.1 (hiff.2 hba)
  · have hF : F = flip E F h.1 h.2.1 hba := Extension.extensionality h.2.2
    rw [hF]
    exact fun f hf => flip_other R h.1 h.2.1 hba he hf

/-- A first step toward the target changes one disagreement and preserves all other orientations. -/
private theorem step_toward (R : Extension α) {E F : Extension α} (hne : E ≠ F) :
    ∃ (M : Extension α) (e : Coord A),
      (∃ a b, AdjacentSwap E M a b ∧
        ((e.left = a ∧ e.right = b) ∨ (e.left = b ∧ e.right = a))) ∧
      bits R E e ≠ bits R F e ∧ bits R M e = bits R F e ∧
      ∀ f : Coord A, f ≠ e → bits R M f = bits R E f := by
  obtain ⟨a, b, hab, hAdj, hba⟩ := has_adjacent_reversal hne
  let M := flip E F hab hAdj hba
  have hM : M.precedes b a := Or.inl ⟨rfl, rfl⟩
  have hSwap : AdjacentSwap E M a b := ⟨hab, hAdj, fun _ _ => Iff.rfl⟩
  obtain ⟨e, he, hDiff, hOther⟩ := swap_changes (A := A) R hSwap
  have hMatch : bits R M e = bits R F e := by
    apply (bits_eq_iff_forward R M e _).2
    rw [forward_bits]
    rcases he with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rw [hl, hr]
      exact iff_of_false (M.asymm hM) (F.asymm hba)
    · rw [hl, hr]
      exact iff_of_true hM hba
  exact ⟨M, e, ⟨a, b, hSwap, he⟩, fun h => hDiff (h.trans hMatch.symm), hMatch, hOther⟩

end Swaps

section InversionOrder

variable [Finite α] {A : Extension α}

/-- The order on extensions is inclusion of inversions relative to the reference. -/
def Weak (_A _R : Extension α) := Extension α

private abbrev Weak.extension {R : Extension α} (E : Weak A R) : Extension α := E

noncomputable instance {R : Extension α} : PartialOrder (Weak A R) :=
  PartialOrder.lift (fun E : Weak A R => bits (A := A) R E.extension) (bits_injective R)

omit [Finite α] in
private theorem weak_le {R : Extension α} {E F : Weak A R} :
    E ≤ F ↔ ∀ e : Coord A, bits (A := A) R E.extension e ≤ bits (A := A) R F.extension e := Iff.rfl

private theorem hamming_one_iff {ι : Type*} [Fintype ι] (u v : ι → Bool) :
    hammingDist u v = 1 ↔ ∃ e, u e ≠ v e ∧ ∀ f, f ≠ e → u f = v f := by
  classical
  rw [hammingDist, Finset.card_eq_one]
  constructor
  · rintro ⟨e, he⟩
    have mem (f : ι) : u f ≠ v f ↔ f = e := by
      simpa using Finset.ext_iff.1 he f
    exact ⟨e, (mem e).2 rfl, fun f hf => by_contra (fun hn => hf ((mem f).1 hn))⟩
  · rintro ⟨e, he, h⟩
    refine ⟨e, Finset.ext fun f => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hne => by_contra fun hf => hne (h f hf), fun hf => hf ▸ he⟩

private theorem hamming_step {ι : Type*} [Fintype ι] {u v z : ι → Bool} (e : ι)
    (he : u e ≠ z e) (hm : v e = z e)
    (hother : ∀ f, f ≠ e → v f = u f) :
    hammingDist u z = hammingDist v z + 1 := by
  classical
  unfold hammingDist
  have hsets : Finset.univ.filter (fun f => u f ≠ z f) =
      insert e (Finset.univ.filter (fun f => v f ≠ z f)) := by
    ext f
    by_cases hf : f = e
    · subst f
      simp [he]
    · simp [hf, hother f hf]
  rw [hsets, Finset.card_insert_of_notMem]
  simp [hm]

omit [Finite α] in
private theorem eq_of_cover_step {R : Extension α} {E F N : Weak A R} {e : Coord A}
    (hc : E ⋖ F) (hne : bits R E.extension e ≠ bits R F.extension e)
    (hm : bits R N.extension e = bits R F.extension e)
    (hother : ∀ f, f ≠ e → bits (A := A) R N.extension f = bits (A := A) R E.extension f) :
    N = F := by
  have hEN : E ≤ N := weak_le.2 fun f => by
    by_cases hf : f = e
    · subst f
      exact (weak_le.1 hc.1.le e).trans_eq hm.symm
    exact le_of_eq (hother f hf).symm
  have hNF : N ≤ F := weak_le.2 fun f => by
    by_cases hf : f = e
    · subst f
      exact le_of_eq hm
    exact (le_of_eq (hother f hf)).trans (weak_le.1 hc.1.le f)
  have hEN' : E < N := lt_of_le_of_ne hEN (fun h =>
    hne ((congrArg (fun t : Weak A R => bits (A := A) R t.extension e) h).trans hm))
  exact hNF.eq_or_lt.resolve_right (hc.2 hEN')

private theorem covBy_iff_change {R : Extension α} (E F : Weak A R) :
    E ⋖ F ↔ E ≤ F ∧ hammingDist (bits (A := A) R E.extension) (bits (A := A) R F.extension) = 1 := by
  constructor
  · intro hc
    have hne : E.extension ≠ F.extension := hc.1.ne
    obtain ⟨M, e, _, hne, hm, hother⟩ := step_toward (A := A) R hne
    let N : Weak A R := M
    have hNF' := eq_of_cover_step (N := N) hc hne hm hother
    exact ⟨hc.1.le, (hamming_one_iff _ _).2 ⟨e, hne, fun f hf => by
      rw [← hNF']
      exact (hother f hf).symm⟩⟩
  · rintro ⟨hle, hChange⟩
    obtain ⟨e, he, hsame⟩ := (hamming_one_iff _ _).1 hChange
    refine ⟨lt_of_le_of_ne hle (fun h => he (by rw [h])), ?_⟩
    intro Z hEZ hZF
    have same_other : ∀ f, f ≠ e → bits (A := A) R Z.extension f = bits (A := A) R E.extension f :=
      fun f hf => le_antisymm ((weak_le.1 hZF.le f).trans_eq (hsame f hf).symm) (weak_le.1 hEZ.le f)
    classical
    by_cases hz : bits (A := A) R Z.extension e = bits (A := A) R E.extension e
    · exact hEZ.ne (bits_injective (A := A) R (funext fun f =>
        (if hf : f = e then hf.symm ▸ hz else same_other f hf).symm))
    · have hZFbit : bits (A := A) R Z.extension e = bits (A := A) R F.extension e := by
        cases hx : bits (A := A) R E.extension e <;> cases hy : bits (A := A) R Z.extension e <;>
          cases hw : bits (A := A) R F.extension e <;> simp_all
      exact hZF.ne (bits_injective (A := A) R (funext fun f =>
        if hf : f = e then hf.symm ▸ hZFbit else (same_other f hf).trans (hsame f hf)))

/-- An increasing adjacent swap exchanges two elements in increasing reference order. -/
def IncreasingSwap {R : Extension α} (E F : Weak A R) : Prop :=
  ∃ a b, AdjacentSwap E.extension F.extension a b ∧ R.precedes a b

omit [Finite α] in
private theorem zero_at_pair_iff {R E : Extension α} {a b : α} {e : Coord A}
    (he : (e.left = a ∧ e.right = b) ∨ (e.left = b ∧ e.right = a))
    (hab : E.precedes a b) : bits R E e = false ↔ R.precedes a b := by
  rw [bits_false_iff]
  rcases he with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · rw [hl, hr]
    exact ⟨fun h => h.1 hab, fun h => iff_of_true hab h⟩
  · rw [hl, hr]
    refine ⟨fun h => (R.total (E.ne hab)).resolve_right (fun rev => E.asymm hab (h.2 rev)),
      fun h => iff_of_false (E.asymm hab) (R.asymm h)⟩

private theorem cover_iff_increasingSwap {R : Extension α} (E F : Weak A R) :
    E ⋖ F ↔ IncreasingSwap E F := by
  constructor
  · intro hc
    obtain ⟨M, e, ⟨a, b, hSwap, he⟩, hd, hm, hOther⟩ :=
      step_toward (A := A) R (show E.extension ≠ F.extension from hc.1.ne)
    let N : Weak A R := M
    have hNF' := eq_of_cover_step (N := N) hc hd hm hOther
    have hbit := weak_le.1 hc.1.le e
    have hzero : bits R E.extension e = false := by
      cases hu : bits R E.extension e <;> cases hv : bits R F.extension e <;>
        simp_all
      exact (by decide : ¬ (true ≤ false)) hbit
    exact ⟨a, b, hNF' ▸ hSwap, (zero_at_pair_iff he hSwap.1).1 hzero⟩
  · rintro ⟨a, b, hSwap, hRef⟩
    obtain ⟨e, he, hd, hOther⟩ := swap_changes (A := A) R hSwap
    have hzero := (zero_at_pair_iff he hSwap.1).2 hRef
    apply (covBy_iff_change E F).2
    refine ⟨weak_le.2 (fun f => ?_), (hamming_one_iff _ _).2
      ⟨e, hd, fun f hf => (hOther f hf).symm⟩⟩
    by_cases hf : f = e
    · subst f
      rw [hzero]
      cases bits (A := A) R F.extension e <;> decide
    exact le_of_eq (hOther f hf).symm

/-- Inclusion of value inversions is exactly reachability by increasing adjacent swaps. -/
theorem weak_le_iff_swap {R : Extension α} (E F : Weak A R) :
    E ≤ F ↔ ReflTransGen (IncreasingSwap (R := R)) E F := by
  classical
  let _ : Finite (Weak A R) :=
    Finite.of_injective (fun X : Weak A R => bits (A := A) R X.extension) (bits_injective R)
  let _ : LocallyFiniteOrder (Weak A R) := LocallyFiniteOrder.ofFiniteIcc (fun _ _ => Set.toFinite _)
  constructor
  · intro h
    obtain rfl | hlt := h.eq_or_lt
    · exact .refl
    exact (TransGen.mono (fun a b => (cover_iff_increasingSwap a b).1) _ _
      (transGen_covBy_of_lt hlt)).to_reflTransGen
  · intro h
    induction h with
    | refl => exact le_rfl
    | tail _ h ih => exact ih.trans ((cover_iff_increasingSwap _ _).2 h).1.le

/-- The cover graph of the weak-inversion order. -/
def weakGraph (A R : Extension α) : SimpleGraph (Weak A R) where
  Adj E F := E ⋖ F ∨ F ⋖ E
  symm := ⟨fun {_ _} h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun h => lt_irrefl _ h.1) (fun h => lt_irrefl _ h.1)⟩

private theorem adjacent_iff {R : Extension α} {E F : Weak A R} :
    (weakGraph A R).Adj E F ↔ hammingDist (bits (A := A) R E.extension) (bits (A := A) R F.extension) = 1 := by
  constructor
  · intro h
    rcases h with h | h
    · exact ((covBy_iff_change E F).1 h).2
    · rw [hammingDist_comm]
      exact ((covBy_iff_change F E).1 h).2
  · intro h
    obtain ⟨e, he, hsame⟩ := (hamming_one_iff _ _).1 h
    rcases le_total (bits (A := A) R E.extension e) (bits (A := A) R F.extension e) with hle | hge
    · apply Or.inl
      refine (covBy_iff_change E F).2 ⟨weak_le.2 fun f => ?_, h⟩
      by_cases hf : f = e
      · exact hf.symm ▸ hle
      exact le_of_eq (hsame f hf)
    · apply Or.inr
      refine (covBy_iff_change F E).2 ⟨weak_le.2 fun f => ?_, by rwa [hammingDist_comm]⟩
      by_cases hf : f = e
      · exact hf.symm ▸ hge
      exact le_of_eq (hsame f hf).symm

private theorem walk_of_hamming {R : Extension α} (E F : Weak A R) :
    ∃ w : (weakGraph A R).Walk E F, w.length = hammingDist (bits (A := A) R E.extension) (bits (A := A) R F.extension) := by
  generalize hn : hammingDist (bits (A := A) R E.extension) (bits (A := A) R F.extension) = n
  induction n using Nat.strong_induction_on generalizing E with
  | h n ih =>
    by_cases heq : E = F
    · subst F
      exact ⟨.nil, by simpa using hn⟩
    obtain ⟨M, e, _, he, hm, hother⟩ := step_toward (A := A) R heq
    let N : Weak A R := M
    have hstep : hammingDist (bits (A := A) R E.extension) (bits (A := A) R F.extension) =
        hammingDist (bits (A := A) R N.extension) (bits (A := A) R F.extension) + 1 :=
      hamming_step e he hm hother
    have hless : hammingDist (bits (A := A) R N.extension) (bits (A := A) R F.extension) < n := by
      omega
    obtain ⟨w, hw⟩ := ih _ hless N rfl
    have hedge : (weakGraph A R).Adj E N := adjacent_iff.2 <|
      (hamming_one_iff _ _).2 ⟨e, fun hf => he (hf.trans hm), fun f hf => (hother f hf).symm⟩
    exact ⟨.cons hedge w, by rw [SimpleGraph.Walk.length_cons, hw]; exact hstep.symm.trans hn⟩

/-- Intrinsic graph distance equals the number of incomparable pairs on which two extensions disagree. -/
theorem weakGraph_dist {R : Extension α} (E F : Weak A R) :
    (weakGraph A R).dist E F = hammingDist (bits (A := A) R E.extension) (bits (A := A) R F.extension) := by
  obtain ⟨w, hw⟩ := walk_of_hamming E F
  apply le_antisymm ((weakGraph A R).dist_le w |>.trans_eq hw)
  have along : ∀ {X Y : Weak A R} (w : (weakGraph A R).Walk X Y),
      hammingDist (bits (A := A) R X.extension) (bits (A := A) R Y.extension) ≤ w.length := by
    intro X Y w
    induction w with
    | nil => simp
    | @cons x y z edge w ih =>
      have htri := hammingDist_triangle (bits (A := A) R x.extension) (bits (A := A) R y.extension) (bits (A := A) R z.extension)
      rw [adjacent_iff.1 edge] at htri
      rw [SimpleGraph.Walk.length_cons]
      omega
  obtain ⟨path, hp⟩ := (show (weakGraph A R).Reachable E F from ⟨w⟩).exists_walk_length_eq_dist
  exact (along path).trans_eq hp

/-- A cover's upper semicube, defined using only the intrinsic metric. -/
def upperSide {R : Extension α} (U V : Weak A R) : Set (Weak A R) :=
  {Z | (weakGraph A R).dist Z V < (weakGraph A R).dist Z U}

private theorem upperSide_of_cover {R : Extension α} {U V : Weak A R} (h : U ⋖ V) :
    ∃ e : Coord A, bits (A := A) R U.extension e = false ∧ bits (A := A) R V.extension e = true ∧
      (∀ f, f ≠ e → bits (A := A) R U.extension f = bits (A := A) R V.extension f) ∧
      ∀ Z, Z ∈ upperSide U V ↔ bits (A := A) R Z.extension e = true := by
  obtain ⟨hle, hc⟩ := (covBy_iff_change U V).1 h
  obtain ⟨e, he, hsame⟩ := (hamming_one_iff _ _).1 hc
  have hv := weak_le.1 hle e
  have hfix : bits (A := A) R U.extension e = false ∧ bits (A := A) R V.extension e = true := by
    cases hu : bits (A := A) R U.extension e <;> cases hv' : bits (A := A) R V.extension e <;>
      simp_all
    exact (by decide : ¬ (true ≤ false)) hv
  refine ⟨e, hfix.1, hfix.2, hsame, fun Z => ?_⟩
  change (weakGraph A R).dist Z V < (weakGraph A R).dist Z U ↔ _
  rw [weakGraph_dist, weakGraph_dist, hammingDist_comm (bits (A := A) R Z.extension) (bits (A := A) R V.extension),
    hammingDist_comm (bits (A := A) R Z.extension) (bits (A := A) R U.extension)]
  cases hz : bits (A := A) R Z.extension e
  · have hh := hamming_step e (by simp [hfix.2, hz]) (hfix.1.trans hz.symm) hsame
    simp only [Bool.false_eq_true, iff_false]
    omega
  · have hh := hamming_step e (by simp [hfix.1, hz]) (hfix.2.trans hz.symm)
      (fun f hf => (hsame f hf).symm)
    simp only [iff_true]
    omega

omit [Finite α] in
private theorem allows_singleton {R : Extension α} (e : Coord A) (b : Coord A → Bool) :
    Allowed R ({e} : Finset (Coord A)) b := by
  classical
  let S : Finset (Coord A) := {e}
  have noStrict : ∀ {a c}, endpoint S a → endpoint S c → ¬ a < c := by
    rintro a c ⟨f, hf, heq | heq⟩ ⟨g, hg, heq' | heq'⟩ hlt <;>
      have hfe : f = e := Finset.mem_singleton.1 hf <;>
      have hge : g = e := Finset.mem_singleton.1 hg <;>
      subst f <;> subst g <;> rw [heq, heq'] at hlt
    · exact lt_irrefl _ hlt
    · exact e.incomparable.1 hlt.le
    · exact e.incomparable.2 hlt.le
    · exact lt_irrefl _ hlt
  have noCycle {a c : α} (hne : a ≠ c)
      (hsub : (fun x y => endpoint S x ∧ endpoint S y ∧ augmented R S b x y) ≤
        (fun x y => x = a ∧ y = c)) : Allowed R S b := by
    intro x hx
    have ends : ∀ {u v : α}, TransGen (fun x y => x = a ∧ y = c) u v → u = a ∧ v = c := by
      intro u v h
      induction h with
      | single h => exact h
      | tail _ h ih => exact ⟨ih.1, h.2⟩
    obtain ⟨ha, hc⟩ := ends (TransGen.mono hsub _ _ hx)
    exact hne (ha.symm.trans hc)
  by_cases hv : forward R (b e) e
  · apply noCycle e.ne
    rintro a c ⟨ha, hc, h | ⟨f, hf, h | h⟩⟩
    · exact (noStrict ha hc h).elim
    · obtain rfl : f = e := Finset.mem_singleton.1 hf
      exact ⟨h.1,h.2.1⟩
    · obtain rfl : f = e := Finset.mem_singleton.1 hf
      exact (h.2.2 hv).elim
  · apply noCycle (Ne.symm e.ne)
    rintro a c ⟨ha, hc, h | ⟨f, hf, h | h⟩⟩
    · exact (noStrict ha hc h).elim
    · obtain rfl : f = e := Finset.mem_singleton.1 hf
      exact (hv h.2.2).elim
    · obtain rfl : f = e := Finset.mem_singleton.1 hf
      exact ⟨h.1,h.2.1⟩

private theorem coordinate_cover {R : Extension α} (e : Coord A) :
    ∃ U V : Weak A R, U ⋖ V ∧ bits (A := A) R U.extension e ≠ bits (A := A) R V.extension e := by
  classical
  obtain ⟨X, hX⟩ := (allowed_iff_extension R {e} (fun _ => false)).1
    (allows_singleton e _)
  obtain ⟨Y, hY⟩ := (allowed_iff_extension R {e} (fun _ => true)).1
    (allows_singleton e _)
  let X' : Weak A R := X
  let Y' : Weak A R := Y
  have hXY : bits (A := A) R X'.extension e ≠ bits (A := A) R Y'.extension e := by
    change bits (A := A) R X e ≠ bits (A := A) R Y e
    rw [hX e (by simp), hY e (by simp)]
    decide
  obtain ⟨w, _⟩ := walk_of_hamming X' Y'
  have along : ∀ {X Y : Weak A R}, (weakGraph A R).Walk X Y →
      bits (A := A) R X.extension e ≠ bits (A := A) R Y.extension e →
      ∃ U V : Weak A R, U ⋖ V ∧ bits (A := A) R U.extension e ≠ bits (A := A) R V.extension e := by
    intro X Y walk
    induction walk with
    | nil => exact fun h => (h rfl).elim
    | @cons x y z edge _ ih =>
      intro h
      by_cases eq : bits (A := A) R x.extension e = bits (A := A) R y.extension e
      · exact ih (fun he => h (eq.trans he))
      · rcases edge with edge | edge
        · exact ⟨x,y,edge,eq⟩
        · exact ⟨y,x,edge,Ne.symm eq⟩
  exact along w hXY

private theorem coordinate_profiles_injective (R : Extension α) :
    Function.Injective (fun e : Coord A => fun Z : Weak A R => bits (A := A) R Z.extension e) := by
  intro e f h
  by_contra hne
  obtain ⟨U,V,hc,he⟩ := coordinate_cover (R := R) e
  obtain ⟨g,hg,hother⟩ := (hamming_one_iff _ _).1 ((covBy_iff_change U V).1 hc).2
  have heg : e = g := by
    by_contra hn
    exact he (hother e hn)
  subst g
  have hU := congrFun h U
  have hV := congrFun h V
  exact he (hU.trans ((hother f (Ne.symm hne)).trans hV.symm))

private theorem exists_cover_side {R : Extension α} (e : Coord A) :
    ∃ U V : Weak A R, U ⋖ V ∧ ∀ Z, Z ∈ upperSide U V ↔ bits (A := A) R Z.extension e = true := by
  obtain ⟨U,V,hc,he⟩ := coordinate_cover (R := R) e
  obtain ⟨f,hU,hV,hother,hside⟩ := upperSide_of_cover hc
  have eq : e = f := by
    by_contra hn
    exact he (hother e hn)
  exact ⟨U,V,hc,eq ▸ hside⟩

private def graphHom {R T : Extension α} (iso : Weak A R ≃o Weak A T) :
    weakGraph A R →g weakGraph A T where
  toFun := iso
  map_rel' := by
    intro x y h
    exact h.imp ((apply_covBy_apply_iff iso).2) ((apply_covBy_apply_iff iso).2)

private theorem iso_dist {R T : Extension α} (iso : Weak A R ≃o Weak A T) (U V : Weak A R) :
    (weakGraph A T).dist (iso U) (iso V) = (weakGraph A R).dist U V := by
  have oneWay : ∀ {R T : Extension α} (iso : Weak A R ≃o Weak A T) (U V : Weak A R),
      (weakGraph A T).dist (iso U) (iso V) ≤ (weakGraph A R).dist U V := by
    intro R T iso U V
    obtain ⟨w,hw⟩ := walk_of_hamming U V
    rw [weakGraph_dist U V, ← hw]
    exact ((weakGraph A T).dist_le (w.map (graphHom iso))).trans_eq (SimpleGraph.Walk.length_map (graphHom iso) w)
  exact le_antisymm (oneWay iso U V) (by simpa using oneWay iso.symm (iso U) (iso V))

private theorem iso_profiles {R T : Extension α} (iso : Weak A R ≃o Weak A T) (e : Coord A) :
    ∃ f : Coord A, ∀ Z : Weak A R, bits (A := A) R Z.extension e = bits (A := A) T (iso Z).extension f := by
  obtain ⟨U,V,hc,he⟩ := exists_cover_side (R := R) e
  obtain ⟨f,_,_,_,hf⟩ := upperSide_of_cover ((apply_covBy_apply_iff iso).2 hc)
  refine ⟨f, fun Z => ?_⟩
  have hs : iso Z ∈ upperSide (iso U) (iso V) ↔ Z ∈ upperSide U V := by
    change (weakGraph A T).dist (iso Z) (iso V) < (weakGraph A T).dist (iso Z) (iso U) ↔ _
    rw [iso_dist, iso_dist]
    rfl
  have h := (he Z).symm.trans (hs.symm.trans (hf (iso Z)))
  cases hr : bits (A := A) R Z.extension e <;> cases ht : bits (A := A) T (iso Z).extension f <;> simp_all

private theorem intrinsic_coordinates {R T : Extension α} (iso : Weak A R ≃o Weak A T) :
    ∃ σ : Coord A ≃ Coord A, ∀ (e : Coord A) (Z : Weak A R),
      bits (A := A) R Z.extension e = bits (A := A) T (iso Z).extension (σ e) := by
  classical
  choose f hf using iso_profiles iso
  choose g hg using iso_profiles iso.symm
  have hi : Function.Injective f := by
    intro a b hab
    apply coordinate_profiles_injective R
    funext Z
    change bits (A := A) R Z.extension a = bits (A := A) R Z.extension b
    rw [hf a Z, hf b Z, hab]
  have hs : Function.Surjective f := by
    intro b
    refine ⟨g b, coordinate_profiles_injective T ?_⟩
    funext Z
    have h := (hf (g b) (iso.symm Z)).symm.trans (hg b Z).symm
    simpa using h
  exact ⟨Equiv.ofBijective f ⟨hi, hs⟩, hf⟩

/-- Equivalence of the tables of acyclic partial assignments on at most three pairs. -/
def PreservesTests (R T : Extension α) (σ : Coord A ≃ Coord A) : Prop :=
  ∀ (S : Finset (Coord A)) (b : Coord A → Bool), S.card ≤ 3 →
    (Allowed R S b ↔ Allowed T (S.map σ.toEmbedding) (b ∘ σ.symm))

/-- Two weak-inversion orders are isomorphic exactly when a permutation of incomparable
pairs preserves all acyclic partial assignments on up to three pairs. -/
theorem orderIso_iff_preservesTests (R T : Extension α) :
    Nonempty (Weak A R ≃o Weak A T) ↔ ∃ σ : Coord A ≃ Coord A, PreservesTests R T σ := by
  classical
  constructor
  · rintro ⟨iso⟩
    obtain ⟨σ,hσ⟩ := intrinsic_coordinates iso
    refine ⟨σ, fun S b _ => ?_⟩
    rw [allowed_iff_extension, allowed_iff_extension]
    constructor
    · rintro ⟨E,hE⟩
      let X : Weak A R := E
      refine ⟨(iso X).extension, fun f hf => ?_⟩
      obtain ⟨e,he,rfl⟩ := Finset.mem_map.1 hf
      simpa using (hσ e X).symm.trans (hE e he)
    · rintro ⟨F,hF⟩
      let Y : Weak A T := F
      refine ⟨(iso.symm Y).extension, fun e he => ?_⟩
      have hmem : σ e ∈ S.map σ.toEmbedding := Finset.mem_map.2 ⟨e,he,rfl⟩
      simpa using (hσ e (iso.symm Y)).trans (by simpa using hF (σ e) hmem)
  · rintro ⟨σ,hσ⟩
    have forward : ∀ X : Weak A R, ∃ Y : Weak A T,
        bits (A := A) T Y.extension = bits (A := A) R X.extension ∘ σ.symm := by
      intro X
      apply (three_tests_iff T _).1
      intro S hS
      let pre := S.map σ.symm.toEmbedding
      have hp : pre.map σ.toEmbedding = S := by
        simp [pre, Finset.map_map, Function.Embedding.trans, Equiv.toEmbedding]
      have hpre : pre.card ≤ 3 := by simpa [pre] using hS
      have h := (hσ pre (bits (A := A) R X.extension) hpre).1
        ((allowed_iff_extension R _ _).2 ⟨X.extension, fun _ _ => rfl⟩)
      rwa [hp] at h
    have backward : ∀ Y : Weak A T, ∃ X : Weak A R,
        bits (A := A) R X.extension = bits (A := A) T Y.extension ∘ σ := by
      intro Y
      apply (three_tests_iff R _).1
      intro S hS
      apply (hσ S _ hS).2
      apply (allowed_iff_extension T _ _).2
      exact ⟨Y.extension, fun e _ => by simp [Function.comp_def]⟩
    choose f hf using forward
    choose g hg using backward
    refine ⟨{ toEquiv := ⟨f,g,?_,?_⟩, map_rel_iff' := ?_ }⟩
    · intro X
      apply bits_injective R
      rw [hg, hf]
      funext e
      simp
    · intro Y
      apply bits_injective T
      rw [hf, hg]
      funext e
      simp
    · intro X Y
      change f X ≤ f Y ↔ X ≤ Y
      simp only [weak_le, hf, Function.comp_apply]
      constructor
      · intro h e
        simpa using h (σ e)
      · intro h e
        exact h (σ.symm e)

end InversionOrder

end D5.S3.Combinatorics.Poset.LinearExtensionInversionClassification
