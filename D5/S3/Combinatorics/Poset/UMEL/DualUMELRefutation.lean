/- GID: D5/S3/Combinatorics/Poset/UMEL/DualUMELRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Poset/UMEL/DualUMELRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/Combinatorics/Poset/UMEL/DualUMELRefutation.claim; result=D5/S3/Combinatorics/Poset/UMEL/DualUMELRefutation.result; claim=D5/S3/Combinatorics/Poset/UMEL/DualUMELRefutation.claim
   digest: The dual of an EL-shellable TN-poset need not be UMEL-shellable. -/

import D5.S3.Combinatorics.Poset.UMEL.Shellability
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max

/-! The dual of an EL-shellable TN-poset need not be UMEL-shellable. -/

namespace CoronFerroniLi.DualUMELRefutation

private theorem mem_covers {V : Type u} [PartialOrder V] [Fintype V] {x y : V} :
    y ∈ covers x ↔ x ⋖ y := by
  classical
  simp [covers]

section ExtendedLabels

variable {V : Type u} [PartialOrder V]
variable {Λ : Type v} [LinearOrder Λ]

private def word (label : V → V → Λ) (x : V) : List V → List Λ
  | [] => []
  | z :: zs => label x z :: word label z zs

/-- Literal interval definition, phrased in terms of saturated chains. -/
private def EL (label : V → V → Λ) : Prop :=
  ∀ x y, x ≤ y → ∃ c, Saturated x y c ∧ rising (word label x c) ∧
    ∀ d, Saturated x y d → (rising (word label x d) → d = c) ∧
      lexLE (word label x c) (word label x d)

private theorem saturated_rank [GradeOrder ℕ V] {x y : V} {c : List V} (h : Saturated x y c) :
    grade ℕ x + c.length = grade ℕ y := by
  induction c generalizing x with
  | nil =>
    change x = y at h
    subst y
    simp
  | cons z c ih =>
    obtain ⟨h, hc⟩ := h
    have hcover := Nat.covBy_iff_add_one_eq.mp (h.grade ℕ)
    have htail := ih hc
    simp only [List.length_cons]
    omega

variable [Fintype V]

/-- The distinct outgoing labels. -/
private noncomputable def outgoing (label : V → V → Λ) (x : V) : Finset Λ := by
  classical
  exact (Finset.univ.filter fun y => x ⋖ y).image (label x)

/-- One-based index, formed by counting distinct smaller outgoing labels. -/
private noncomputable def labelIndex (label : V → V → Λ) (x y : V) : ℕ :=
  ((outgoing label x).filter (· < label x y)).card + 1

private noncomputable def descents (label : V → V → Λ) (x y : V) : ℕ :=
  ((outgoing label y).filter (· < label x y)).card

private structure MonotoneDescent [GradeOrder ℕ V] (label : V → V → Λ) : Prop where
  le_descents : ∀ {x y x' y' : V}, x ⋖ y → x' ⋖ y' → grade ℕ x = grade ℕ x' →
    labelIndex label x y ≤ labelIndex label x' y' → descents label x y ≤ descents label x' y'

end ExtendedLabels

section Enumeration

variable {V : Type u} [PartialOrder V] [Fintype V] [DecidableEq V]
variable [DecidableRel (α := V) CovBy]

/-- Enumerate all saturated paths of length `k`, recording their successive vertices. -/
private def paths : ℕ → V → V → Finset (List V)
  | 0, x, y => if x = y then {[]} else ∅
  | k + 1, x, y => (Finset.univ.filter fun z => x ⋖ z).biUnion fun z =>
      (paths k z y).image (z :: ·)

private theorem mem_paths (k : ℕ) (x y : V) (c : List V) :
    c ∈ paths k x y ↔ c.length = k ∧ Saturated x y c := by
  induction k generalizing x c with
  | zero =>
    cases c <;> by_cases h : x = y <;> simp [paths, Saturated, h]
  | succ k ih =>
    cases c <;> simp [paths, Finset.mem_biUnion, Finset.mem_image, Saturated, ih, and_assoc,
      and_comm]

variable {Λ : Type v} [LinearOrder Λ] [GradeOrder ℕ V]

private def EnumeratedEL [DecidableRel (α := V) (· ≤ ·)] (label : V → V → Λ) : Prop :=
  ∀ x y : V, x ≤ y →
    let cs := paths (grade ℕ y - grade ℕ x) x y
    ∃ c ∈ cs, rising (word label x c) ∧
      ∀ d ∈ cs, (rising (word label x d) → d = c) ∧
        lexLE (word label x c) (word label x d)

instance [DecidableRel (α := V) (· ≤ ·)] (label : V → V → Λ) :
    Decidable (EnumeratedEL label) := by
  unfold EnumeratedEL
  infer_instance

private theorem el_of_enumerated [DecidableRel (α := V) (· ≤ ·)] (label : V → V → Λ)
    (h : EnumeratedEL label) : EL label := by
  intro x y hxy
  obtain ⟨c, hc, hrising, hall⟩ := h x y hxy
  refine ⟨c, (mem_paths _ _ _ _).mp hc |>.2, hrising, ?_⟩
  intro d hd
  have hlen := saturated_rank hd
  exact hall d ((mem_paths _ _ _ _).mpr ⟨by omega, hd⟩)

end Enumeration

section ELConsequences

variable {V : Type u} [PartialOrder V]
variable {Λ : Type v} [LinearOrder Λ]
variable {label : V → V → Λ}

/-- Lexicographic minimality of the unique rising chain, in a two-step interval. -/
private theorem el_twoStep [GradeOrder ℕ V] (hel : EL label) {s x t : V}
    (hsx : s ⋖ x) (hxt : x ⋖ t) :
    ∃ m, s ⋖ m ∧ m ⋖ t ∧ label s m ≤ label m t ∧
      ∀ z, s ⋖ z → z ⋖ t →
        ((label s z ≤ label z t) → z = m) ∧
        (label s m < label s z ∨ (label s m = label s z ∧ label m t ≤ label z t)) := by
  obtain ⟨c, hc, hrise, hcompare⟩ := hel s t (hsx.le.trans hxt.le)
  have hlen := saturated_rank hc
  have hx := Nat.covBy_iff_add_one_eq.mp (hsx.grade ℕ)
  have ht := Nat.covBy_iff_add_one_eq.mp (hxt.grade ℕ)
  have hlen' : c.length = 2 := by omega
  obtain ⟨m, n, rfl⟩ : ∃ m n, c = [m, n] := by
    cases c with
    | nil => simp at hlen'
    | cons m c =>
      cases c with
      | nil => simp at hlen'
      | cons n c =>
        have hn : c = [] := by simpa using hlen'
        exact ⟨m, n, by rw [hn]⟩
  obtain ⟨hsm, hmn, hnt⟩ := hc
  change n = t at hnt
  subst n
  have hr : label s m ≤ label m t := hrise.1
  refine ⟨m, hsm, hmn, hr, ?_⟩
  intro z hsz hzt
  obtain ⟨hu, hl⟩ := hcompare [z, t] ⟨hsz, hzt, rfl⟩
  refine ⟨fun hz => (List.cons.inj (hu ⟨hz, trivial⟩)).1, ?_⟩
  simpa [word, lexLE, le_iff_lt_or_eq] using hl

/-- Al Aithan Lemma 3.1 in its two-chain form. The rising chain starts strictly earlier. -/
private theorem el_pair [GradeOrder ℕ V] (hel : EL label) {s t a b : V}
    (ha : s ⋖ a ∧ a ⋖ t) (hb : s ⋖ b ∧ b ⋖ t) (hab : a ≠ b)
    (only : ∀ z, s ⋖ z → z ⋖ t → z = a ∨ z = b) :
    (label s a < label s b ∧ label s a ≤ label a t ∧ label b t < label s b) ∨
    (label s b < label s a ∧ label s b ≤ label b t ∧ label a t < label s a) := by
  obtain ⟨m, hm₁, hm₂, hm, hcompare⟩ := el_twoStep hel ha.1 ha.2
  rcases only m hm₁ hm₂ with rfl | rfl
  · obtain ⟨hu, hl⟩ := hcompare b hb.1 hb.2
    have hdesc : label b t < label s b := lt_of_not_ge (fun h => hab (hu h).symm)
    refine Or.inl ⟨?_, hm, hdesc⟩
    rcases hl with h | ⟨heq, hle⟩
    · exact h
    · exact False.elim (hdesc.not_ge (heq ▸ hm.trans hle))
  · obtain ⟨hu, hl⟩ := hcompare a ha.1 ha.2
    have hdesc : label a t < label s a := lt_of_not_ge (fun h => hab (hu h))
    refine Or.inr ⟨?_, hm, hdesc⟩
    rcases hl with h | ⟨heq, hle⟩
    · exact h
    · exact False.elim (hdesc.not_ge (heq ▸ hm.trans hle))

/-- A chain with a single possible intermediate element must rise. -/
private theorem el_single [GradeOrder ℕ V] (hel : EL label) {s t a : V}
    (ha : s ⋖ a ∧ a ⋖ t) (only : ∀ z, s ⋖ z → z ⋖ t → z = a) :
    label s a ≤ label a t := by
  obtain ⟨m, hm₁, hm₂, hm, _⟩ := el_twoStep hel ha.1 ha.2
  simpa only [only m hm₁ hm₂] using hm

/-- Every minimal first label can be followed by any edge without a descent. -/
private theorem minimum_rises [GradeOrder ℕ V] (hel : EL label) {s a : V} (ha : s ⋖ a)
    (hmin : ∀ z, s ⋖ z → label s a ≤ label s z) :
    ∀ t, a ⋖ t → label s a ≤ label a t := by
  intro t hat
  obtain ⟨m, hm₁, _, hm, hcompare⟩ := el_twoStep hel ha hat
  rcases (hcompare a ha hat).2 with h | ⟨heq, hle⟩
  · exact False.elim (h.not_ge (hmin m hm₁))
  · rw [← heq]
    exact hm.trans hle

/-- At most one outgoing edge can rise against every possible second edge. -/
private theorem zeroDescent_unique [OrderTop V] (hel : EL label) {s a b : V}
    (ha : s ⋖ a) (hb : s ⋖ b) (ha' : ∀ t, a ⋖ t → label s a ≤ label a t)
    (hb' : ∀ t, b ⋖ t → label s b ≤ label b t) : a = b := by
  obtain ⟨c, _, _, hcompare⟩ := hel s ⊤ le_top
  have prepend {x : V} (hx : s ⋖ x) (hx' : ∀ t, x ⋖ t → label s x ≤ label x t) :
      ∃ w, x :: w = c := by
    obtain ⟨w, hw, hr, _⟩ := hel x ⊤ le_top
    have hs : Saturated s ⊤ (x :: w) := ⟨hx, hw⟩
    have hi : rising (word label s (x :: w)) := by
      cases w with
      | nil => exact trivial
      | cons y w => exact ⟨hx' y hw.1, hr⟩
    exact ⟨w, (hcompare (x :: w) hs).1 hi⟩
  obtain ⟨ca, hca⟩ := prepend ha ha'
  obtain ⟨cb, hcb⟩ := prepend hb hb'
  exact (List.cons.inj (hca.trans hcb.symm)).1

variable [Fintype V]

private theorem mem_outgoing {x : V} {l : Λ} :
    l ∈ outgoing label x ↔ ∃ z, x ⋖ z ∧ label x z = l := by
  classical
  simp [outgoing]

private theorem descents_zero_iff {x y : V} : descents label x y = 0 ↔
    ∀ z, y ⋖ z → label x y ≤ label y z := by
  classical
  unfold descents
  rw [Finset.card_eq_zero]
  constructor
  · intro h z hz
    by_contra! hlt
    have hm : label y z ∈ (outgoing label y).filter (· < label x y) :=
      Finset.mem_filter.mpr ⟨mem_outgoing.mpr ⟨z, hz, rfl⟩, hlt⟩
    rw [h] at hm
    exact Finset.notMem_empty _ hm
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l hl
    obtain ⟨hl', hlt⟩ := Finset.mem_filter.mp hl
    obtain ⟨z, hz, rfl⟩ := mem_outgoing.mp hl'
    exact hlt.not_ge (h z hz)

/-- Al Aithan Lemma 3.2, with the necessary nonempty-cover hypothesis. -/
private theorem existsUnique_descents_zero [GradeOrder ℕ V] [OrderTop V] (hel : EL label)
    (s : V) (hs : ∃ a, s ⋖ a) : ∃! a, s ⋖ a ∧ descents label s a = 0 := by
  obtain ⟨a, ha⟩ := hs
  have hn : (outgoing label s).Nonempty := ⟨label s a, mem_outgoing.mpr ⟨a, ha, rfl⟩⟩
  obtain ⟨m, hm, heq⟩ := mem_outgoing.mp (Finset.min'_mem _ hn)
  have hmin : ∀ z, s ⋖ z → label s m ≤ label s z := by
    intro z hz
    rw [heq]
    exact Finset.min'_le _ _ (mem_outgoing.mpr ⟨z, hz, rfl⟩)
  have hnext := minimum_rises hel hm hmin
  exact ⟨m, ⟨hm, descents_zero_iff.mpr hnext⟩, fun z hz =>
    zeroDescent_unique hel hz.1 hm (descents_zero_iff.mp hz.2) hnext⟩

/-- One-based label index is weakly monotone in the label. -/
private theorem labelIndex_le {x y z : V} (h : label x y ≤ label x z) :
    labelIndex label x y ≤ labelIndex label x z := by
  unfold labelIndex
  apply Nat.succ_le_succ
  apply Finset.card_le_card
  intro l hl
  obtain ⟨hm, hlt⟩ := Finset.mem_filter.mp hl
  exact Finset.mem_filter.mpr ⟨hm, hlt.trans_le h⟩

private theorem outgoing_three {x a b c : V} (h : ∀ y, x ⋖ y ↔ y = a ∨ y = b ∨ y = c) :
    outgoing label x = {label x a, label x b, label x c} := by
  classical
  ext l
  rw [mem_outgoing]
  simp only [h, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨y, rfl | rfl | rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨a, Or.inl rfl, rfl⟩
    · exact ⟨b, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨c, Or.inr (Or.inr rfl), rfl⟩

/-- Two adjoining atoms force a descent-count inversion if neither has zero descents. -/
private theorem end_descent_inversion [GradeOrder ℕ V] [OrderTop V] (hel : EL label)
    {s last inner near a b c d e : V} (last_ne_inner : last ≠ inner) (inner_ne_near : inner ≠ near)
    (d_ne_e : d ≠ e)
    (ha : ∀ z, (s ⋖ z ∧ z ⋖ a) ↔ z = last)
    (hb : ∀ z, (s ⋖ z ∧ z ⋖ b) ↔ z = last)
    (hc : ∀ z, (s ⋖ z ∧ z ⋖ c) ↔ z = last ∨ z = inner)
    (hd : ∀ z, (s ⋖ z ∧ z ⋖ d) ↔ z = inner ∨ z = near)
    (he : ∀ z, (s ⋖ z ∧ z ⋖ e) ↔ z = inner ∨ z = near)
    (lastOut : ∀ z, last ⋖ z ↔ z = a ∨ z = b ∨ z = c)
    (innerOut : ∀ z, inner ⋖ z ↔ z = d ∨ z = e ∨ z = c)
    (lastNonzero : descents label s last ≠ 0) (innerNonzero : descents label s inner ≠ 0) :
    label s inner < label s last ∧ descents label s last = 1 ∧ descents label s inner = 2 := by
  classical
  have ha' := el_single hel ((ha last).mpr rfl) (fun z h₁ h₂ => (ha z).mp ⟨h₁,h₂⟩)
  have hb' := el_single hel ((hb last).mpr rfl) (fun z h₁ h₂ => (hb z).mp ⟨h₁,h₂⟩)
  have hc' := el_pair hel ((hc last).mpr (Or.inl rfl)) ((hc inner).mpr (Or.inr rfl))
    last_ne_inner (fun z h₁ h₂ => (hc z).mp ⟨h₁,h₂⟩)
  have hd' := el_pair hel ((hd inner).mpr (Or.inl rfl)) ((hd near).mpr (Or.inr rfl))
    inner_ne_near (fun z h₁ h₂ => (hd z).mp ⟨h₁,h₂⟩)
  have he' := el_pair hel ((he inner).mpr (Or.inl rfl)) ((he near).mpr (Or.inr rfl))
    inner_ne_near (fun z h₁ h₂ => (he z).mp ⟨h₁,h₂⟩)
  obtain ⟨first_lt, hc_rises, hc_descends⟩ := hc'.resolve_left fun h =>
    lastNonzero (descents_zero_iff.mpr fun z hz => by
      rcases (lastOut z).mp hz with rfl | rfl | rfl
      · exact ha'
      · exact hb'
      · exact h.2.1)
  have inner_not_lt : ¬ label s inner < label s near := by
    intro h
    have hd_rises := (hd'.resolve_right fun hn => (not_lt_of_ge h.le) hn.1).2.1
    have he_rises := (he'.resolve_right fun hn => (not_lt_of_ge h.le) hn.1).2.1
    apply innerNonzero (descents_zero_iff.mpr ?_)
    intro z hz
    rcases (innerOut z).mp hz with rfl | rfl | rfl
    · exact hd_rises
    · exact he_rises
    · exact hc_rises
  have hd_descends := (hd'.resolve_left fun h => inner_not_lt h.1).2.2
  have he_descends := (he'.resolve_left fun h => inner_not_lt h.1).2.2
  have hedges : label inner d ≠ label inner e := by
    intro heq
    have hmind : ∀ z, inner ⋖ z → label inner d ≤ label inner z := by
      intro z hz
      rcases (innerOut z).mp hz with rfl | rfl | rfl
      · exact le_rfl
      · exact heq.le
      · exact (hd_descends.trans_le hc_rises).le
    have hmine : ∀ z, inner ⋖ z → label inner e ≤ label inner z := by
      intro z hz
      rw [← heq]
      exact hmind z hz
    have hdc := (innerOut d).mpr (Or.inl rfl)
    have hec := (innerOut e).mpr (Or.inr (Or.inl rfl))
    exact d_ne_e (zeroDescent_unique hel hdc hec (minimum_rises hel hdc hmind)
      (minimum_rises hel hec hmine))
  refine ⟨first_lt, ?_, ?_⟩
  · unfold descents
    rw [outgoing_three lastOut]
    simp [Finset.filter_insert, Finset.filter_singleton, not_lt_of_ge ha', not_lt_of_ge hb',
      hc_descends]
  · unfold descents
    rw [outgoing_three innerOut]
    simp [Finset.filter_insert, Finset.filter_singleton, hd_descends, he_descends,
      not_lt_of_ge hc_rises, Finset.card_pair hedges]

end ELConsequences

section CoverDefinitions

variable {V : Type u} [PartialOrder V] {Λ : Type v}

private def ExtendsCover (f : V → V → Λ) (label : CoverLabel V Λ) : Prop :=
  ∀ x y (h : x ⋖ y), f x y = label ⟨(x,y), h⟩

private noncomputable def extendCover (label : CoverLabel V Λ) (default : Λ) (x y : V) : Λ := by
  classical
  exact if h : x ⋖ y then label ⟨(x,y), h⟩ else default

private theorem extendCover_extends (label : CoverLabel V Λ) (default : Λ) :
    ExtendsCover (extendCover label default) label := by
  intro x y h
  simp [extendCover, h]

private theorem coverWord_eq {f : V → V → Λ} {label : CoverLabel V Λ} (hext : ExtendsCover f label)
    {x y : V} {c : List V} (hc : Saturated x y c) : coverWord label hc = word f x c := by
  induction c generalizing x with
  | nil => rfl
  | cons z zs ih =>
    change (label ⟨(x,z), hc.1⟩ :: coverWord label hc.2) = f x z :: word f z zs
    rw [hext x z hc.1, ih hc.2]

variable [LinearOrder Λ]

private theorem coverEL_iff {f : V → V → Λ} {label : CoverLabel V Λ} (hext : ExtendsCover f label) :
    CoverEL label ↔ EL f := by
  unfold CoverEL EL
  simp only [coverWord_eq hext, exists_prop]

variable [Fintype V]

private theorem coverOutgoing_eq {f : V → V → Λ} {label : CoverLabel V Λ} (hext : ExtendsCover f label)
    (x : V) : coverOutgoing label x = outgoing f x := by
  classical
  ext l
  rw [mem_outgoing]
  unfold coverOutgoing
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, _, hy⟩
    exact ⟨y.val, mem_covers.mp y.property, (hext x y.val _).trans hy⟩
  · rintro ⟨y, h, hy⟩
    exact ⟨⟨y, mem_covers.mpr h⟩, Finset.mem_attach _ _, (hext x y h).symm.trans hy⟩

private theorem coverIndex_eq {f : V → V → Λ} {label : CoverLabel V Λ} (hext : ExtendsCover f label)
    {x y : V} (h : x ⋖ y) : coverIndex label h = labelIndex f x y := by
  simp only [coverIndex, labelIndex, coverOutgoing_eq hext, ← hext x y h]

private theorem coverDescents_eq {f : V → V → Λ} {label : CoverLabel V Λ} (hext : ExtendsCover f label)
    {x y : V} (h : x ⋖ y) : coverDescents label h = descents f x y := by
  simp only [coverDescents, descents, coverOutgoing_eq hext, ← hext x y h]



variable [GradeOrder ℕ V]
private theorem monotone_of_coverUMEL {f : V → V → Λ} {label : CoverLabel V Λ}
    (hext : ExtendsCover f label) (h : CoverUMEL label) : MonotoneDescent f := by
  constructor
  intro x y x' y' hxy hxy' hrank hindices
  simpa only [coverDescents_eq hext hxy, coverDescents_eq hext hxy'] using
    h.monotoneDescent hxy hxy' hrank (by simpa only [coverIndex_eq hext] using hindices)

end CoverDefinitions

private structure P where
  index : Fin 14
  deriving DecidableEq

private def node (i : Fin 14) : P := ⟨i⟩

private def pEquiv : Fin 14 ≃ P := ⟨node, P.index, fun _ => rfl, fun _ => rfl⟩
instance : Fintype P := Fintype.ofEquiv (Fin 14) pEquiv

private def middleEdges : List (Fin 14 × Fin 14) :=
  [(1,9), (2,9), (3,9), (3,10), (4,10), (5,10),
   (4,11), (5,11), (6,11), (6,12), (7,12), (8,12)]

private def pLE (x y : P) : Prop :=
  x = y ∨ x = node 0 ∨ y = node 13 ∨ (x.index, y.index) ∈ middleEdges

instance (x y : P) : Decidable (pLE x y) := by unfold pLE; infer_instance

set_option maxRecDepth 10000
set_option maxHeartbeats 0

instance : PartialOrder P where
  le := pLE
  le_refl x := Or.inl rfl
  le_trans := by
    have h : ∀ a b c : P, pLE a b → pLE b c → pLE a c := by decide
    exact h
  le_antisymm := by
    have h : ∀ a b : P, pLE a b → pLE b a → a = b := by decide
    exact h

instance : DecidableLE P := fun x y => inferInstanceAs (Decidable (pLE x y))
instance : DecidableLT P := fun _ _ => decidable_of_iff _ lt_iff_le_not_ge.symm
instance : BoundedOrder P where
  bot := node 0
  top := node 13
  bot_le _ := Or.inr (Or.inl rfl)
  le_top _ := Or.inr (Or.inr (Or.inl rfl))

private def pRank (x : P) : ℕ :=
  if x.index = 0 then 0 else if x.index ≤ 8 then 1 else if x.index ≤ 12 then 2 else 3

private theorem pRank_strict : ∀ x y : P, x < y → pRank x < pRank y := by decide

private theorem pRank_cover : ∀ x y : P, x ⋖ y → pRank x + 1 = pRank y := by decide

instance : GradeMinOrder ℕ P where
  grade := pRank
  grade_strictMono := fun {_ _} => pRank_strict _ _
  covBy_grade := fun {_ _} h => Nat.covBy_iff_add_one_eq.mpr (pRank_cover _ _ h)
  isMin_grade := by
    intro a ha
    have ha' : a = (⊥ : P) := isMin_iff_eq_bot.mp ha
    subst a
    exact isMin_bot

private def pLabel (x y : P) : ℕ :=
  if x.index = 0 then x.index.val + y.index.val
  else if y.index = 13 then 1
  else if (x.index, y.index) ∈ ([(3,10), (4,11), (6,12)] : List (Fin 14 × Fin 14)) then 9
  else if (x.index, y.index) = (5,11) then 2
  else 1

private theorem pEL : EL pLabel := el_of_enumerated pLabel (by decide)

/-- The computed rows are indexed by the rank of the upper endpoint. -/
private def whitney : Matrix (Fin 4) (Fin 4) ℤ
  | 0, 0 => 1
  | 1, 0 => 1
  | 1, 1 => 1
  | 2, 0 => 1
  | 2, 1 => 3
  | 2, 2 => 1
  | 3, 0 => 1
  | 3, 1 => 8
  | 3, 2 => 4
  | 3, 3 => 1
  | _, _ => 0

private def pLowerCount (x : P) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun y : P => y ≤ x ∧ pRank y = j).card

private theorem pLowerCount_eq (x : P) (j : ℕ) : pLowerCount x j = lowerCount pRank x j := by
  unfold pLowerCount lowerCount
  congr 1
  ext y
  simp

private theorem pWhitney : IsWhitney pRank whitney := by
  have h : ∀ (x : P) (i j : Fin 4), pRank x = i.val → whitney i j = Int.ofNat (pLowerCount x j) := by
    let (x : P) (i j : Fin 4) : Decidable (whitney i j = Int.ofNat (pLowerCount x j)) :=
      Int.decEq _ _
    decide
  intro x i j hi
  rw [← pLowerCount_eq]
  exact h x i j hi

private theorem pLowerUniform : LowerUniform pRank := by
  have hb : ∀ x : P, pRank x < 4 := by decide
  intro x y hxy j hj
  let i : Fin 4 := ⟨pRank x, hb x⟩
  let j' : Fin 4 := ⟨j, lt_of_le_of_lt hj (hb x)⟩
  have hx := pWhitney x i j' rfl
  have hy := pWhitney y i j' hxy.symm
  exact Int.ofNat.inj (hx.symm.trans hy)

private def sumCalc : (k : ℕ) → (Fin k → ℤ) → ℤ
  | 0, _ => 0
  | k + 1, f => f 0 + sumCalc k (f ∘ Fin.succ)

private theorem sumCalc_eq (k : ℕ) (f : Fin k → ℤ) : sumCalc k f = ∑ j, f j := by
  induction k with
  | zero => simp [sumCalc]
  | succ k ih => rw [Fin.sum_univ_succ]; simp only [sumCalc, ih, Function.comp_apply]

/-- Computable Laplace expansion, including the empty determinant. -/
private def detCalc : {k : ℕ} → Matrix (Fin k) (Fin k) ℤ → ℤ
  | 0, _ => 1
  | k + 1, A => sumCalc (k + 1) fun j =>
      (-1) ^ j.val * A 0 j * detCalc (A.submatrix Fin.succ j.succAbove)

private theorem detCalc_eq_det {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) :
    detCalc A = A.det := by
  induction k with
  | zero => rw [Matrix.det_fin_zero]; rfl
  | succ k ih =>
    rw [Matrix.det_succ_row_zero]
    simp only [detCalc, ih, sumCalc_eq]

private def increasing (k : ℕ) : Finset (Fin k → Fin 4) :=
  Finset.univ.filter fun i => ∀ a b : Fin k, a < b → i a < i b

private theorem mem_increasing {k : ℕ} {i : Fin k → Fin 4} : i ∈ increasing k ↔ StrictMono i := by
  simp [increasing, StrictMono]

private def minorsTest (k : ℕ) : Prop :=
  ∀ i ∈ increasing k, ∀ j ∈ increasing k, 0 ≤ detCalc (whitney.submatrix i j)

private instance (k : ℕ) : Decidable (minorsTest k) := by
  unfold minorsTest
  infer_instance

private theorem minors_zero : minorsTest 0 := by decide
private theorem minors_one : minorsTest 1 := by decide
private theorem minors_two : minorsTest 2 := by decide
private theorem minors_three : minorsTest 3 := by decide
private theorem minors_four : minorsTest 4 := by decide

private theorem pAllMinors : AllMinors whitney := by
  intro k i j hi hj
  have hle := Fintype.card_le_of_injective i hi.injective
  simp only [Fintype.card_fin] at hle
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  have h : minorsTest k := by
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact minors_zero
    · exact minors_one
    · exact minors_two
    · exact minors_three
    · exact minors_four
  rw [← detCalc_eq_det]
  exact h i (mem_increasing.mpr hi) j (mem_increasing.mpr hj)

private theorem pTN : TN pRank := ⟨pLowerUniform, whitney, pWhitney, pAllMinors⟩

private abbrev S := Pᵒᵈ

private def sNode (i : Fin 14) : S := OrderDual.toDual (node i)
local instance : GradeMinOrder ℕ S := dualGradeMin P

set_option maxRecDepth 10000
set_option maxHeartbeats 0

/-- The obstruction is uniform over the entire label universe and all ties. -/
private theorem s_no_el_monotone {Λ : Type v} [LinearOrder Λ] (label : S → S → Λ)
    (hel : EL label) (hmono : MonotoneDescent label) : False := by
  obtain ⟨z, _, hunique⟩ := existsUnique_descents_zero hel (⊥ : S)
    ⟨sNode 9, by decide⟩
  have nonzero (a : S) (ha : (⊥ : S) ⋖ a) (hne : a ≠ z) : descents label ⊥ a ≠ 0 :=
    fun h => hne (hunique a ⟨ha, h⟩)
  have invert (last inner : S) (hl : (⊥ : S) ⋖ last) (hi : (⊥ : S) ⋖ inner)
      (h : label ⊥ inner < label ⊥ last ∧
        descents label ⊥ last = 1 ∧ descents label ⊥ inner = 2) : False := by
    have hh := hmono.le_descents hi hl rfl (labelIndex_le h.1.le)
    omega
  by_cases hleft : z = sNode 9 ∨ z = sNode 10
  · have h4 : sNode 12 ≠ z := by
      rcases hleft with rfl | rfl <;> decide
    have h3 : sNode 11 ≠ z := by
      rcases hleft with rfl | rfl <;> decide
    apply invert (sNode 12) (sNode 11) (by decide) (by decide)
    exact end_descent_inversion hel (s := ⊥) (last := sNode 12) (inner := sNode 11)
      (near := sNode 10) (a := sNode 7) (b := sNode 8) (c := sNode 6)
      (d := sNode 4) (e := sNode 5) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (nonzero (sNode 12) (by decide) h4) (nonzero (sNode 11) (by decide) h3)
  · have h1 : sNode 9 ≠ z := fun h => hleft (Or.inl h.symm)
    have h2 : sNode 10 ≠ z := fun h => hleft (Or.inr h.symm)
    apply invert (sNode 9) (sNode 10) (by decide) (by decide)
    exact end_descent_inversion hel (s := ⊥) (last := sNode 9) (inner := sNode 10)
      (near := sNode 11) (a := sNode 1) (b := sNode 2) (c := sNode 3)
      (d := sNode 4) (e := sNode 5) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (nonzero (sNode 9) (by decide) h1) (nonzero (sNode 10) (by decide) h2)

section Relabel

variable {A : Type a} {B : Type b} [LinearOrder A] [LinearOrder B] (e : A ↪o B)

private theorem rising_map (w : List A) : rising (w.map e) ↔ rising w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b w =>
      simp only [List.map_cons] at ih
      simp only [List.map_cons, rising, e.le_iff_le, ih]

private theorem lexLE_map (w z : List A) : lexLE (w.map e) (z.map e) ↔ lexLE w z := by
  induction w generalizing z with
  | nil => rfl
  | cons a w ih =>
    cases z with
    | nil => rfl
    | cons b z => simp only [List.map_cons, lexLE, e.lt_iff_lt, e.injective.eq_iff, ih]

/-- Order embeddings preserve all label comparisons, including ties. -/
private theorem el_relabel {V : Type u} [PartialOrder V] {label : V → V → A} (h : EL label) :
    EL (fun x y => e (label x y)) := by
  have hword (x : V) (c : List V) :
      word (fun x y => e (label x y)) x c = (word label x c).map e := by
    induction c generalizing x with
    | nil => rfl
    | cons z c ih => simp only [word, List.map_cons, ih]
  unfold EL at *
  simpa only [hword, rising_map, lexLE_map] using h

end Relabel

private def liftNat : ℕ ↪o ULift.{v} ℕ where
  toFun := ULift.up
  inj' := ULift.up_injective
  map_rel_iff' := Iff.rfl

private theorem pShellable : ELShellable.{0,v} P := by
  let label (e : {e : P × P // e.1 ⋖ e.2}) : ULift.{v} ℕ := liftNat (pLabel e.val.1 e.val.2)
  have hext : ExtendsCover (fun x y => liftNat (pLabel x y)) label := fun _ _ _ => rfl
  exact ⟨ULift.{v} ℕ, inferInstance, label, (coverEL_iff hext).mpr (el_relabel liftNat pEL)⟩

/-- Al Aithan Claim 5.1, with an arbitrary universe of totally ordered cover labels. -/
private theorem sNotCoverUMEL :
    letI : GradeMinOrder ℕ S := dualGradeMin P
    ¬ UMELShellable.{0,w} S := by
  let dualGrading : GradeMinOrder ℕ S := dualGradeMin P
  change ¬ UMELShellable.{0,w} S
  intro h
  obtain ⟨Λ, order, label, hl⟩ := h
  let _ := order
  have hEdge : (⊥ : S) ⋖ sNode 9 := by decide
  let f := extendCover label (label ⟨((⊥ : S), sNode 9), hEdge⟩)
  have hext : ExtendsCover f label := extendCover_extends _ _
  exact s_no_el_monotone f ((coverEL_iff hext).mp hl.el) (monotone_of_coverUMEL hext hl)

private theorem reverseAllLabelUniverses :
    ¬ (∀ (V : Type) [PartialOrder V] [BoundedOrder V] [Fintype V] [GradeMinOrder ℕ V],
        ELShellable.{0,v} V → TN (grade ℕ : V → ℕ) →
        letI : GradeMinOrder ℕ Vᵒᵈ := dualGradeMin V
        UMELShellable.{0,w} Vᵒᵈ) := by
  intro h
  exact sNotCoverUMEL (h P pShellable pTN)

/-- The reverse implication in Coron–Ferroni–Li Question 8.9. -/
def claim : Prop :=
  ∀ (V : Type) [PartialOrder V] [BoundedOrder V] [Fintype V] [GradeMinOrder ℕ V],
    ELShellable.{0, 0} V → TN (grade ℕ : V → ℕ) →
    letI : GradeMinOrder ℕ Vᵒᵈ := dualGradeMin V
    UMELShellable.{0, 0} Vᵒᵈ

/-- The proposed implication is false, witnessed by the dual of Figure 12. -/
theorem result : ¬ claim := reverseAllLabelUniverses.{0, 0}

end CoronFerroniLi.DualUMELRefutation
