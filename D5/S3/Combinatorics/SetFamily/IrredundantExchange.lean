/- GID: D5/S3/Combinatorics/SetFamily/IrredundantExchange
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SetFamily/IrredundantExchange
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact irredundant exchange for a finite cover of paired positions. -/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find

/-!
# Irredundant exchange for finite covers

When the number of labelled pairs is less than the number of factors,
minimize the size of an incident-edge-deficient vertex set over all choices
of endpoints. A further minimization over its branches ensures that every
replacement still has a private omission.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.SetFamily.IrredundantExchange

open Finset

variable {V E : Type*} [Fintype E]

private theorem exists_min_card {P : Finset V → Prop} (hex : ∃ A, P A) :
    ∃ A, P A ∧ ∀ B, P B → A.card ≤ B.card := by
  classical
  let h : ∃ n : ℕ, ∃ A, P A ∧ A.card = n := by
    obtain ⟨A, hA⟩ := hex
    exact ⟨A.card, A, hA, rfl⟩
  obtain ⟨A, hA, hcard⟩ := Nat.find_spec h
  exact ⟨A, hA, fun B hB => hcard.trans_le (Nat.find_min' h ⟨B, hB, rfl⟩)⟩

/-- Each edge is a labelled pair of endpoints. Repeated endpoints are permitted. -/
abbrev Owners (E V : Type*) := E → Bool → V

variable (o : Owners E V)

private def Touch (B : Finset V) (e : E) : Prop := ∃ s, o e s ∈ B

/-- Both endpoints of an edge belong to the given vertex set. -/
def Inside (B : Finset V) (e : E) : Prop := ∀ s, o e s ∈ B

private def Cross (B : Finset V) (e : E) : Prop := Touch o B e ∧ ¬ Inside o B e

private noncomputable def incident (B : Finset V) : Finset E := by
  classical exact univ.filter (Touch o B)

/-- The labelled edges with both endpoints in the given vertex set. -/
noncomputable def internal (B : Finset V) : Finset E := by
  classical exact univ.filter (Inside o B)

@[simp] private theorem mem_incident {B : Finset V} {e : E} :
    e ∈ incident o B ↔ Touch o B e := by
  classical simp [incident]

/-- An edge belongs to the internal edge set exactly when both endpoints belong. -/
@[simp] theorem mem_internal {B : Finset V} {e : E} :
    e ∈ internal o B ↔ Inside o B e := by
  classical simp [internal]

private theorem internal_subset_incident (B : Finset V) : internal o B ⊆ incident o B :=
  fun _ he => (mem_incident o).mpr ⟨false, (mem_internal o).mp he false⟩

omit [Fintype E] in
private theorem inside_mono {B C : Finset V} (hBC : B ⊆ C) {e : E}
    (he : Inside o B e) : Inside o C e := fun s => hBC (he s)

omit [Fintype E] in
private theorem cross_iff {B : Finset V} {e : E} :
    Cross o B e ↔ ∃ s : Bool, o e s ∈ B ∧ o e (!s) ∉ B := by
  classical
  constructor
  · rintro ⟨⟨s, hs⟩, hn⟩
    refine ⟨s, hs, fun ht => hn ?_⟩
    cases s <;> intro t <;> cases t <;> assumption
  · rintro ⟨s, hs, hn⟩
    exact ⟨⟨s, hs⟩, fun h => hn (h (!s))⟩

omit [Fintype E] in
/-- A nonempty vertex set whose every nontrivial cut is crossed needs at least
one fewer edge than vertices. This counts labelled edges, including multiplicities. -/
private theorem card_le_edges_add_one {A : Finset V} (hne : A.Nonempty) (F : Finset E)
    (hcut : ∀ B, B.Nonempty → B ⊂ A → ∃ e ∈ F, Inside o A e ∧ Cross o B e) :
    A.card ≤ F.card + 1 := by
  classical
  let seen : Finset V → Finset E := fun B => F.filter (Inside o B)
  have bound (n : ℕ) (B : Finset V) (hB : B ⊆ A) (hBn : B.Nonempty)
      (hn : A.card - B.card = n) : A.card + (seen B).card ≤ B.card + F.card := by
    induction n using Nat.strong_induction_on generalizing B with
    | h n ih =>
      by_cases hEq : B = A
      · subst B
        exact Nat.add_le_add_left (card_filter_le _ _) _
      have hbProper := Finset.ssubset_iff_subset_ne.mpr ⟨hB, hEq⟩
      obtain ⟨e, heF, heA, heB⟩ := hcut B hBn hbProper
      obtain ⟨s, hs, ht⟩ := (cross_iff o).mp heB
      let C := insert (o e (!s)) B
      have hBC : B ⊆ C := fun _ h => mem_insert_of_mem h
      have hC : C ⊆ A := insert_subset_iff.mpr ⟨heA (!s), hB⟩
      have hCn : C.Nonempty := ⟨_, mem_insert_self _ _⟩
      have hcardC : C.card = B.card + 1 := card_insert_of_notMem ht
      have hseen : seen B ⊂ seen C := by
        apply (Finset.ssubset_iff_of_subset ?_).mpr
        · refine ⟨e, mem_filter.mpr ⟨heF, ?_⟩, fun h => ht ((mem_filter.mp h).2 (!s))⟩
          cases s <;> intro t <;> cases t
          all_goals first | exact mem_insert_self _ _ | exact hBC hs
        · intro f hf
          exact mem_filter.mpr ⟨(mem_filter.mp hf).1, inside_mono o hBC (mem_filter.mp hf).2⟩
      have hcLe := card_le_card hC
      have hbLt := card_lt_card hbProper
      have hseenLt := card_lt_card hseen
      have hstep := ih (A.card - C.card) (by omega) C hC hCn rfl
      omega
  obtain ⟨v, hv⟩ := hne
  have h := bound (A.card - ({v} : Finset V).card) {v}
    (singleton_subset_iff.mpr hv) ⟨v, mem_singleton_self _⟩ rfl
  simp only [card_singleton] at h
  omega

variable {o}

/-- Omitting supports of the two gaps in each block. A singleton is represented
by using the same gap at both Boolean positions. -/
abbrev Omits (E V : Type*) := E → Bool → V → Prop

private def Respects (D : Omits E V) (o : Owners E V) : Prop := ∀ e s, D e s (o e s)

/-- Moving a crossing endpoint out of a tight side contradicts minimal
incidence across all owner assignments. -/
private theorem support_on_side {D : Omits E V} {A B : Finset V} {e : E} {s : Bool}
    (hown : Respects D o) (hB : B ⊂ A)
    (hminimal : ∀ p, Respects D p → ∀ C, C.card < A.card → C.card ≤ (incident p C).card)
    (hs : o e s ∈ B) (ht : o e (!s) ∉ B)
    (htight : (incident o B).card = B.card) :
    ∀ i, D e s i → i ∈ B := by
  classical
  intro i hi
  by_contra hin
  let p : Owners E V := fun f t => if f = e ∧ t = s then i else o f t
  have hp : Respects D p := by
    intro f t
    by_cases h : f = e ∧ t = s
    · obtain ⟨rfl, rfl⟩ := h
      simpa [p] using hi
    · simpa [p, h] using hown f t
  have hle : incident p B ⊆ (incident o B).erase e := by
    intro f hf
    obtain ⟨t, ht'⟩ := (mem_incident p).mp hf
    have hne : f ≠ e := by
      rintro rfl
      by_cases hts : t = s
      · exact hin (by simpa [p, hts] using ht')
      · have htopp : t = !s := by cases s <;> cases t <;> simp_all
        exact ht (by simpa [p, hts, htopp] using ht')
    exact mem_erase.mpr ⟨hne, (mem_incident o).mpr ⟨t, by simpa [p, hne] using ht'⟩⟩
  have he : e ∈ incident o B := (mem_incident o).mpr ⟨s, hs⟩
  have hstrict := card_erase_lt_of_mem he
  have hleCard := card_le_card hle
  have hmin := hminimal p hp B (card_lt_card hB)
  omega

private def UniqueCross (B : Finset V) (f : E) : Prop :=
  Cross o B f ∧ ∀ e, Cross o B e → e = f

open Classical in
private theorem incident_split {A B : Finset V} (hB : B ⊆ A) :
    incident o B ∪ incident o (A \ B) = incident o A := by
  ext e
  simp only [mem_union, mem_incident, Touch]
  constructor
  · rintro (⟨s, hs⟩ | ⟨s, hs⟩)
    · exact ⟨s, hB hs⟩
    · exact ⟨s, (mem_sdiff.mp hs).1⟩
  · rintro ⟨s, hs⟩
    by_cases h : o e s ∈ B
    · exact Or.inl ⟨s, h⟩
    · exact Or.inr ⟨s, mem_sdiff.mpr ⟨hs, h⟩⟩

open Classical in
private theorem cross_of_mem_inter {A B : Finset V} {e : E}
    (hB : B ⊆ A) (he : e ∈ incident o B ∩ incident o (A \ B)) :
    Cross o B e ∧ Inside o A e ∧ Cross o (A \ B) e := by
  obtain ⟨hs, ht⟩ := mem_inter.mp he
  obtain ⟨s, hs⟩ := (mem_incident o).mp hs
  obtain ⟨t, ht⟩ := (mem_incident o).mp ht
  exact ⟨⟨⟨s, hs⟩, fun h => (mem_sdiff.mp ht).2 (h t)⟩,
    by
      have hne : s ≠ t := fun h => (mem_sdiff.mp ht).2 (h ▸ hs)
      intro u
      cases s <;> cases t <;> cases u <;> first
        | contradiction
        | exact hB hs
        | exact (mem_sdiff.mp ht).1,
    ⟨⟨t, ht⟩, fun h => (mem_sdiff.mp (h s)).2 hs⟩⟩

omit [Fintype E] in
open Classical in
private theorem cut_complement {A B : Finset V}
    (hclosed : ∀ e, Touch o A e → Inside o A e) (hB : B ⊆ A) {e : E} :
    Cross o B e ↔ Cross o (A \ B) e := by
  constructor
  · intro he
    obtain ⟨s, hs, ht⟩ := (cross_iff o).mp he
    have hA := hclosed e ⟨s, hB hs⟩
    refine (cross_iff o).mpr ⟨!s, mem_sdiff.mpr ⟨hA (!s), ht⟩, ?_⟩
    simpa using fun h : o e s ∈ A \ B => (mem_sdiff.mp h).2 hs
  · intro he
    obtain ⟨s, hs, ht⟩ := (cross_iff o).mp he
    have hA := hclosed e ⟨s, (mem_sdiff.mp hs).1⟩
    have htB : o e (!s) ∈ B := by
      by_contra hn
      exact ht (mem_sdiff.mpr ⟨hA (!s), hn⟩)
    refine (cross_iff o).mpr ⟨!s, htB, ?_⟩
    simpa using (mem_sdiff.mp hs).2

private theorem cut_card {A B : Finset V} {f : E}
    (hclosed : ∀ e, Touch o A e → Inside o A e) (hB : B ⊂ A) (hBn : B.Nonempty)
    (hminimal : ∀ C, C.card < A.card → C.card ≤ (incident o C).card)
    (hcard : (incident o A).card + 1 = A.card) (hcut : UniqueCross (o := o) B f) :
    (incident o B).card = B.card ∧ (internal o B).card + 1 = B.card := by
  classical
  have hsub := (Finset.ssubset_iff_subset_ne.mp hB).1
  have hRest : A \ B ⊂ A := by
    obtain ⟨v, hv⟩ := hBn
    exact (Finset.ssubset_iff_of_subset sdiff_subset).mpr
      ⟨v, hsub hv, fun h => (mem_sdiff.mp h).2 hv⟩
  have hinter : incident o B ∩ incident o (A \ B) = {f} := by
    ext e
    rw [mem_singleton]
    constructor
    · intro he
      exact hcut.2 e (cross_of_mem_inter hsub he).1
    · rintro rfl
      exact mem_inter.mpr ⟨(mem_incident o).mpr hcut.1.1,
        (mem_incident o).mpr ((cut_complement hclosed hsub).mp hcut.1).1⟩
  have hsum := card_union_add_card_inter (incident o B) (incident o (A \ B))
  rw [incident_split hsub, hinter, card_singleton, hcard] at hsum
  have hpartition := card_sdiff_add_card_eq_card hsub
  have hminB := hminimal B (card_lt_card hB)
  have hminRest := hminimal (A \ B) (card_lt_card hRest)
  have hfilter : (incident o B).erase f = internal o B := by
    ext e
    simp only [mem_erase, mem_incident, mem_internal]
    constructor
    · rintro ⟨hne, ht⟩
      by_contra hn
      exact hne (hcut.2 e ⟨ht, hn⟩)
    · intro hi
      exact ⟨fun h => hcut.1.2 (h ▸ hi), ⟨false, hi false⟩⟩
  have herase := card_erase_add_one ((mem_incident o).mpr hcut.1.1)
  rw [hfilter] at herase
  omega

private theorem exists_closed_owners [Fintype V] {D : Omits E V}
    (hcover : ∀ e s, ∃ i, D e s i) (hcard : Fintype.card E < Fintype.card V) :
    ∃ o, Respects D o ∧ ∃ A : Finset V, A.Nonempty ∧
      (internal o A).card + 1 = A.card ∧
      (incident o A).card + 1 = A.card ∧
      (∀ e, Touch o A e → Inside o A e) ∧
      (∀ B, B.Nonempty → B ⊂ A → ∃ e, Inside o A e ∧ Cross o B e) ∧
      (∀ p, Respects D p → ∀ B : Finset V,
        B.card < A.card → B.card ≤ (incident p B).card) := by
  classical
  let P : Finset V → Prop := fun A =>
    ∃ p, Respects D p ∧ (incident p A).card < A.card
  have hex : ∃ A, P A := by
    let p : Owners E V := fun e s => (hcover e s).choose
    refine ⟨univ, p, fun e s => (hcover e s).choose_spec, ?_⟩
    have h := card_le_univ (incident p (univ : Finset V))
    simpa only [card_univ] using h.trans_lt hcard
  obtain ⟨A, ⟨o, ho, hdef⟩, hmin⟩ := exists_min_card hex
  have hminimal (p : Owners E V) (hp : Respects D p) (B : Finset V)
      (hB : B.card < A.card) : B.card ≤ (incident p B).card := by
    by_contra! hn
    exact (Nat.not_le_of_gt hB) (hmin B ⟨p, hp, hn⟩)
  have hA : A.Nonempty := card_pos.mp (Nat.zero_lt_of_lt hdef)
  have hcuts (B : Finset V) (hBn : B.Nonempty) (hB : B ⊂ A) :
      ∃ e, Inside o A e ∧ Cross o B e := by
    have hsub := (Finset.ssubset_iff_subset_ne.mp hB).1
    obtain ⟨v, hv⟩ := hBn
    have hRest : A \ B ⊂ A := (Finset.ssubset_iff_of_subset sdiff_subset).mpr
      ⟨v, hsub hv, fun h => (mem_sdiff.mp h).2 hv⟩
    have hbLo := hminimal o ho B (card_lt_card hB)
    have hcLo := hminimal o ho (A \ B) (card_lt_card hRest)
    have hsum := card_union_add_card_inter (incident o B) (incident o (A \ B))
    rw [incident_split hsub] at hsum
    have hpartition := card_sdiff_add_card_eq_card hsub
    have hpos : 0 < (incident o B ∩ incident o (A \ B)).card := by omega
    obtain ⟨e, he⟩ := card_pos.mp hpos
    have h := cross_of_mem_inter hsub he
    exact ⟨e, h.2.1, h.1⟩
  have hnum := card_le_edges_add_one o hA (internal o A) (by
    intro B hBn hB
    obtain ⟨e, heA, heB⟩ := hcuts B hBn hB
    exact ⟨e, (mem_internal o).mpr heA, heA, heB⟩)
  have hsub := internal_subset_incident o A
  have hle := card_le_card hsub
  have heq : internal o A = incident o A :=
    eq_of_subset_of_card_le hsub (by omega)
  have hclosed (e : E) (he : Touch o A e) : Inside o A e := by
    rw [← mem_internal o, heq]
    exact (mem_incident o).mpr he
  exact ⟨o, ho, A, hA, by omega, by omega, hclosed, hcuts, hminimal⟩

private theorem exists_rooted_cut {A : Finset V} {r : V} (hr : r ∈ A)
    (hclosed : ∀ e, Touch o A e → Inside o A e)
    (hcuts : ∀ B, B.Nonempty → B ⊂ A → ∃ e, Inside o A e ∧ Cross o B e)
    (hcard : (internal o A).card + 1 = A.card) {f : E} (hf : Inside o A f) :
    ∃ B, B.Nonempty ∧ B ⊂ A ∧ r ∉ B ∧ UniqueCross (o := o) B f := by
  classical
  have hmem := (mem_internal o).mpr hf
  have hn : ¬ ∀ B : Finset V, B.Nonempty → B ⊂ A →
      ∃ e ∈ (internal o A).erase f, Inside o A e ∧ Cross o B e := by
    intro h
    have hlo := card_le_edges_add_one o (show A.Nonempty from ⟨r, hr⟩) _ h
    have hstep := card_erase_add_one hmem
    omega
  push Not at hn
  obtain ⟨B, hBn, hB, hn⟩ := hn
  have hsub := (Finset.ssubset_iff_subset_ne.mp hB).1
  have hunique (e : E) (he : Cross o B e) : e = f := by
    by_contra hne
    obtain ⟨s, hs⟩ := he.1
    have heA := hclosed e ⟨s, hsub hs⟩
    exact hn e (mem_erase.mpr ⟨hne, (mem_internal o).mpr heA⟩) heA he
  obtain ⟨e, _, he⟩ := hcuts B hBn hB
  have hout : UniqueCross (o := o) B f := ⟨hunique e he ▸ he, hunique⟩
  by_cases hrB : r ∈ B
  · obtain ⟨v, hvA, hvB⟩ := (Finset.ssubset_iff_of_subset hsub).mp hB
    refine ⟨A \ B, ⟨v, mem_sdiff.mpr ⟨hvA, hvB⟩⟩,
      (Finset.ssubset_iff_of_subset sdiff_subset).mpr
        ⟨r, hr, fun h => (mem_sdiff.mp h).2 hrB⟩,
      fun h => (mem_sdiff.mp h).2 hrB, ?_⟩
    exact ⟨(cut_complement hclosed hsub).mp hout.1,
      fun e h => hout.2 e ((cut_complement hclosed hsub).mpr h)⟩
  · exact ⟨B, hBn, hB, hrB, hout⟩

omit [Fintype E] in
private theorem subset_of_rooted_cuts {A B P : Finset V} {r : V} {t f : E}
    (hr : r ∈ A) (hrB : r ∉ B) (hrP : r ∉ P)
    (hB : B ⊆ A) (hP : P ⊆ A) (hBn : B.Nonempty)
    (hcuts : ∀ C, C.Nonempty → C ⊂ A → ∃ e, Inside o A e ∧ Cross o C e)
    (hcutB : UniqueCross (o := o) B f) (hcutP : UniqueCross (o := o) P t)
    (hfP : Inside o P f) : B ⊆ P := by
  classical
  have hU : B ∪ P ⊆ A := union_subset hB hP
  have hUproper : B ∪ P ⊂ A :=
    (Finset.ssubset_iff_of_subset hU).mpr ⟨r, hr, by simp [hrB, hrP]⟩
  obtain ⟨e, _, he⟩ := hcuts (B ∪ P) (hBn.mono subset_union_left) hUproper
  have hnotB : ¬ Inside o B e := fun h => he.2 (inside_mono o subset_union_left h)
  have hnotP : ¬ Inside o P e := fun h => he.2 (inside_mono o subset_union_right h)
  obtain ⟨s, hs⟩ := he.1
  have htU : Cross o (B ∪ P) t := by
    rcases mem_union.mp hs with hs | hs
    · have hef := hcutB.2 e ⟨⟨s, hs⟩, hnotB⟩
      exact (hnotP (hef ▸ hfP)).elim
    · exact hcutP.2 e ⟨⟨s, hs⟩, hnotP⟩ ▸ he
  have htOutside (s : Bool) (hsP : o t s ∉ P) : o t s ∉ B := by
    intro hsB
    obtain ⟨v, hv⟩ := hcutP.1.1
    have hvs : v ≠ s := fun h => hsP (h ▸ hv)
    apply htU.2
    intro w
    cases s <;> cases v <;> cases w
    all_goals first | contradiction | exact mem_union_left _ hsB | exact mem_union_right _ hv
  intro x hx
  by_contra hxP
  have hdiff : B \ P ⊆ A := sdiff_subset.trans hB
  have hdproper : B \ P ⊂ A :=
    (Finset.ssubset_iff_of_subset hdiff).mpr
      ⟨r, hr, fun h => hrB (mem_sdiff.mp h).1⟩
  obtain ⟨e, _, he⟩ := hcuts (B \ P) ⟨x, mem_sdiff.mpr ⟨hx, hxP⟩⟩ hdproper
  obtain ⟨s, hs⟩ := he.1
  obtain ⟨hsB, hsP⟩ := mem_sdiff.mp hs
  have hef : e ≠ f := fun eq => hsP (eq ▸ hfP s)
  have het : e ≠ t := fun eq => (htOutside s (eq ▸ hsP)) (eq ▸ hsB)
  have heB : Inside o B e := by
    by_contra hn
    exact hef (hcutB.2 e ⟨⟨s, hsB⟩, hn⟩)
  have heP : ¬ Touch o P e := by
    intro htouch
    exact het (hcutP.2 e ⟨htouch, fun h => hsP (h s)⟩)
  exact he.2 (fun v => mem_sdiff.mpr ⟨heB v, fun hv => heP ⟨v, hv⟩⟩)

/-- A permitted replacement must omit both gaps of its block. Any gap it
omits must be omitted by at least one endpoint factor. `Realized` restricts
the available omission supports to those supplied by the application. -/
def CanReplace (D : Omits E V) (Realized : (E → Bool → Prop) → Prop) : Prop :=
  ∀ f i j, D f false i → D f true j →
    ∃ U : E → Bool → Prop,
      Realized U ∧ (∀ s, U f s) ∧ ∀ e s, U e s → D e s i ∨ D e s j

/-- Every omission position is covered by a retained factor or an internal replacement. -/
def ExchangeCovers (o : Owners E V) (D : Omits E V)
    (U : E → E → Bool → Prop) (B : Finset V) : Prop :=
  ∀ e s, (∃ i ∉ B, D e s i) ∨ (∃ f, Inside o B f ∧ U f e s)

open Classical in
/-- With fewer blocks than old factors, some exchange deletes one factor in total
and leaves a private gap for each retained old factor and each replacement.
The only hypotheses are coverage, private old gaps, and local pair replacements. -/
theorem irredundant_exchange [Fintype V] (D : Omits E V)
    (Realized : (E → Bool → Prop) → Prop)
    (hsize : Fintype.card E < Fintype.card V)
    (hcover : ∀ e s, ∃ i, D e s i)
    (hprivate : ∀ i, ∃ e s, D e s i ∧ ∀ j, D e s j → j = i)
    (hreplace : CanReplace D Realized) :
    ∃ (o : Owners E V) (B : Finset V) (U : E → E → Bool → Prop),
      ((univ : Finset V) \ B).card + (internal o B).card + 1 = Fintype.card V ∧
      (∀ f, Realized (U f)) ∧
      ExchangeCovers o D U B ∧
      (∀ i ∉ B, ∃ e s, D e s i ∧ (∀ j ∉ B, D e s j → j = i) ∧
        ∀ f, Inside o B f → ¬ U f e s) ∧
      (∀ f, Inside o B f → ∃ e s, U f e s ∧ (∀ i ∉ B, ¬ D e s i) ∧
        ∀ g, Inside o B g → g ≠ f → ¬ U g e s) := by
  classical
  obtain ⟨o, ho, A, hA, hcount, hinc, hclosed, hcuts, hminimal⟩ :=
    exists_closed_owners hcover hsize
  obtain ⟨r, hr⟩ := hA
  have hex (f : E) := hreplace f (o f false) (o f true) (ho f false) (ho f true)
  let U : E → E → Bool → Prop := fun f => (hex f).choose
  have hU (f : E) := (hex f).choose_spec
  let Allowed (P : Finset V) := P = A ∨
    P.Nonempty ∧ P ⊂ A ∧ r ∉ P ∧ ∃ f, UniqueCross (o := o) P f
  have hwhole : ExchangeCovers o D U A := by
    intro e s
    by_cases he : o e s ∈ A
    · exact Or.inr ⟨e, hclosed e ⟨s, he⟩, (hU e).2.1 s⟩
    · exact Or.inl ⟨o e s, he, ho e s⟩
  obtain ⟨P, ⟨hAllowed, hvalid⟩, hmin⟩ :=
    exists_min_card (P := fun P => Allowed P ∧ ExchangeCovers o D U P)
      ⟨A, Or.inl rfl, hwhole⟩
  have hlen : (internal o P).card + 1 = P.card := by
    rcases hAllowed with h | ⟨hn, ht, _, f, hf⟩
    · simpa [h] using hcount
    · exact (cut_card hclosed ht hn (hminimal o ho) hinc hf).2
  have htotal := card_sdiff_add_card_eq_card (subset_univ P)
  rw [card_univ, ← hlen] at htotal
  refine ⟨o, P, U, by omega, fun f => (hU f).1, hvalid, ?_, ?_⟩
  · intro i hi
    obtain ⟨e, s, hD, hpriv⟩ := hprivate i
    refine ⟨e, s, hD, fun j _ => hpriv j, ?_⟩
    intro f hf hUf
    rcases (hU f).2.2 e s hUf with h | h
    · exact hi (hpriv _ h ▸ hf false)
    · exact hi (hpriv _ h ▸ hf true)
  · intro f hf
    have hfA : Inside o A f := by
      rcases hAllowed with h | ⟨_, h, _, _, _⟩
      · simpa [h] using hf
      · exact inside_mono o (Finset.ssubset_iff_subset_ne.mp h).1 hf
    obtain ⟨B, hBn, hB, hrB, hcut⟩ := exists_rooted_cut hr hclosed hcuts hcount hfA
    have hBP : B ⊂ P := by
      have hsub : B ⊆ P := by
        rcases hAllowed with h | ⟨_, hP, hrP, t, ht⟩
        · exact h ▸ (Finset.ssubset_iff_subset_ne.mp hB).1
        · exact subset_of_rooted_cuts hr hrB hrP (Finset.ssubset_iff_subset_ne.mp hB).1
            (Finset.ssubset_iff_subset_ne.mp hP).1 hBn hcuts hcut ht hf
      obtain ⟨s, _, ht⟩ := (cross_iff o).mp hcut.1
      exact (Finset.ssubset_iff_of_subset hsub).mpr ⟨_, hf (!s), ht⟩
    have hBsub := (Finset.ssubset_iff_subset_ne.mp hBP).1
    obtain ⟨s, hs, ht⟩ := (cross_iff o).mp hcut.1
    have htight := (cut_card hclosed hB hBn (hminimal o ho) hinc hcut).1
    have hsupport := support_on_side ho hB hminimal hs ht htight
    have hother (g : E) (hg : g ≠ f) (hu : U g f s) : Inside o B g := by
      have htouch : Touch o B g := by
        rcases (hU g).2.2 f s hu with h | h
        · exact ⟨false, hsupport _ h⟩
        · exact ⟨true, hsupport _ h⟩
      by_contra hn
      exact hg (hcut.2 g ⟨htouch, hn⟩)
    have hn : ¬ ∃ g, Inside o B g ∧ U g f s := by
      rintro ⟨g, hg, hUg⟩
      have hvalidB : ExchangeCovers o D U B := by
        intro e t
        by_cases he : o e t ∈ B
        · by_cases hin : Inside o B e
          · exact Or.inr ⟨e, hin, (hU e).2.1 t⟩
          · have hef := hcut.2 e ⟨⟨t, he⟩, hin⟩
            subst e
            have hts : t = s := by
              by_contra hne
              have hts : t = !s := by cases t <;> cases s <;> simp_all
              exact ht (hts ▸ he)
            exact Or.inr ⟨g, hg, hts ▸ hUg⟩
        · exact Or.inl ⟨o e t, he, ho e t⟩
      have hlo := hmin B ⟨Or.inr ⟨hBn, hB, hrB, f, hcut⟩, hvalidB⟩
      exact (Nat.not_le_of_gt (card_lt_card hBP)) hlo
    exact ⟨f, s, (hU f).2.1 s, fun i hi h => hi (hBsub (hsupport i h)),
      fun g _ hne hu => hn ⟨g, hother g hne hu, hu⟩⟩

end D5.S3.Combinatorics.SetFamily.IrredundantExchange
