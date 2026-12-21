/- GID: D5/S3/Combinatorics/Poset/RecursiveAtomOrdering
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/RecursiveAtomOrdering
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Recursive atom orderings give a lexicographic single-vertex exchange of cover paths. -/
import D5.S3.Combinatorics.Poset.IntervalCoverPaths
import Mathlib.Data.List.Lex
import Mathlib.Order.Prod.Lex.Basic

open Finset
namespace AtomOrdering

variable {α : Type*} [PartialOrder α]

abbrev Atoms (p : α) := {x : α // p ⋖ x}

def Before {p : α} (ord : LinearOrder (Atoms p)) (a b : Atoms p) : Prop :=
  @LT.lt _ ord.toLT a b

def R2 {p : α} (ord : LinearOrder (Atoms p)) : Prop :=
  ∀ a b : Atoms p, Before ord a b → ∀ y : α, a.val < y → b.val < y →
    ∃ c : Atoms p, Before ord c b ∧ ∃ z : α, b.val ⋖ z ∧ c.val < z ∧ z ≤ y

private def Previous {p : α} (ord : LinearOrder (Atoms p)) (b : Atoms p) (z : α) : Prop :=
  ∃ a : Atoms p, Before ord a b ∧ a.val ≤ z

private def Priority {p : α} (ord : LinearOrder (Atoms p)) (b : Atoms p)
    (next : LinearOrder (Atoms b.val)) : Prop :=
  ∀ x y : Atoms b.val, Previous ord b x.val → ¬ Previous ord b y.val → Before next x y

inductive Recursive : (p : α) → LinearOrder (Atoms p) → Prop
  | step {p : α} (ord : LinearOrder (Atoms p)) (r2 : R2 ord)
      (next : ∀ b : Atoms p, LinearOrder (Atoms b.val))
      (first : ∀ b, Priority ord b (next b))
      (recur : ∀ b, Recursive b.val (next b)) : Recursive p ord

def Local (p : α) : Prop :=
  ∀ {a b y : α}, p ⋖ a → p ⋖ b → a ≠ b → a ≤ y → b ≤ y →
    ∃ z, a ⋖ z ∧ b ⋖ z ∧ z ≤ y

private theorem local_r2 {p : α} (hp : Local p) (ord : LinearOrder (Atoms p)) : R2 ord := by
  intro a b hab y hay hby
  have hne : a.val ≠ b.val := by
    intro he
    have h : a = b := Subtype.ext he
    subst b
    exact @lt_irrefl _ ord.toPreorder a hab
  obtain ⟨z, h₁, h₂, h₃⟩ := hp a.property b.property
    hne hay.le hby.le
  exact ⟨a, hab, z, h₂, h₁.lt, h₃⟩

variable [Finite α]

@[instance_reducible] noncomputable def priorityOrder {p : α} (ord : LinearOrder (Atoms p)) (b : Atoms p) :
    LinearOrder (Atoms b.val) := by
  classical
  letI := Fintype.ofFinite (Atoms b.val)
  let key (x : Atoms b.val) : ℕ ×ₗ Fin (Fintype.card (Atoms b.val)) :=
    toLex (if Previous ord b x.val then 0 else 1, Fintype.equivFin _ x)
  exact LinearOrder.lift' key (fun _ _ h =>
    (Fintype.equivFin _).injective (congrArg (fun z => (ofLex z).2) h))

private theorem priorityOrder_first {p : α} (ord : LinearOrder (Atoms p)) (b : Atoms p) :
    Priority ord b (priorityOrder ord b) := by
  classical
  intro x y hx hy
  change @LT.lt _ (priorityOrder ord b).toLT x y
  unfold priorityOrder
  apply Prod.Lex.left
  simp [hx, hy]

private noncomputable def above (p : α) : Finset α := by
  classical
  letI := Fintype.ofFinite α
  exact univ.filter (p < ·)

private theorem above_strict {p q : α} (h : p < q) : above q ⊂ above p := by
  classical
  refine (ssubset_iff_of_subset (fun a ha => ?_)).mpr ⟨q, ?_, ?_⟩
  · have ha' : q < a := by simpa [above] using ha
    simpa only [above, mem_filter, mem_univ, true_and] using h.trans ha'
  · simpa only [above, mem_filter, mem_univ, true_and] using h
  · simp [above]

theorem recursive_of_r2 {p : α} (ord : LinearOrder (Atoms p)) (hr2 : R2 ord)
    (h : ∀ x, p < x → Local x) : Recursive p ord := by
  apply Recursive.step ord hr2 (priorityOrder ord) (priorityOrder_first ord)
  intro b
  exact recursive_of_r2 (priorityOrder ord b) (local_r2 (h b.val b.property.lt) _)
    (fun x hx => h x (b.property.lt.trans hx))
termination_by (above p).card
decreasing_by exact card_lt_card (above_strict b.property.lt)

end AtomOrdering

/-!
# Recursive atom orders shell saturated chains

The local cover order depends on the entire prefix, as in Wachs,
*Poset Topology*, Definition 4.2.1. The proof uses the first common vertex
after two paths diverge.
-/

set_option autoImplicit false

namespace RecursiveAtomShelling

open IntervalCoverPaths

variable {α : Type*} [PartialOrder α]

/-- The covers of the current vertex. In a principal upper interval these
are exactly its atoms. -/
abbrev Covers (x : α) := {a : α // x ⋖ a}

/-- Positions in the cover order at each rooted vertex. The list contains
the strictly earlier vertices of the root, in reverse order. -/
abbrev CoverOrder (α : Type*) [PartialOrder α] :=
  (root : List α) → (x : α) → Covers x ↪ ℕ

/-- A child cover is promoted when it lies above an earlier sibling of its parent. -/
def Promoted (order : CoverOrder α) (root : List α) {x : α}
    (a : Covers x) (z : Covers a.val) : Prop :=
  ∃ k : Covers x, order root x k < order root x a ∧ k.val < z.val

/-- Recursive atom-ordering conditions at every extension of a root.
The child order puts promoted covers first. The exchange clause uses
Wachs's strict comparison with the earlier atom. In a ranked poset this
comparison is a cover, as in Sagan–Sundaram. At height at most one the
conditions are vacuous. -/
inductive IsRAOFrom (order : CoverOrder α) : List α → α → Prop
  | node {root : List α} {x : α}
      (children : ∀ a : Covers x, IsRAOFrom order (x :: root) a.val)
      (promote : ∀ (a : Covers x) (z w : Covers a.val),
        Promoted order root a z → ¬ Promoted order root a w →
        order (x :: root) a.val z < order (x :: root) a.val w)
      (exchange : ∀ (a b : Covers x) (y : α), order root x a < order root x b →
        a.val < y → b.val < y →
        ∃ z : Covers b.val, Promoted order root b z ∧ z.val ≤ y) :
      IsRAOFrom order root x

/-- The sequence of cover positions along a saturated path. -/
def pathCode (order : CoverOrder α) (root : List α) :
    {x y : α} → SaturatedChain x y → List ℕ
  | _, _, .nil _ => []
  | x, _, .cons h tail => order root x ⟨_, h⟩ :: pathCode order (x :: root) tail

theorem pathCode_injective (order : CoverOrder α) (root : List α) {x y : α} :
    Function.Injective (fun c : SaturatedChain x y => pathCode order root c) := by
  intro c
  induction c generalizing root with
  | nil =>
    intro d _
    exact (eq_nil _ d).symm
  | @cons x a y h c ih =>
    intro d he
    cases d with
    | nil => exact (h.lt.not_ge c.le).elim
    | @cons _ b _ hb d =>
      simp only [pathCode, List.cons.injEq] at he
      have hab : a = b := congrArg Subtype.val ((order root x).injective he.1)
      subst b
      rw [ih _ he.2]


/-- The initial vertex is the sole vertex of a path with no edges. -/
@[simp] theorem chainVertices_nil (x : α) : chainVertices (.nil x) = {x} := by
  ext v
  change v ∈ [x] ↔ v ∈ ({x} : Set α)
  simp

/-- Adding a first edge adds its lower endpoint to the vertex set. -/
@[simp] theorem chainVertices_cons {x y z : α} (h : x ⋖ y) (c : SaturatedChain y z) :
    chainVertices (.cons h c) = insert x (chainVertices c) := by
  ext v
  change v ∈ x :: _ ↔ v ∈ insert x (chainVertices c)
  rw [List.mem_cons, Set.mem_insert_iff]
  rfl

private theorem chainVertices_bounds {x y u : α} (c : SaturatedChain x y)
    (hu : u ∈ chainVertices c) : x ≤ u ∧ u ≤ y := by
  induction c with
  | nil x =>
    have he : u = x := by simpa using hu
    subst u
    exact ⟨le_rfl, le_rfl⟩
  | cons h tail ih =>
    rw [chainVertices_cons, Set.mem_insert_iff] at hu
    rcases hu with rfl | hu
    · exact ⟨le_rfl, h.le.trans tail.le⟩
    · exact ⟨h.le.trans (ih hu).1, (ih hu).2⟩

theorem left_mem_chainVertices {x y : α} (c : SaturatedChain x y) :
    x ∈ chainVertices c := by
  cases c <;> simp

theorem right_mem_chainVertices {x y : α} (c : SaturatedChain x y) :
    y ∈ chainVertices c := by
  induction c with
  | nil => simp
  | cons h t ih => rw [chainVertices_cons]; exact Set.mem_insert_of_mem _ ih

private theorem vertices_isChain {x y : α} (c : SaturatedChain x y) :
    IsChain (· ≤ ·) (chainVertices c) := by
  induction c with
  | nil => rw [chainVertices_nil]; exact IsChain.singleton
  | cons h t ih => rw [chainVertices_cons]; exact ih.insert fun _ hu _ => Or.inl (h.lt.le.trans (chainVertices_bounds t hu).1)

private theorem mem_vertices_of_comparable {x y u : α}
    (c : SaturatedChain x y) (hx : x ≤ u) (hy : u ≤ y)
    (hu : ∀ v ∈ chainVertices c, v ≤ u ∨ u ≤ v) : u ∈ chainVertices c := by
  induction c with
  | nil => simpa only [chainVertices_nil, Set.mem_singleton_iff] using le_antisymm hy hx
  | @cons x z y h t ih =>
    by_cases he : u = x
    · exact he.symm ▸ left_mem_chainVertices (.cons h t)
    rw [chainVertices_cons] at hu ⊢
    have hzu : z ≤ u := (hu z (Set.mem_insert_of_mem _ (left_mem_chainVertices t))).elim id
      (fun huz => le_of_eq ((h.eq_or_eq hx huz).resolve_left he).symm)
    exact Set.mem_insert_of_mem _ (ih hzu hy fun v hv => hu v (Set.mem_insert_of_mem _ hv))

/-- The vertex set of a path of covers is maximal in its closed interval. -/
theorem chainVertices_maximal {x y : α} (c : SaturatedChain x y) :
    IsIntervalMaxChain x y (chainVertices c) := by
  refine ⟨(fun _ hv => chainVertices_bounds c hv), vertices_isChain c, ?_⟩
  intro t ht hchain hsub u hu
  exact mem_vertices_of_comparable c (ht hu).1 (ht hu).2 fun _ hv => hchain.total (hsub hv) hu

private theorem cover_not_le {x a b : α} (ha : x ⋖ a) (hb : x ⋖ b) (hne : a ≠ b) :
    ¬ a ≤ b :=
  fun h => (hb.eq_or_eq ha.le h).elim ha.lt.ne.symm hne

private def append {x y z : α} (c : SaturatedChain x y) (d : SaturatedChain y z) :
    SaturatedChain x z :=
  match c with
  | .nil _ => d
  | .cons h tail => .cons h (append tail d)

private theorem vertices_append_right {x y z : α}
    (c : SaturatedChain x y) (d : SaturatedChain y z) :
    chainVertices d ⊆ chainVertices (append c d) := by
  induction c with
  | nil => exact Set.Subset.rfl
  | cons h c ih =>
    change chainVertices d ⊆ chainVertices (.cons h (append c d))
    rw [chainVertices_cons]
    exact (ih d).trans (Set.subset_insert _ _)

/-- Start at the first vertex of a path belonging to a set that contains
its endpoint. This suffix retains every vertex in the intersection. -/
private theorem first_common_suffix {x y : α} (c : SaturatedChain x y)
    (s : Set α) (hy : y ∈ s) :
    ∃ u ∈ s, ∃ d : SaturatedChain u y, u ∈ chainVertices c ∧
      (∀ v ∈ chainVertices c, v ∈ s → v ∈ chainVertices d) := by
  induction c with
  | nil x => exact ⟨x, hy, .nil x, left_mem_chainVertices _, fun _ hv _ => hv⟩
  | @cons x a y h c ih =>
    by_cases hx : x ∈ s
    · exact ⟨x, hx, .cons h c, left_mem_chainVertices _, fun _ hv _ => hv⟩
    · obtain ⟨u, hu, d, huc, hkeep⟩ := ih hy
      simp only [chainVertices_cons]
      refine ⟨u, hu, d, Set.mem_insert_of_mem _ huc, ?_⟩
      intro v hv hvs
      exact hkeep v ((Set.mem_insert_iff.mp hv).resolve_left
        (fun hvx => hx (hvx ▸ hvs))) hvs

theorem nonempty_saturatedChain [Finite α] {x y : α} (hxy : x ≤ y) :
    Nonempty (SaturatedChain x y) := by
  have wf : WellFounded (fun a b : α => b < a) := Finite.wellFounded_of_trans_of_irrefl _
  induction x using wf.induction with
  | h x ih =>
    rcases hxy.eq_or_lt with rfl | hxy
    · exact ⟨.nil _⟩
    obtain ⟨a, ha⟩ := (Set.toFinite (Set.Ioc x y)).exists_minimal ⟨y, hxy, le_rfl⟩
    have hcover : x ⋖ a :=
      ⟨ha.1.1, fun {b} hxb hba => hba.not_ge (ha.2 ⟨hxb, hba.le.trans ha.1.2⟩ hba.le)⟩
    obtain ⟨tail⟩ := ih a hcover.lt ha.1.2
    exact ⟨.cons hcover tail⟩

private theorem rank_le_of_path {rank : α → ℕ}
    (step : ∀ {a b : α}, a ⋖ b → rank b = rank a + 1)
    {a b : α} (c : SaturatedChain a b) : rank a ≤ rank b := by
  induction c with
  | nil => exact le_rfl
  | cons h _ ih => have hs := step h; omega

theorem rank_strictMono [Finite α] {rank : α → ℕ}
    (step : ∀ {a b : α}, a ⋖ b → rank b = rank a + 1) : StrictMono rank := by
  intro a b h
  obtain ⟨c⟩ := nonempty_saturatedChain h.le
  cases c with
  | nil => exact (lt_irrefl _ h).elim
  | cons hcov tail =>
    have hle := rank_le_of_path step tail
    have hs := step hcov
    omega

/-- A strict comparison between consecutive ranks is a cover. In particular,
the earlier-atom comparison in Wachs's definition is a cover in the ranked case. -/
private theorem covBy_iff_lt_of_two_steps [Finite α] {rank : α → ℕ}
    (step : ∀ {a b : α}, a ⋖ b → rank b = rank a + 1)
    {x : α} (a k : Covers x) (z : Covers a.val) :
    k.val ⋖ z.val ↔ k.val < z.val := by
  refine ⟨CovBy.lt, fun hkz => ⟨hkz, fun {v} hkv hvz => ?_⟩⟩
  have ha := step a.property
  have hk := step k.property
  have hz := step z.property
  have hkv' := rank_strictMono step hkv
  have hvz' := rank_strictMono step hvz
  omega

omit [PartialOrder α] in
private theorem insert_diff_insert_singleton {x w : α} {s t : Set α}
    (hne : w ≠ x) (hdiff : s \ t = {w}) :
    insert x s \ insert x t = {w} := by
  ext v
  have he := Set.ext_iff.mp hdiff v
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at he ⊢
  by_cases hv : v = x
  · subst v
    simp [hne.symm]
  · simpa [hv] using he

/-- The later path loses a single vertex absent from the earlier path,
and the path that effects the change precedes the later path. -/
theorem pairwise_path_shelling [Finite α] {rank : α → ℕ}
    (step : ∀ {a b : α}, a ⋖ b → rank b = rank a + 1) (order : CoverOrder α) (root : List α)
    {x t : α} (rao : IsRAOFrom order root x) (C D : SaturatedChain x t)
    (hCD : pathCode order root C < pathCode order root D) :
    ∃ E : SaturatedChain x t, pathCode order root E < pathCode order root D ∧
      ∃ w ∈ chainVertices D, w ∉ chainVertices C ∧
        chainVertices D \ chainVertices E = {w} := by
  induction D generalizing root with
  | nil =>
    have he := eq_nil _ C
    exact (lt_irrefl _ (he ▸ hCD)).elim
  | @cons x b t hb D ih =>
    cases C with
    | nil => exact (hb.lt.not_ge D.le).elim
    | @cons _ a _ ha C =>
      cases rao with
      | node children promote exchange =>
        let A : Covers x := ⟨a, ha⟩
        let B : Covers x := ⟨b, hb⟩
        change (order root x A :: pathCode order (x :: root) C) <
          (order root x B :: pathCode order (x :: root) D) at hCD
        by_cases hab : a = b
        · subst a
          have htail : pathCode order (x :: root) C < pathCode order (x :: root) D := by
            apply List.lex_cons_iff.mp
            exact hCD
          obtain ⟨E, hE, w, hwD, hwC, hdiff⟩ := ih _ (children B) C htail
          have hwx : w ≠ x := fun hwx => hb.lt.not_ge (hwx ▸ (chainVertices_bounds D hwD).1)
          simp only [chainVertices_cons]
          refine ⟨.cons hb E, ?_, w, Set.mem_insert_of_mem _ hwD, ?_, ?_⟩
          · exact List.Lex.cons hE
          · exact fun hw => (Set.mem_insert_iff.mp hw).elim hwx hwC
          · simpa only [chainVertices_cons] using insert_diff_insert_singleton hwx hdiff
        have hAneB : order root x A ≠ order root x B :=
          fun h => hab (congrArg Subtype.val ((order root x).injective h))
        have hAB : order root x A < order root x B :=
          lt_of_le_of_ne (List.head_le_of_lt hCD) hAneB
        have hbC : b ∉ chainVertices C :=
          fun h => cover_not_le ha hb hab (chainVertices_bounds C h).1
        cases D with
        | nil => exact (cover_not_le ha hb hab C.le).elim
        | @cons _ d _ hd D =>
          let dCover : Covers b := ⟨d, hd⟩
          by_cases hp : Promoted order root B dCover
          · obtain ⟨k, hk, hkd⟩ := hp
            have hkcover : k.val ⋖ d := (covBy_iff_lt_of_two_steps step B k dCover).mpr hkd
            have hbD : b ∉ chainVertices D :=
              fun h => hd.lt.not_ge (chainVertices_bounds D h).1
            have hbk : b ≠ k.val := fun h => (ne_of_lt hk) (congrArg (order root x)
              (Subtype.ext h.symm))
            simp only [chainVertices_cons]
            refine ⟨.cons k.property (.cons hkcover D), List.Lex.rel hk,
              b, Set.mem_insert_of_mem _ (Set.mem_insert _ _), ?_, ?_⟩
            · exact fun h => (Set.mem_insert_iff.mp h).elim hb.lt.ne.symm hbC
            · simp only [chainVertices_cons]
              apply insert_diff_insert_singleton hb.lt.ne.symm
              ext v
              simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨rfl | hv, h⟩
                · rfl
                · exact (h (Or.inr hv)).elim
              · rintro rfl
                exact ⟨Or.inl rfl, fun h => h.elim hbk hbD⟩
          · obtain ⟨y, hyC, suffix, hyD, hkeep⟩ :=
              first_common_suffix (.cons hd D) (chainVertices C) (right_mem_chainVertices C)
            have hay : a < y := lt_of_le_of_ne (chainVertices_bounds C hyC).1
              (fun h => cover_not_le hb ha (Ne.symm hab) (h ▸ (chainVertices_bounds (.cons hd D) hyD).1))
            have hby : b < y := lt_of_le_of_ne (chainVertices_bounds (.cons hd D) hyD).1
              (fun h => hbC (h ▸ hyC))
            obtain ⟨z, hz, hzy⟩ := exchange A B y hAB hay hby
            obtain ⟨segment⟩ := nonempty_saturatedChain hzy
            let D' : SaturatedChain b t := .cons z.property (append segment suffix)
            have hD' : pathCode order (x :: root) D' <
                pathCode order (x :: root) (.cons hd D) := List.Lex.rel (promote B z dCover hz hp)
            obtain ⟨E, hE, w, hwD, hwD', hdiff⟩ := ih _ (children B) D' hD'
            have hwx : w ≠ x :=
              fun h => hb.lt.not_ge (h ▸ (chainVertices_bounds (.cons hd D) hwD).1)
            simp only [chainVertices_cons]
            refine ⟨.cons hb E, List.Lex.cons hE, w, Set.mem_insert_of_mem _
              (by simpa only [chainVertices_cons] using hwD), ?_, ?_⟩
            · intro hw
              have hwC := (Set.mem_insert_iff.mp hw).resolve_left hwx
              apply hwD'
              change w ∈ chainVertices (.cons z.property (append segment suffix))
              rw [chainVertices_cons]
              exact Set.mem_insert_of_mem _ (vertices_append_right segment suffix (hkeep w hwD hwC))
            · simpa only [chainVertices_cons] using insert_diff_insert_singleton hwx hdiff

end RecursiveAtomShelling

noncomputable section

namespace AtomOrdering
open RecursiveAtomShelling

variable {α : Type*} [PartialOrder α] [Finite α]

@[instance_reducible] private def nextOrder {x : α} (ord : LinearOrder (Atoms x)) (a : Atoms x) :
    LinearOrder (Atoms a.val) := by
  classical
  exact if h : ∃ o, Priority ord a o ∧ Recursive a.val o
    then h.choose else priorityOrder ord a

private theorem nextOrder_spec {x : α} {ord : LinearOrder (Atoms x)}
    (h : Recursive x ord) (a : Atoms x) :
    Priority ord a (nextOrder ord a) ∧ Recursive a.val (nextOrder ord a) := by
  have hex : ∃ o, Priority ord a o ∧ Recursive a.val o := by
    cases h with
    | step _ _ next first recur => exact ⟨next a, first a, recur a⟩
  simpa only [nextOrder, dite_eq_left hex] using hex.choose_spec

omit [Finite α] in
private theorem recursive_r2 {x : α} {ord : LinearOrder (Atoms x)}
    (h : Recursive x ord) : R2 ord := by
  cases h with
  | step _ r2 _ _ _ => exact r2

@[instance_reducible] private def rootedLinear (initial : (x : α) → LinearOrder (Atoms x)) :
    List α → (x : α) → LinearOrder (Atoms x)
  | [], x => initial x
  | p :: root, x => by
    classical
    exact if h : p ⋖ x then nextOrder (rootedLinear initial root p) ⟨x, h⟩ else initial x

private theorem rootedLinear_cons (initial : (x : α) → LinearOrder (Atoms x))
    (root : List α) {x : α} (a : Atoms x) :
    rootedLinear initial (x :: root) a.val =
      nextOrder (rootedLinear initial root x) a := by
  simp only [rootedLinear, dite_eq_left a.property]

private def earlierCovers {x : α} (ord : LinearOrder (Atoms x)) (a : Atoms x) :
    Finset (Atoms x) := by
  classical
  letI := Fintype.ofFinite (Atoms x)
  exact Finset.univ.filter (fun b => Before ord b a)

private theorem earlierCovers_lt {x : α} (ord : LinearOrder (Atoms x)) {a b : Atoms x}
    (h : Before ord a b) : (earlierCovers ord a).card < (earlierCovers ord b).card := by
  classical
  have hm (u v : Atoms x) : u ∈ earlierCovers ord v ↔ Before ord u v := by
    simp [earlierCovers]
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset (fun c hc => (hm c b).mpr ?_)).mpr
    ⟨a, (hm a b).mpr h, fun ha => (@lt_irrefl _ ord.toPreorder a) ((hm a a).mp ha)⟩
  exact @lt_trans _ ord.toPreorder c a b ((hm c a).mp hc) h

private def numberCovers {x : α} (ord : LinearOrder (Atoms x)) : Atoms x ↪ ℕ :=
  ⟨fun a => (earlierCovers ord a).card, fun a b h =>
    (@lt_trichotomy _ ord a b).elim
      (fun hlt => ((earlierCovers_lt ord hlt).ne h).elim)
      (fun he => he.elim id (fun hgt => ((earlierCovers_lt ord hgt).ne h.symm).elim))⟩

private theorem numberCovers_lt {x : α} (ord : LinearOrder (Atoms x)) (a b : Atoms x) :
    numberCovers ord a < numberCovers ord b ↔ Before ord a b := by
  refine ⟨fun h => ?_, earlierCovers_lt ord⟩
  rcases @lt_trichotomy _ ord a b with hlt | rfl | hgt
  · exact hlt
  · exact (lt_irrefl _ h).elim
  · exact (h.not_gt (earlierCovers_lt ord hgt)).elim

private def coverOrder (initial : (x : α) → LinearOrder (Atoms x)) : CoverOrder α :=
  fun root x => numberCovers (rootedLinear initial root x)

private theorem promoted_iff_previous (initial : (x : α) → LinearOrder (Atoms x))
    (root : List α) {x : α} (a : Atoms x) (z : Atoms a.val) :
    Promoted (coverOrder initial) root a z ↔
      Previous (rootedLinear initial root x) a z.val := by
  constructor
  · rintro ⟨k, hk, hkz⟩
    exact ⟨k, (numberCovers_lt _ _ _).mp hk, hkz.le⟩
  · rintro ⟨k, hk, hkz⟩
    refine ⟨k, (numberCovers_lt _ _ _).mpr hk, hkz.lt_of_ne ?_⟩
    intro he
    exact k.property.2 a.property.lt (he ▸ z.property.lt)

private theorem rootedRAO (initial : (x : α) → LinearOrder (Atoms x))
    (root : List α) (x : α) (h : Recursive x (rootedLinear initial root x)) :
    IsRAOFrom (coverOrder initial) root x := by
  refine .node (fun a => rootedRAO initial (x :: root) a.val ?_) ?_ ?_
  · rw [rootedLinear_cons]
    exact (nextOrder_spec h a).2
  · intro a z w hz hw
    change numberCovers (rootedLinear initial (x :: root) a.val) z <
      numberCovers (rootedLinear initial (x :: root) a.val) w
    rw [numberCovers_lt, rootedLinear_cons]
    exact (nextOrder_spec h a).1 z w ((promoted_iff_previous initial root a z).mp hz)
      (fun hprev => hw ((promoted_iff_previous initial root a w).mpr hprev))
  · intro a b y hab hay hby
    obtain ⟨k, hk, z, hcov, hkz, hzy⟩ :=
      recursive_r2 h a b ((numberCovers_lt _ _ _).mp hab) y hay hby
    exact ⟨⟨z, hcov⟩, ⟨k, (numberCovers_lt _ _ _).mpr hk, hkz⟩, hzy⟩
termination_by (above x).card
decreasing_by exact Finset.card_lt_card (above_strict a.property.lt)

/-- A recursive atom order can be realized on all saturated prefixes from its base. -/
theorem exists_rooted_cover_order {base : α} {ord : LinearOrder (Atoms base)}
    (h : Recursive base ord) :
    ∃ order : CoverOrder α, IsRAOFrom order [] base ∧
      ∀ a b, order [] base a < order [] base b ↔ Before ord a b := by
  classical
  let initial (x : α) : LinearOrder (Atoms x) :=
    if he : base = x then he ▸ ord
    else
      letI := Fintype.ofFinite (Atoms x)
      LinearOrder.lift' (Fintype.equivFin (Atoms x)) (Fintype.equivFin (Atoms x)).injective
  have he : rootedLinear initial [] base = ord := by simp [rootedLinear, initial]
  refine ⟨coverOrder initial, rootedRAO initial [] base (he ▸ h), fun a b => ?_⟩
  change numberCovers (rootedLinear initial [] base) a <
    numberCovers (rootedLinear initial [] base) b ↔ _
  rw [numberCovers_lt, he]


end AtomOrdering
