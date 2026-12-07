/- GID: D5/S3/Combinatorics/Graph/Rainbow/DegreeFiveChecker
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Rainbow/DegreeFiveChecker
   mirror-E: none(waiver:general-deterministic-theorems)
   anchors: [mathlib/module/Mathlib.Data.List.Nodup]
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Rainbow/DegreeFive.saturated_centres_force_rainbow_four; instance=D5/S3/Combinatorics/Graph/Rainbow/DegreeFiveChecker.all_seeds_checked
   digest: A finite table and merge-tree checker excludes path-avoiding completions of the four saturated centres. -/

import Mathlib.Data.List.Nodup

/-!
A directed rainbow path survives every legal exterior identification that leaves its vertices
distinct. A certificate covers each legal pair on a displayed path, and the table checker
accounts for all internal arcs between the four fixed centres.
-/

namespace D5.S3.Combinatorics.Graph.Rainbow.DegreeFive

structure Arc (V : Type*) where
  tail : V
  head : V
  colour : Nat
  deriving DecidableEq, Repr

abbrev Rel (V : Type*) := V → V → Nat → Prop

def Arc.mapVertices (f : V → W) (a : Arc V) : Arc W :=
  ⟨f a.tail, f a.head, a.colour⟩

def Arc.Realized (R : Rel V) (a : Arc V) : Prop := R a.tail a.head a.colour

def Arc.Compatible (a b : Arc V) : Prop :=
  (a.tail ≠ b.tail ∨ a.head ≠ b.head) ∧
  (a.tail ≠ b.tail ∨ a.colour ≠ b.colour) ∧
  (a.head ≠ b.head ∨ a.colour ≠ b.colour)

def Legal (arcs : List (Arc V)) : Prop :=
  (∀ a ∈ arcs, a.tail ≠ a.head) ∧ arcs.Pairwise Arc.Compatible

def alphabet : List Nat := [1, 2, 3, 4, 5]

def compatible (a b : Arc Nat) : Bool :=
  ((a.tail != b.tail) || (a.head != b.head)) &&
  ((a.tail != b.tail) || (a.colour != b.colour)) &&
  ((a.head != b.head) || (a.colour != b.colour))

@[simp] theorem compatible_iff {a b : Arc Nat} : compatible a b = true ↔ a.Compatible b := by
  simp [compatible, Arc.Compatible, and_assoc]

def legalCons (a : Arc Nat) (arcs : List (Arc Nat)) : Bool :=
  (a.tail != a.head) && arcs.all (compatible a)

def legal : List (Arc Nat) → Bool
  | [] => true
  | a :: rest => legalCons a rest && legal rest

@[simp] theorem legalCons_iff {a : Arc Nat} {arcs : List (Arc Nat)} :
    legalCons a arcs = true ↔ a.tail ≠ a.head ∧ ∀ b ∈ arcs, a.Compatible b := by
  simp [legalCons, List.all_eq_true]

@[simp] theorem legal_cons {a : Arc V} {arcs : List (Arc V)} :
    Legal (a :: arcs) ↔ (a.tail ≠ a.head ∧ ∀ b ∈ arcs, a.Compatible b) ∧ Legal arcs := by
  simp only [Legal, List.mem_cons, List.pairwise_cons, forall_eq_or_imp]
  tauto

@[simp] theorem legal_iff {arcs : List (Arc Nat)} : legal arcs = true ↔ Legal arcs := by
  induction arcs with
  | nil => simp [legal, Legal]
  | cons a rest ih => simp [legal, ih]

/-- Identifications cannot resolve a loop, duplicate ordered pair or repeated star colour. -/
theorem legal_of_map {arcs : List (Arc V)} {f : V → W}
    (h : Legal (arcs.map (Arc.mapVertices f))) : Legal arcs := by
  refine ⟨?_, ?_⟩
  · intro a ha heq
    exact h.1 _ (List.mem_map_of_mem ha) (congrArg f heq)
  · have hp := List.pairwise_map.mp h.2
    apply hp.imp
    intro a b hab
    rcases hab with ⟨hep, hout, hin⟩
    have reflect {x y : V} (hn : f x ≠ f y) : x ≠ y := fun he => hn (congrArg f he)
    exact ⟨hep.imp reflect reflect, hout.imp reflect id, hin.imp reflect id⟩

structure Path (V : Type*) where
  a : V
  b : V
  c : V
  d : V
  e : V
  deriving Repr

def Path.vertices (p : Path V) : List V := [p.a, p.b, p.c, p.d, p.e]

def Path.map (f : V → W) (p : Path V) : Path W :=
  ⟨f p.a, f p.b, f p.c, f p.d, f p.e⟩

def Path.Edges (R : Rel V) (p : Path V) (w x y z : Nat) : Prop :=
  R p.a p.b w ∧ R p.b p.c x ∧ R p.c p.d y ∧ R p.d p.e z

def RainbowFour (R : Rel V) : Prop :=
  ∃ (p : Path V) (w x y z : Nat), p.vertices.Nodup ∧ [w,x,y,z].Nodup ∧ p.Edges R w x y z

def colourAt (arcs : List (Arc Nat)) (u v : Nat) : Nat :=
  (arcs.findSome? fun a => if a.tail == u && a.head == v then some a.colour else none).getD 0

theorem arc_of_colourAt_ne_zero {arcs : List (Arc Nat)} {u v : Nat}
    (h : colourAt arcs u v ≠ 0) : (⟨u, v, colourAt arcs u v⟩ : Arc Nat) ∈ arcs := by
  unfold colourAt at *
  cases hc : (arcs.findSome? fun a => if a.tail == u && a.head == v then some a.colour else none) with
  | some c =>
    simp only [hc, Option.getD_some] at h ⊢
    obtain ⟨⟨a,b,k⟩, hm, hk⟩ := List.exists_of_findSome?_eq_some hc
    split at hk
    · rename_i hab
      have eqs : a = u ∧ b = v := by simpa using hab
      obtain ⟨rfl,rfl⟩ := eqs
      cases hk
      exact hm
    · cases hk
  | none =>
    rw [hc] at h
    exact (h rfl).elim

def checkPath (arcs : List (Arc Nat)) (p : Path Nat) : Bool :=
  let w := colourAt arcs p.a p.b
  let x := colourAt arcs p.b p.c
  let y := colourAt arcs p.c p.d
  let z := colourAt arcs p.d p.e
  decide p.vertices.Nodup && (w != 0) && (x != 0) && (y != 0) && (z != 0) &&
    decide [w,x,y,z].Nodup

def ArcRel (arcs : List (Arc V)) : Rel V := fun u v k => ⟨u,v,k⟩ ∈ arcs

theorem checkPath_sound {arcs : List (Arc Nat)} {p : Path Nat}
    (h : checkPath arcs p = true) :
    p.vertices.Nodup ∧ ∃ w x y z, [w,x,y,z].Nodup ∧ p.Edges (ArcRel arcs) w x y z := by
  simp only [checkPath, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hn, hw⟩, hx⟩, hy⟩, hz⟩, hc⟩
  exact ⟨hn, _, _, _, _, hc, arc_of_colourAt_ne_zero hw, arc_of_colourAt_ne_zero hx,
    arc_of_colourAt_ne_zero hy, arc_of_colourAt_ne_zero hz⟩

def mergeVertex (a b x : Nat) : Nat := if x = b then a else x

def merge (arcs : List (Arc Nat)) (a b : Nat) : List (Arc Nat) :=
  arcs.map (Arc.mapVertices (mergeVertex a b))

def pairsToMerge (p : Path Nat) : List (Nat × Nat) :=
  p.vertices.flatMap fun a =>
    (p.vertices.filter fun b => 4 ≤ a && a < b).map fun b => (a,b)

theorem mem_pairsToMerge {p : Path Nat} {a b : Nat}
    (ha : a ∈ p.vertices) (hb : b ∈ p.vertices) (he : 4 ≤ a) (hlt : a < b) :
    (a,b) ∈ pairsToMerge p := by
  apply List.mem_flatMap.mpr
  exact ⟨a, ha, List.mem_map_of_mem (List.mem_filter.mpr ⟨hb, by simp [he, hlt]⟩)⟩

/-- A completion keeps the four centres separate and sends every symbolic arc to a host arc.
The arc list after applying the endpoint map retains symbolic multiplicities. -/
structure Completion (arcs : List (Arc Nat)) (R : Rel V) (f : Nat → V) : Prop where
  centres : ∀ a b, a < 4 → f a = f b → a = b
  realized : ∀ a ∈ arcs, (a.mapVertices f).Realized R
  legalImage : Legal (arcs.map (Arc.mapVertices f))

theorem completion_merge {arcs : List (Arc Nat)} {R : Rel V} {f : Nat → V} {a b : Nat}
    (h : Completion arcs R f) (he : f a = f b) :
    Completion (merge arcs a b) R f := by
  have hm (x : Nat) : f (mergeVertex a b x) = f x := by
    by_cases hx : x = b <;> simp [mergeVertex, hx, he]
  have hmArc (x : Arc Nat) :
      (x.mapVertices (mergeVertex a b)).mapVertices f = x.mapVertices f := by
    cases x
    simp [Arc.mapVertices, hm]
  have hmap : (merge arcs a b).map (Arc.mapVertices f) = arcs.map (Arc.mapVertices f) := by
    simp [merge, List.map_map, Function.comp_def, hmArc]
  refine ⟨h.centres, ?_, hmap ▸ h.legalImage⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  rw [hmArc]
  exact h.realized _ hy

/-- Every path-avoiding completion identifies one of the displayed exterior pairs and
therefore factors through that pair's legal merged child. -/
theorem avoiding_completion_coarsens_child {arcs : List (Arc Nat)} {R : Rel V}
    {f : Nat → V} {p : Path Nat} (hp : checkPath arcs p = true)
    (h : Completion arcs R f) (avoid : ¬ RainbowFour R) :
    ∃ a b, (a,b) ∈ pairsToMerge p ∧ f a = f b ∧
      Legal (merge arcs a b) ∧ Completion (merge arcs a b) R f := by
  classical
  obtain ⟨hnd, w, x, y, z, hc, h₁, h₂, h₃, h₄⟩ := checkPath_sound hp
  have hn : ¬ (p.vertices.map f).Nodup := by
    intro hmap
    exact avoid ⟨p.map f, w, x, y, z, hmap, hc,
      h.realized _ h₁, h.realized _ h₂, h.realized _ h₃, h.realized _ h₄⟩
  rw [List.nodup_map_iff_inj_on hnd] at hn
  have collide : ∃ a ∈ p.vertices, ∃ b ∈ p.vertices, f a = f b ∧ a ≠ b := by
    by_contra! hn'
    apply hn
    intro a ha b hb he
    exact hn' a ha b hb he
  obtain ⟨a, ha, b, hb, he, hne⟩ := collide
  have finish {a b : Nat} (ha : a ∈ p.vertices) (hb : b ∈ p.vertices)
      (he : f a = f b) (hlt : a < b) :
      ∃ a b, (a,b) ∈ pairsToMerge p ∧ f a = f b ∧
        Legal (merge arcs a b) ∧ Completion (merge arcs a b) R f := by
    have hext : 4 ≤ a := by
      by_contra! hac
      have := h.centres a b (by omega) he
      omega
    have hchild := completion_merge h he
    exact ⟨a, b, mem_pairsToMerge ha hb hext hlt, he, legal_of_map hchild.legalImage, hchild⟩
  by_cases hlt : a < b
  · exact finish ha hb he hlt
  · exact finish hb ha he.symm (by omega)

inductive Certificate where
  | node (path : Path Nat) (children : List Certificate)

def legalChildren (arcs : List (Arc Nat)) (p : Path Nat) : List (List (Arc Nat)) :=
  (pairsToMerge p).filterMap fun (a,b) =>
    let child := merge arcs a b
    if legal child then some child else none

def zipCheck (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && zipCheck f as bs
  | _, _ => false

theorem zipCheck_covers {f : α → β → Bool} {as : List α} {bs : List β}
    (h : zipCheck f as bs = true) {a : α} (ha : a ∈ as) :
    ∃ b ∈ bs, f a b = true := by
  induction as generalizing bs with
  | nil => simp at ha
  | cons x xs ih =>
    cases bs with
    | nil => simp [zipCheck] at h
    | cons y ys =>
      obtain ⟨hxy,hrest⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp ha with rfl | ht
      · exact ⟨y,by simp,hxy⟩
      · obtain ⟨b,hb,he⟩ := ih hrest ht
        exact ⟨b,List.mem_cons_of_mem _ hb,he⟩

def checkTree : Nat → List (Arc Nat) → Certificate → Bool
  | 0, _, _ => false
  | fuel+1, arcs, .node p children =>
    checkPath arcs p && zipCheck (checkTree fuel) (legalChildren arcs p) children

theorem checkTree_sound {fuel : Nat} {arcs : List (Arc Nat)} {tree : Certificate}
    {R : Rel V} {f : Nat → V} (ht : checkTree fuel arcs tree = true) (h : Completion arcs R f) :
    RainbowFour R := by
  classical
  induction fuel generalizing arcs tree with
  | zero => simp [checkTree] at ht
  | succ fuel ih =>
    cases tree with
    | node p children =>
      obtain ⟨hp,hchildren⟩ := Bool.and_eq_true_iff.mp ht
      by_contra avoid
      obtain ⟨a,b,hm,_,hl,hc⟩ := avoiding_completion_coarsens_child hp h avoid
      have hmem : merge arcs a b ∈ legalChildren arcs p :=
        List.mem_filterMap.mpr ⟨(a,b),hm,by simp [legal_iff.mpr hl]⟩
      obtain ⟨child,_,hc'⟩ := zipCheck_covers hchildren hmem
      exact avoid (ih hc' hc)

def centres : List Nat := [0,1,2,3]
def positions : List (Nat × Nat) :=
  centres.flatMap fun u => (centres.filter (· != u)).map fun v => (u,v)

theorem mem_centres {u : Nat} : u ∈ centres ↔ u < 4 := by
  simp [centres]
  omega

theorem mem_positions {u v : Nat} : (u,v) ∈ positions ↔ u < 4 ∧ v < 4 ∧ u ≠ v := by
  simp [positions, List.mem_flatMap, List.mem_map, List.mem_filter, mem_centres, and_left_comm,
    ne_comm]

theorem positions_nodup : positions.Nodup := by decide

theorem mem_alphabet {k : Nat} : k ∈ alphabet ↔ 1 ≤ k ∧ k ≤ 5 := by
  simp [alphabet]
  omega

structure Seed where
  tailFour : Nat
  tailFive : Nat
  headFour : Nat
  headFive : Nat
  deriving DecidableEq, Repr

def seeds : List Seed :=
  [⟨1,2,1,2⟩, ⟨1,2,2,1⟩, ⟨1,3,1,0⟩, ⟨1,3,2,0⟩,
   ⟨2,1,1,2⟩, ⟨2,1,2,1⟩, ⟨2,3,1,0⟩, ⟨2,3,2,0⟩,
   ⟨3,1,0,1⟩, ⟨3,1,0,2⟩, ⟨3,2,0,1⟩, ⟨3,2,0,2⟩]

theorem seed_coverage {a b x y : Nat}
    (ha : 0 < a ∧ a < 4) (hb : 0 < b ∧ b < 4) (hx : x < 3) (hy : y < 3)
    (hab : a ≠ b) (hxy : x ≠ y)
    (h4 : a = 3 ↔ x = 0) (h5 : b = 3 ↔ y = 0) :
    (⟨a,b,x,y⟩ : Seed) ∈ seeds := by
  have hA : a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hB : b = 1 ∨ b = 2 ∨ b = 3 := by omega
  have hX : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  have hY : y = 0 ∨ y = 1 ∨ y = 2 := by omega
  rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
    rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl <;>
    first | contradiction | decide

def choices (s : Seed) (p : Nat × Nat) : List Nat :=
  if p == (0,1) then [1] else if p == (1,2) then [2] else if p == (2,3) then [3]
  else if p == (s.tailFour,0) then [4] else if p == (s.tailFive,0) then [5]
  else if p == (3,s.headFour) then [4] else if p == (3,s.headFive) then [5]
  else 0 :: alphabet

abbrev Table := Nat → Nat → Nat

def addCell (p : Nat × Nat) (k : Nat) (acc : List (Arc Nat)) : List (Arc Nat) :=
  if k == 0 then acc else ⟨p.1,p.2,k⟩ :: acc

def build (t : Table) : List (Nat × Nat) → List (Arc Nat) → List (Arc Nat)
  | [], acc => acc
  | p :: ps, acc => build t ps (addCell p (t p.1 p.2) acc)

theorem mem_build {t : Table} {ps : List (Nat × Nat)} {acc : List (Arc Nat)} {a : Arc Nat} :
    a ∈ build t ps acc ↔ a ∈ acc ∨ ((a.tail,a.head) ∈ ps ∧ a.colour = t a.tail a.head ∧ a.colour ≠ 0) := by
  induction ps generalizing acc with
  | nil => simp [build]
  | cons p ps ih =>
    rcases p with ⟨u,v⟩
    rw [build, ih]
    simp only [addCell, beq_iff_eq, List.mem_cons, Prod.mk.injEq]
    split
    · rename_i h
      grind
    · rename_i h
      cases a
      simp only [List.mem_cons, Arc.mk.injEq] at *
      grind

theorem legal_build_acc {t : Table} {ps : List (Nat × Nat)} {acc : List (Arc Nat)}
    (h : Legal (build t ps acc)) : Legal acc := by
  induction ps generalizing acc with
  | nil => exact h
  | cons p ps ih =>
    have h' := ih h
    unfold addCell at h'
    split at h'
    · exact h'
    · exact (legal_cons.mp h').2

def hasIn (arcs : List (Arc Nat)) (u k : Nat) : Bool :=
  arcs.any fun a => a.head == u && a.colour == k

def hasOut (arcs : List (Arc Nat)) (u k : Nat) : Bool :=
  arcs.any fun a => a.tail == u && a.colour == k

theorem hasIn_iff {arcs : List (Arc Nat)} {u k : Nat} :
    hasIn arcs u k = true ↔ ∃ v, (⟨v,u,k⟩ : Arc Nat) ∈ arcs := by
  simp only [hasIn, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨v,_,_⟩, ha, rfl, rfl⟩
    exact ⟨v, ha⟩
  · rintro ⟨v, ha⟩
    exact ⟨_, ha, rfl, rfl⟩

theorem hasOut_iff {arcs : List (Arc Nat)} {u k : Nat} :
    hasOut arcs u k = true ↔ ∃ v, (⟨u,v,k⟩ : Arc Nat) ∈ arcs := by
  simp only [hasOut, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨_,v,_⟩, ha, rfl, rfl⟩
    exact ⟨v, ha⟩
  · rintro ⟨v, ha⟩
    exact ⟨_, ha, rfl, rfl⟩

def allOrders : List (Nat × Nat × Nat × Nat) :=
  centres.flatMap fun a => centres.flatMap fun b => centres.flatMap fun c =>
    (centres.filter fun d => decide [a,b,c,d].Nodup).map fun d => (a,b,c,d)

def orders : List (Nat × Nat × Nat × Nat) :=
  [(0,1,2,3), (0,1,3,2), (0,2,1,3), (0,2,3,1), (0,3,1,2), (0,3,2,1),
   (1,0,2,3), (1,0,3,2), (1,2,0,3), (1,2,3,0), (1,3,0,2), (1,3,2,0),
   (2,0,1,3), (2,0,3,1), (2,1,0,3), (2,1,3,0), (2,3,0,1), (2,3,1,0),
   (3,0,1,2), (3,0,2,1), (3,1,0,2), (3,1,2,0), (3,2,0,1), (3,2,1,0)]

theorem orders_eq : orders = allOrders := by decide

theorem orders_spec {a b c d : Nat} :
    (a,b,c,d) ∈ orders ↔ a < 4 ∧ b < 4 ∧ c < 4 ∧ d < 4 ∧ [a,b,c,d].Nodup := by
  rw [orders_eq]
  simp [allOrders, List.mem_flatMap, List.mem_map, List.mem_filter, mem_centres]

def endTest (arcs : List (Arc Nat)) : Bool :=
  orders.all fun (a,b,c,d) =>
    let x := colourAt arcs a b
    let y := colourAt arcs b c
    let z := colourAt arcs c d
    if (x != 0) && (y != 0) && (z != 0) && (x != y) && (x != z) && (y != z) then
      alphabet.all fun k =>
        if k == x || k == y || k == z then true else hasIn arcs a k && hasOut arcs d k
    else true

def slotName (u : Nat) (incoming : Bool) (k : Nat) : Nat :=
  4 + 10*u + (if incoming then 0 else 5) + (k-1)

def slotArc (u : Nat) (incoming : Bool) (k : Nat) : Arc Nat :=
  let v := slotName u incoming k
  if incoming then ⟨v,u,k⟩ else ⟨u,v,k⟩

def allSlotArcs : List (Arc Nat) :=
  centres.flatMap fun u => [true,false].flatMap fun incoming =>
    alphabet.map (slotArc u incoming)

def slotArcs (arcs : List (Arc Nat)) : List (Arc Nat) :=
  allSlotArcs.filter fun a =>
    if a.head < 4 then !hasIn arcs a.head a.colour else !hasOut arcs a.tail a.colour

theorem slotName_exterior {u : Nat} {incoming : Bool} {k : Nat} :
    4 ≤ slotName u incoming k := by unfold slotName; omega

theorem mem_slotArcs {arcs : List (Arc Nat)} {a : Arc Nat} :
    a ∈ slotArcs arcs ↔
      ∃ u < 4, ∃ incoming : Bool, ∃ k ∈ alphabet,
        (if incoming then hasIn arcs u k else hasOut arcs u k) = false ∧ a = slotArc u incoming k := by
  constructor
  · intro h
    obtain ⟨hm,hf⟩ := List.mem_filter.mp h
    simp only [allSlotArcs, List.mem_flatMap, List.mem_map, mem_centres] at hm
    obtain ⟨u,hu,d,_,k,hk,rfl⟩ := hm
    refine ⟨u,hu,d,k,hk,?_,rfl⟩
    cases d <;> simpa [slotArc, hu, show ¬ slotName u false k < 4 from by
      have := slotName_exterior (u := u) (incoming := false) (k := k); omega] using hf
  · rintro ⟨u,hu,d,k,hk,hmiss,rfl⟩
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨u,mem_centres.mpr hu,
      List.mem_flatMap.mpr ⟨d, by cases d <;> decide, List.mem_map_of_mem hk⟩⟩, ?_⟩
    cases d <;> simp_all [slotArc, show ¬ slotName u false k < 4 from by
      have := slotName_exterior (u := u) (incoming := false) (k := k); omega]

theorem slotArcs_nodup (arcs : List (Arc Nat)) : (slotArcs arcs).Nodup :=
  (show allSlotArcs.Nodup by decide).filter _

def singletonGraph (arcs : List (Arc Nat)) : List (Arc Nat) := arcs ++ slotArcs arcs

def row (arcs : List (Arc Nat)) : List Nat :=
  positions.map fun (u,v) => colourAt arcs u v

def certifies (entries : List (List Nat × Certificate)) (arcs : List (Arc Nat)) : Bool :=
  entries.any fun (key, tree) => row arcs == key && checkTree 3 (singletonGraph arcs) tree

/-- Search after a prefix of table entries. An illegal prefix prunes its entire subtree. -/
def checkTables (s : Seed) (entries : List (List Nat × Certificate)) :
    List (Nat × Nat) → List (Arc Nat) → Bool
  | [], arcs => !endTest arcs || certifies entries arcs
  | p :: ps, arcs => (choices s p).all fun k =>
      if k == 0 then checkTables s entries ps arcs
      else !legalCons ⟨p.1,p.2,k⟩ arcs || checkTables s entries ps (⟨p.1,p.2,k⟩ :: arcs)

theorem checkTables_sound {s : Seed} {entries : List (List Nat × Certificate)}
    {ps : List (Nat × Nat)} {acc : List (Arc Nat)} {t : Table}
    (ht : ∀ p ∈ ps, t p.1 p.2 ∈ choices s p)
    (hl : Legal (build t ps acc))
    (he : endTest (build t ps acc) = true)
    (h : checkTables s entries ps acc = true) :
    certifies entries (build t ps acc) = true := by
  induction ps generalizing acc with
  | nil =>
    change endTest acc = true at he
    simpa [checkTables, build, he] using h
  | cons p ps ih =>
    have hk := List.all_eq_true.mp h _ (ht p (by simp))
    have hrest : ∀ q ∈ ps, t q.1 q.2 ∈ choices s q :=
      fun q hq => ht q (List.mem_cons_of_mem p hq)
    simp only [build] at hl he ⊢
    by_cases hzero : t p.1 p.2 = 0
    · simp [addCell, hzero] at hl he ⊢
      exact ih hrest hl he (by simpa [hzero] using hk)
    · simp only [addCell, beq_iff_eq, hzero, ite_false] at hl he ⊢
      have hc := legalCons_iff.mpr (legal_cons.mp (legal_build_acc hl)).1
      exact ih hrest hl he (by simpa [beq_iff_eq, hzero, hc] using hk)

/-- The prior certificate, with exterior labels indexed by their centre, direction and colour. -/
def certificates : Seed → List (List Nat × Certificate)
  | ⟨1, 2, 1, 2⟩ =>
    [([1, 3, 0, 4, 2, 1, 5, 0, 3, 0, 4, 5], .node ⟨6, 0, 1, 2, 32⟩ [.node ⟨1, 3, 2, 6, 0⟩ []]),
     ([1, 3, 0, 4, 2, 1, 5, 2, 3, 0, 4, 5], .node ⟨4, 0, 2, 1, 23⟩ [.node ⟨2, 3, 1, 4, 0⟩ []])]
  | ⟨1, 2, 2, 1⟩ =>
    []
  | ⟨1, 3, 1, 0⟩ =>
    []
  | ⟨1, 3, 2, 0⟩ =>
    [([1, 0, 4, 4, 2, 0, 0, 4, 3, 5, 0, 4], .node ⟨6, 0, 1, 2, 33⟩ [.node ⟨1, 2, 6, 0, 3⟩ []])]
  | ⟨2, 1, 1, 2⟩ =>
    []
  | ⟨2, 1, 2, 1⟩ =>
    [([1, 3, 0, 5, 2, 1, 4, 0, 3, 0, 5, 4], .node ⟨6, 0, 1, 2, 33⟩ [.node ⟨1, 3, 2, 6, 0⟩ []]),
     ([1, 3, 0, 5, 2, 1, 4, 2, 3, 0, 5, 4], .node ⟨4, 0, 2, 1, 22⟩ [.node ⟨2, 3, 1, 4, 0⟩ []])]
  | ⟨2, 3, 1, 0⟩ =>
    [([1, 4, 0, 0, 2, 4, 4, 0, 3, 5, 4, 0], .node ⟨4, 0, 2, 3, 40⟩ [.node ⟨6, 0, 1, 3, 4⟩ []]),
     ([1, 4, 0, 0, 2, 4, 4, 0, 3, 5, 4, 1], .node ⟨4, 0, 2, 3, 40⟩ [.node ⟨6, 0, 1, 3, 4⟩ []]),
     ([1, 4, 0, 0, 2, 4, 4, 5, 3, 5, 4, 0], .node ⟨4, 0, 2, 1, 21⟩ [.node ⟨5, 0, 2, 1, 4⟩ []]),
     ([1, 4, 0, 0, 2, 4, 4, 5, 3, 5, 4, 1], .node ⟨4, 0, 2, 1, 21⟩ [.node ⟨5, 0, 2, 1, 4⟩ []]),
     ([1, 4, 0, 3, 2, 4, 4, 0, 3, 5, 4, 0], .node ⟨4, 0, 2, 3, 40⟩ [.node ⟨1, 3, 4, 0, 11⟩ [.node ⟨1, 3, 4, 0, 13⟩ []]]),
     ([1, 4, 0, 3, 2, 4, 4, 0, 3, 5, 4, 1], .node ⟨4, 0, 2, 3, 40⟩ [.node ⟨1, 3, 4, 0, 11⟩ [.node ⟨1, 3, 4, 0, 13⟩ []]]),
     ([1, 4, 0, 3, 2, 4, 4, 5, 3, 5, 4, 0], .node ⟨4, 0, 2, 3, 40⟩ [.node ⟨2, 1, 3, 4, 0⟩ []]),
     ([1, 4, 2, 0, 2, 4, 4, 0, 3, 5, 4, 0], .node ⟨4, 0, 2, 3, 40⟩ [.node ⟨6, 0, 1, 3, 4⟩ []]),
     ([1, 4, 2, 0, 2, 4, 4, 0, 3, 5, 4, 1], .node ⟨4, 0, 2, 3, 40⟩ [.node ⟨6, 0, 1, 3, 4⟩ []]),
     ([1, 4, 2, 0, 2, 4, 4, 5, 3, 5, 4, 0], .node ⟨4, 0, 2, 1, 21⟩ [.node ⟨2, 1, 4, 0, 3⟩ []]),
     ([1, 4, 2, 3, 2, 4, 4, 0, 3, 5, 4, 0], .node ⟨4, 0, 2, 3, 40⟩ [.node ⟨1, 3, 4, 0, 11⟩ [.node ⟨1, 3, 4, 0, 13⟩ []]]),
     ([1, 4, 2, 3, 2, 4, 4, 5, 3, 5, 4, 1], .node ⟨4, 0, 2, 3, 40⟩ [.node ⟨2, 1, 3, 4, 0⟩ []])]
  | ⟨2, 3, 2, 0⟩ =>
    []
  | ⟨3, 1, 0, 1⟩ =>
    []
  | ⟨3, 1, 0, 2⟩ =>
    [([1, 0, 5, 5, 2, 0, 0, 5, 3, 4, 0, 5], .node ⟨6, 0, 1, 2, 32⟩ [.node ⟨1, 2, 6, 0, 3⟩ []])]
  | ⟨3, 2, 0, 1⟩ =>
    [([1, 5, 0, 0, 2, 5, 5, 0, 3, 4, 5, 0], .node ⟨4, 0, 2, 3, 40⟩ [.node ⟨6, 0, 1, 3, 4⟩ []]),
     ([1, 5, 0, 0, 2, 5, 5, 0, 3, 4, 5, 1], .node ⟨4, 0, 2, 3, 40⟩ [.node ⟨6, 0, 1, 3, 4⟩ []]),
     ([1, 5, 0, 0, 2, 5, 5, 4, 3, 4, 5, 0], .node ⟨4, 0, 2, 1, 21⟩ [.node ⟨5, 0, 2, 1, 4⟩ []]),
     ([1, 5, 0, 0, 2, 5, 5, 4, 3, 4, 5, 1], .node ⟨4, 0, 2, 1, 21⟩ [.node ⟨5, 0, 2, 1, 4⟩ []]),
     ([1, 5, 0, 3, 2, 5, 5, 0, 3, 4, 5, 0], .node ⟨4, 0, 2, 3, 40⟩ [.node ⟨1, 3, 4, 0, 11⟩ [.node ⟨1, 3, 4, 0, 12⟩ []]]),
     ([1, 5, 0, 3, 2, 5, 5, 0, 3, 4, 5, 1], .node ⟨4, 0, 2, 3, 40⟩ [.node ⟨1, 3, 4, 0, 11⟩ [.node ⟨1, 3, 4, 0, 12⟩ []]]),
     ([1, 5, 0, 3, 2, 5, 5, 4, 3, 4, 5, 0], .node ⟨4, 0, 2, 3, 40⟩ [.node ⟨2, 1, 3, 4, 0⟩ []]),
     ([1, 5, 2, 0, 2, 5, 5, 0, 3, 4, 5, 0], .node ⟨4, 0, 2, 3, 40⟩ [.node ⟨6, 0, 1, 3, 4⟩ []]),
     ([1, 5, 2, 0, 2, 5, 5, 0, 3, 4, 5, 1], .node ⟨4, 0, 2, 3, 40⟩ [.node ⟨6, 0, 1, 3, 4⟩ []]),
     ([1, 5, 2, 0, 2, 5, 5, 4, 3, 4, 5, 0], .node ⟨4, 0, 2, 1, 21⟩ [.node ⟨2, 1, 4, 0, 3⟩ []]),
     ([1, 5, 2, 3, 2, 5, 5, 0, 3, 4, 5, 0], .node ⟨4, 0, 2, 3, 40⟩ [.node ⟨1, 3, 4, 0, 11⟩ [.node ⟨1, 3, 4, 0, 12⟩ []]]),
     ([1, 5, 2, 3, 2, 5, 5, 4, 3, 4, 5, 1], .node ⟨4, 0, 2, 3, 40⟩ [.node ⟨2, 1, 3, 4, 0⟩ []])]
  | ⟨3, 2, 0, 2⟩ =>
    []
  | _ => []

abbrev Prefix := List (Nat × Nat) × List (Arc Nat)

def frontier (s : Seed) : Nat → List (Nat × Nat) → List (Arc Nat) → List Prefix
  | 0, ps, arcs => [(ps,arcs)]
  | _+1, [], arcs => [([],arcs)]
  | depth+1, p :: ps, arcs =>
    (choices s p).flatMap fun k =>
      if k == 0 then frontier s depth ps arcs
      else if legalCons ⟨p.1,p.2,k⟩ arcs then frontier s depth ps (⟨p.1,p.2,k⟩ :: arcs)
      else []

theorem check_frontier {s : Seed} {entries : List (List Nat × Certificate)}
    {depth : Nat} {ps : List (Nat × Nat)} {arcs : List (Arc Nat)}
    (h : ∀ b ∈ frontier s depth ps arcs, checkTables s entries b.1 b.2 = true) :
    checkTables s entries ps arcs = true := by
  induction depth generalizing ps arcs with
  | zero => exact h (ps,arcs) (by simp [frontier])
  | succ depth ih =>
    cases ps with
    | nil => exact h ([],arcs) (by simp [frontier])
    | cons p ps =>
      apply List.all_eq_true.mpr
      intro k hk
      by_cases hz : k = 0
      · simp only [hz, beq_self_eq_true, ite_true]
        apply ih (arcs := arcs) (ps := ps)
        intro b hb
        exact h b (List.mem_flatMap.mpr ⟨k,hk,by simpa [hz] using hb⟩)
      · simp only [beq_iff_eq, hz, ite_false]
        by_cases hl : legalCons ⟨p.1,p.2,k⟩ arcs = true
        · simp only [hl, Bool.not_true, Bool.false_or]
          apply ih (arcs := ⟨p.1,p.2,k⟩ :: arcs) (ps := ps)
          intro b hb
          exact h b (List.mem_flatMap.mpr ⟨k,hk,by simpa [hz,hl] using hb⟩)
        · have hl' := Bool.eq_false_iff.mpr hl
          simp [hl']

set_option maxRecDepth 4096
set_option maxHeartbeats 0

private def remainingPositions : List (Nat × Nat) :=
  [(1, 0), (1, 2), (1, 3), (2, 0), (2, 1), (2, 3), (3, 0), (3, 1), (3, 2)]

/-- The first three cells are the outgoing row of centre 0. The seed
constraints on column 0 and row 3 leave this prefix list common to all seeds. -/
private def initialFrontier : List Prefix :=
    [(remainingPositions, [⟨0,1,1⟩]),
     (remainingPositions, [⟨0,3,2⟩, ⟨0,1,1⟩]),
     (remainingPositions, [⟨0,3,3⟩, ⟨0,1,1⟩]),
     (remainingPositions, [⟨0,3,4⟩, ⟨0,1,1⟩]),
     (remainingPositions, [⟨0,3,5⟩, ⟨0,1,1⟩]),
     (remainingPositions, [⟨0,2,2⟩, ⟨0,1,1⟩]),
     (remainingPositions, [⟨0,3,3⟩, ⟨0,2,2⟩, ⟨0,1,1⟩]),
     (remainingPositions, [⟨0,3,4⟩, ⟨0,2,2⟩, ⟨0,1,1⟩]),
     (remainingPositions, [⟨0,3,5⟩, ⟨0,2,2⟩, ⟨0,1,1⟩]),
     (remainingPositions, [⟨0,2,3⟩, ⟨0,1,1⟩]),
     (remainingPositions, [⟨0,3,2⟩, ⟨0,2,3⟩, ⟨0,1,1⟩]),
     (remainingPositions, [⟨0,3,4⟩, ⟨0,2,3⟩, ⟨0,1,1⟩]),
     (remainingPositions, [⟨0,3,5⟩, ⟨0,2,3⟩, ⟨0,1,1⟩]),
     (remainingPositions, [⟨0,2,4⟩, ⟨0,1,1⟩]),
     (remainingPositions, [⟨0,3,2⟩, ⟨0,2,4⟩, ⟨0,1,1⟩]),
     (remainingPositions, [⟨0,3,3⟩, ⟨0,2,4⟩, ⟨0,1,1⟩]),
     (remainingPositions, [⟨0,3,5⟩, ⟨0,2,4⟩, ⟨0,1,1⟩]),
     (remainingPositions, [⟨0,2,5⟩, ⟨0,1,1⟩]),
     (remainingPositions, [⟨0,3,2⟩, ⟨0,2,5⟩, ⟨0,1,1⟩]),
     (remainingPositions, [⟨0,3,3⟩, ⟨0,2,5⟩, ⟨0,1,1⟩]),
     (remainingPositions, [⟨0,3,4⟩, ⟨0,2,5⟩, ⟨0,1,1⟩])]

private def seed1212 : Seed := ⟨1,2,1,2⟩
private theorem check_seed_1212 : checkTables ⟨1,2,1,2⟩ (certificates ⟨1,2,1,2⟩) positions [] = true := by
  apply check_frontier (depth := 3)
  have h : frontier seed1212 3 positions [] = initialFrontier := by decide +kernel
  change ∀ b ∈ frontier seed1212 3 positions [],
    checkTables seed1212 (certificates seed1212) b.1 b.2 = true
  rw [h]
  intro b hb
  simp only [initialFrontier, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private def seed1221 : Seed := ⟨1,2,2,1⟩
private theorem check_seed_1221 : checkTables ⟨1,2,2,1⟩ (certificates ⟨1,2,2,1⟩) positions [] = true := by
  apply check_frontier (depth := 3)
  have h : frontier seed1221 3 positions [] = initialFrontier := by decide +kernel
  change ∀ b ∈ frontier seed1221 3 positions [],
    checkTables seed1221 (certificates seed1221) b.1 b.2 = true
  rw [h]
  intro b hb
  simp only [initialFrontier, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private def seed1310 : Seed := ⟨1,3,1,0⟩
private theorem check_seed_1310 : checkTables ⟨1,3,1,0⟩ (certificates ⟨1,3,1,0⟩) positions [] = true := by
  apply check_frontier (depth := 3)
  have h : frontier seed1310 3 positions [] = initialFrontier := by decide +kernel
  change ∀ b ∈ frontier seed1310 3 positions [],
    checkTables seed1310 (certificates seed1310) b.1 b.2 = true
  rw [h]
  intro b hb
  simp only [initialFrontier, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private def seed1320 : Seed := ⟨1,3,2,0⟩
private theorem check_seed_1320 : checkTables ⟨1,3,2,0⟩ (certificates ⟨1,3,2,0⟩) positions [] = true := by
  apply check_frontier (depth := 3)
  have h : frontier seed1320 3 positions [] = initialFrontier := by decide +kernel
  change ∀ b ∈ frontier seed1320 3 positions [],
    checkTables seed1320 (certificates seed1320) b.1 b.2 = true
  rw [h]
  intro b hb
  simp only [initialFrontier, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private def seed2112 : Seed := ⟨2,1,1,2⟩
private theorem check_seed_2112 : checkTables ⟨2,1,1,2⟩ (certificates ⟨2,1,1,2⟩) positions [] = true := by
  apply check_frontier (depth := 3)
  have h : frontier seed2112 3 positions [] = initialFrontier := by decide +kernel
  change ∀ b ∈ frontier seed2112 3 positions [],
    checkTables seed2112 (certificates seed2112) b.1 b.2 = true
  rw [h]
  intro b hb
  simp only [initialFrontier, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private def seed2121 : Seed := ⟨2,1,2,1⟩
private theorem check_seed_2121 : checkTables ⟨2,1,2,1⟩ (certificates ⟨2,1,2,1⟩) positions [] = true := by
  apply check_frontier (depth := 3)
  have h : frontier seed2121 3 positions [] = initialFrontier := by decide +kernel
  change ∀ b ∈ frontier seed2121 3 positions [],
    checkTables seed2121 (certificates seed2121) b.1 b.2 = true
  rw [h]
  intro b hb
  simp only [initialFrontier, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private def seed2310 : Seed := ⟨2,3,1,0⟩
private theorem check_seed_2310 : checkTables ⟨2,3,1,0⟩ (certificates ⟨2,3,1,0⟩) positions [] = true := by
  apply check_frontier (depth := 3)
  have h : frontier seed2310 3 positions [] = initialFrontier := by decide +kernel
  change ∀ b ∈ frontier seed2310 3 positions [],
    checkTables seed2310 (certificates seed2310) b.1 b.2 = true
  rw [h]
  intro b hb
  simp only [initialFrontier, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private def seed2320 : Seed := ⟨2,3,2,0⟩
private theorem check_seed_2320 : checkTables ⟨2,3,2,0⟩ (certificates ⟨2,3,2,0⟩) positions [] = true := by
  apply check_frontier (depth := 3)
  have h : frontier seed2320 3 positions [] = initialFrontier := by decide +kernel
  change ∀ b ∈ frontier seed2320 3 positions [],
    checkTables seed2320 (certificates seed2320) b.1 b.2 = true
  rw [h]
  intro b hb
  simp only [initialFrontier, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private def seed3101 : Seed := ⟨3,1,0,1⟩
private theorem check_seed_3101 : checkTables ⟨3,1,0,1⟩ (certificates ⟨3,1,0,1⟩) positions [] = true := by
  apply check_frontier (depth := 3)
  have h : frontier seed3101 3 positions [] = initialFrontier := by decide +kernel
  change ∀ b ∈ frontier seed3101 3 positions [],
    checkTables seed3101 (certificates seed3101) b.1 b.2 = true
  rw [h]
  intro b hb
  simp only [initialFrontier, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private def seed3102 : Seed := ⟨3,1,0,2⟩
private theorem check_seed_3102 : checkTables ⟨3,1,0,2⟩ (certificates ⟨3,1,0,2⟩) positions [] = true := by
  apply check_frontier (depth := 3)
  have h : frontier seed3102 3 positions [] = initialFrontier := by decide +kernel
  change ∀ b ∈ frontier seed3102 3 positions [],
    checkTables seed3102 (certificates seed3102) b.1 b.2 = true
  rw [h]
  intro b hb
  simp only [initialFrontier, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private def seed3201 : Seed := ⟨3,2,0,1⟩
private theorem check_seed_3201 : checkTables ⟨3,2,0,1⟩ (certificates ⟨3,2,0,1⟩) positions [] = true := by
  apply check_frontier (depth := 3)
  have h : frontier seed3201 3 positions [] = initialFrontier := by decide +kernel
  change ∀ b ∈ frontier seed3201 3 positions [],
    checkTables seed3201 (certificates seed3201) b.1 b.2 = true
  rw [h]
  intro b hb
  simp only [initialFrontier, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private def seed3202 : Seed := ⟨3,2,0,2⟩
private theorem check_seed_3202 : checkTables ⟨3,2,0,2⟩ (certificates ⟨3,2,0,2⟩) positions [] = true := by
  apply check_frontier (depth := 3)
  have h : frontier seed3202 3 positions [] = initialFrontier := by decide +kernel
  change ∀ b ∈ frontier seed3202 3 positions [],
    checkTables seed3202 (certificates seed3202) b.1 b.2 = true
  rw [h]
  intro b hb
  simp only [initialFrontier, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

theorem all_seeds_checked {s : Seed} (h : s ∈ seeds) :
    checkTables s (certificates s) positions [] = true := by
  simp only [seeds, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_seed_1212
  · exact check_seed_1221
  · exact check_seed_1310
  · exact check_seed_1320
  · exact check_seed_2112
  · exact check_seed_2121
  · exact check_seed_2310
  · exact check_seed_2320
  · exact check_seed_3101
  · exact check_seed_3102
  · exact check_seed_3201
  · exact check_seed_3202

end D5.S3.Combinatorics.Graph.Rainbow.DegreeFive
