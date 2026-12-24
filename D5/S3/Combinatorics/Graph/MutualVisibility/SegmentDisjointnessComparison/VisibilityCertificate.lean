/- GID: D5/S3/Combinatorics/Graph/MutualVisibility/SegmentDisjointnessComparison/VisibilityCertificate
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:formal-unit-only)
   anchors: []
   utility: none
   digest: Finite shortest-walk and visibility certificates for the two ten-vertex graphs. -/

module

prelude

public import Init.ByCases
public import Init.Data.BitVec.Bootstrap
public import Init.Data.List.Impl
public import Init.Omega
public import Init.Data.BitVec.Lemmas
public import Init.Data.List.FinRange
public import Init.Data.List.Find

@[expose] public section

/-! The finite computation for issue 46324. Vertices are the ten segments in
lexicographic order of their pairs of point indices. -/
namespace FivePointVisibility

abbrev V := Fin 10
abbrev Mask := BitVec 10

def edgesA : List (V × V) :=
  [(0,7), (0,8), (0,9), (1,9), (2,4), (3,4), (3,5), (3,7), (4,9), (6,7)]

def edgesB : List (V × V) :=
  [(0,7), (0,8), (0,9), (1,5), (1,6), (1,9), (2,6), (2,8), (3,4), (3,5),
   (3,7), (4,9), (5,8), (6,7)]

def edge (es : List (V × V)) (u v : V) : Bool :=
  decide (u ≠ v) && (es.contains (u,v) || es.contains (v,u))

private theorem edge_symm (es : List (V × V)) (u v : V) : edge es u v = edge es v u := by
  simp only [edge, ne_comm, Bool.or_comm]

private theorem edge_irrefl (es : List (V × V)) (u : V) : edge es u u = false := by
  simp [edge]

def vertices : List V := List.finRange 10

private theorem mem_vertices (v : V) : v ∈ vertices := List.mem_finRange v

def occupied (m : Mask) (v : V) : Bool := m.getLsbD v.val
def size (m : Mask) : Nat := (vertices.filter (occupied m)).length
def singletonMask (v : V) : Mask := BitVec.twoPow 10 v.val

def pack : List V → Mask
  | [] => 0
  | v :: vs => singletonMask v ||| pack vs

private theorem occupied_pack (vs : List V) (v : V) :
    occupied (pack vs) v = true ↔ v ∈ vs := by
  induction vs with
  | nil => simp [pack, occupied]
  | cons w ws ih =>
    have hw : occupied (singletonMask w) v = true ↔ v = w := by
      simp [occupied, singletonMask, Fin.ext_iff, eq_comm]
    unfold pack
    unfold occupied at hw ih ⊢
    rw [BitVec.getLsbD_or]
    rw [Bool.or_eq_true, hw, ih, List.mem_cons]

private theorem disjoint_mask {m n : Mask} :
    (m &&& n) = 0 ↔ ∀ v : V, occupied n v = true → occupied m v = false := by
  constructor
  · intro h v hn
    have hb := congrArg (fun a : Mask => occupied a v) h
    have hn' : n.getLsbD v.val = true := hn
    change (m &&& n).getLsbD v.val = (0 : Mask).getLsbD v.val at hb
    rw [BitVec.getLsbD_and, hn', Bool.and_true] at hb
    calc
      occupied m v = (0 : Mask).getLsbD v.val := hb
      _ = false := BitVec.getLsbD_zero
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h' : (occupied m ⟨i, hi⟩ && occupied n ⟨i, hi⟩) = false := by
      cases hn : occupied n ⟨i, hi⟩
      · simp
      · simp [h ⟨i, hi⟩ hn]
    simpa [occupied] using h'

/-- Walks indexed by length and vertex support. The bridge to Mathlib uses
the corresponding nil and cons constructors. -/
inductive Walk (es : List (V × V)) : V → V → Nat → List V → Prop
  | nil (u) : Walk es u u 0 [u]
  | cons {u w v n l} : edge es u w = true → Walk es w v n l →
      Walk es u v (n+1) (u :: l)

def Shortest (es : List (V × V)) (u v : V) (n : Nat) : Prop :=
  ∀ k l, Walk es u v k l → n ≤ k

def See (es : List (V × V)) (m : Mask) (u v : V) : Prop :=
  ∃ n l, Walk es u v n l ∧ Shortest es u v n ∧
    ∀ w ∈ l, occupied m w = true → w = u ∨ w = v

def Mutual (es : List (V × V)) (m : Mask) : Prop :=
  ∀ u v, u < v → occupied m u = true → occupied m v = true → See es m u v

def Outer (es : List (V × V)) (m : Mask) : Prop :=
  ∀ u v, u < v → (occupied m u = true ∨ occupied m v = true) → See es m u v

def Dual (es : List (V × V)) (m : Mask) : Prop :=
  ∀ u v, u < v → (occupied m u = occupied m v) → See es m u v

def Slide (es : List (V × V)) (m n : Mask) : Prop :=
  ∃ u v, edge es u v = true ∧ (m &&& ~~~n) = singletonMask u ∧
    (n &&& ~~~m) = singletonMask v

/-- Consecutive configurations are related by a slide. -/
inductive Chain {α : Type} (R : α → α → Prop) : α → List α → Prop
  | nil (a) : Chain R a []
  | cons {a b tail} : R a b → Chain R b tail → Chain R a (b :: tail)

/-- Every configuration has the initial cardinality. Every vertex is occupied
at some step, including the initial configuration. -/
def Mobile (es : List (V × V)) (m : Mask) : Prop :=
  ∃ tail : List Mask,
    Chain (Slide es) m tail ∧
    (∀ t ∈ m :: tail, size t = size m ∧ Mutual es t) ∧
    ∀ v : V, ∃ t ∈ m :: tail, occupied t v = true

private def allPairs (f : V → V → Bool) : Bool :=
  vertices.all fun u => vertices.all fun v => f u v

private theorem allPairs_spec {f : V → V → Bool} :
    allPairs f = true ↔ ∀ u v, f u v = true := by
  simp [allPairs, List.all_eq_true, mem_vertices]

private abbrev Distances := V → V → Nat
private abbrev Internals := V → V → List Mask

/-- A Bellman lower bound on distance. It is checked even on edges that
will never appear in a shortest-path witness. -/
private def lowerCheck (es : List (V × V)) (d : Distances) : Bool :=
  (vertices.all fun v => d v v == 0) &&
    allPairs fun u v =>
      vertices.all fun w => !edge es u w || decide (d u v ≤ d w v + 1)

private theorem lower_of_check {es : List (V × V)} {d : Distances}
    (hd : lowerCheck es d = true) {u v n l} (h : Walk es u v n l) : d u v ≤ n := by
  simp only [lowerCheck, Bool.and_eq_true] at hd
  have hdiag := List.all_eq_true.mp hd.1
  have hstep := allPairs_spec.mp hd.2
  induction h with
  | nil v =>
    have hv := hdiag v (mem_vertices v)
    simpa using hv
  | @cons u w v n l huw _ ih =>
    have hw := List.all_eq_true.mp (hstep u v) w (mem_vertices w)
    simp [huw] at hw
    exact Nat.le_trans hw (Nat.succ_le_succ ih)

/-- Exact-length walk supports. The certified lower bound prunes a
branch only if its remaining length cannot reach the destination. -/
private def supports (es : List (V × V)) (d : Distances) :
    Nat → V → V → List (List V)
  | 0, u, v => if u = v then [[u]] else []
  | n+1, u, v => vertices.flatMap fun w =>
      if edge es u w = true ∧ d w v ≤ n then
        (supports es d n w v).map (u :: ·)
      else []

private theorem mem_supports {es : List (V × V)} {d : Distances}
    (hd : lowerCheck es d = true) {n u v l} :
    l ∈ supports es d n u v ↔ Walk es u v n l := by
  induction n generalizing u v l with
  | zero =>
    constructor
    · by_cases hu : u = v
      · subst v
        intro hl
        have he : l = [u] := by simpa [supports] using hl
        subst l
        exact .nil u
      · simp [supports, hu]
    · intro h
      cases h
      simp [supports]
  | succ n ih =>
    constructor
    · simp only [supports, List.mem_flatMap]
      rintro ⟨w, _, hw⟩
      split at hw
      · rename_i he
        obtain ⟨xs, hxs, rfl⟩ := List.mem_map.mp hw
        exact .cons he.1 (ih.mp hxs)
      · contradiction
    · intro h
      cases h with
      | @cons _ w _ _ xs he ht =>
        exact List.mem_flatMap.mpr ⟨w, mem_vertices w, by
          simp only [he, true_and, ite_eq_left (lower_of_check hd ht)]
          exact List.mem_map.mpr ⟨xs, ih.mpr ht, rfl⟩⟩

private def internalMask (u v : V) (l : List V) : Mask :=
  pack (l.filter fun w => decide (w ≠ u ∧ w ≠ v))

private theorem clear_spec {m : Mask} {u v : V} {l : List V} :
    (m &&& internalMask u v l) = 0 ↔
      ∀ w ∈ l, occupied m w = true → w = u ∨ w = v := by
  rw [disjoint_mask]
  simp only [internalMask, occupied_pack, List.mem_filter, decide_eq_true_eq]
  constructor
  · intro h w hw hm
    by_cases hu : w = u
    · exact Or.inl hu
    · by_cases hv : w = v
      · exact Or.inr hv
      · have hblock := h w ⟨hw, hu, hv⟩
        rw [hm] at hblock
        contradiction
  · intro h w hw
    cases hm : occupied m w
    · rfl
    · obtain hu | hv := h w hw.1 hm
      · exact False.elim (hw.2.1 hu)
      · exact False.elim (hw.2.2 hv)

/-- Only the upper triangle is used for visibility. A nonempty list certifies
the distance, and equality with the exact-length search certifies completeness. -/
private def rowCheck (es : List (V × V)) (d : Distances) (rows : Internals) (u v : V) :=
  !decide (u < v) ||
    (!(rows u v).isEmpty && rows u v ==
      (supports es d (d u v) u v).map (internalMask u v))

private theorem row_walk {es : List (V × V)} {d : Distances} {rows : Internals}
    (hd : lowerCheck es d = true) {u v : V} (huv : u < v)
    (hr : rowCheck es d rows u v = true) : ∃ l, Walk es u v (d u v) l := by
  simp only [rowCheck, huv, decide_true, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, beq_iff_eq] at hr
  cases hrows : rows u v with
  | nil => simp [hrows] at hr
  | cons r rs =>
    have hm : r ∈ (supports es d (d u v) u v).map (internalMask u v) := by
      rw [← hr.2, hrows]
      simp
    obtain ⟨l, hl, _⟩ := List.mem_map.mp hm
    exact ⟨l, (mem_supports hd).mp hl⟩

private theorem see_of_check {es : List (V × V)} {d : Distances} {rows : Internals}
    (hd : lowerCheck es d = true) {u v : V} (huv : u < v)
    (hr : rowCheck es d rows u v = true) (m : Mask) :
    ((rows u v).any fun n => (m &&& n) == 0) = true ↔ See es m u v := by
  obtain ⟨lmin, hmin⟩ := row_walk hd huv hr
  simp only [rowCheck, huv, decide_true, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, beq_iff_eq] at hr
  rw [List.any_eq_true, hr.2]
  simp only [List.mem_map, beq_iff_eq]
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, hc⟩
    exact ⟨d u v, l, (mem_supports hd).mp hl, fun _ _ h => lower_of_check hd h,
      clear_spec.mp hc⟩
  · rintro ⟨n, l, hp, hshort, hclear⟩
    have hn : d u v = n := Nat.le_antisymm (lower_of_check hd hp) (hshort _ lmin hmin)
    subst n
    exact ⟨internalMask u v l, ⟨l, (mem_supports hd).mpr hp, rfl⟩, clear_spec.mpr hclear⟩

private def pairVisible (rows : Internals) (m : Mask) (u v : V) : Bool :=
  (rows u v).any fun n => (m &&& n) == 0

private def checkVisibility (required : Bool → Bool → Bool) (rows : Internals) (m : Mask) :
    Bool :=
  allPairs fun u v =>
    !(decide (u < v) && required (occupied m u) (occupied m v)) || pairVisible rows m u v

private theorem checkVisibility_spec {es : List (V × V)} {d : Distances}
    {rows : Internals} (hd : lowerCheck es d = true)
    (hr : allPairs (rowCheck es d rows) = true)
    (required : Bool → Bool → Bool) (m : Mask) :
    checkVisibility required rows m = true ↔
      ∀ u v, u < v → required (occupied m u) (occupied m v) = true → See es m u v := by
  rw [checkVisibility, allPairs_spec]
  constructor
  · intro h u v huv hreq
    have huv' := h u v
    simp only [huv, decide_true, hreq, Bool.and_true, Bool.not_true, Bool.false_or] at huv'
    exact (see_of_check hd huv (allPairs_spec.mp hr u v) m).mp huv'
  · intro h u v
    by_cases huv : u < v
    · cases hreq : required (occupied m u) (occupied m v)
      · simp [huv]
      · have hsee := (see_of_check hd huv (allPairs_spec.mp hr u v) m).mpr (h u v huv hreq)
        simpa only [huv, decide_true, hreq, Bool.and_true, Bool.not_true, Bool.false_or]
          using (show pairVisible rows m u v = true from hsee)
    · simp [huv]

private theorem mutual_spec {es : List (V × V)} {d : Distances} {rows : Internals}
    (hd : lowerCheck es d = true) (hr : allPairs (rowCheck es d rows) = true) (m : Mask) :
    checkVisibility (· && ·) rows m = true ↔ Mutual es m := by
  simp only [checkVisibility_spec hd hr, Mutual, Bool.and_eq_true, and_imp]

private theorem outer_spec {es : List (V × V)} {d : Distances} {rows : Internals}
    (hd : lowerCheck es d = true) (hr : allPairs (rowCheck es d rows) = true) (m : Mask) :
    checkVisibility (· || ·) rows m = true ↔ Outer es m := by
  simp only [checkVisibility_spec hd hr, Outer, Bool.or_eq_true]

private theorem dual_spec {es : List (V × V)} {d : Distances} {rows : Internals}
    (hd : lowerCheck es d = true) (hr : allPairs (rowCheck es d rows) = true) (m : Mask) :
    checkVisibility (· == ·) rows m = true ↔ Dual es m := by
  simp only [checkVisibility_spec hd hr, Dual, beq_iff_eq]

/- The tables give original-graph distances and internal masks of shortest walks.
The kernel checks both tables against the edge lists. -/
private def table {α : Type} [Inhabited α] (data : Array (Array α)) (u v : V) : α :=
  (data[u.val]!)[v.val]!

private def distA : Distances := table #[
  #[0, 2, 3, 2, 2, 3, 2, 1, 1, 1],
  #[2, 0, 3, 3, 2, 4, 4, 3, 3, 1],
  #[3, 3, 0, 2, 1, 3, 4, 3, 4, 2],
  #[2, 3, 2, 0, 1, 1, 2, 1, 3, 2],
  #[2, 2, 1, 1, 0, 2, 3, 2, 3, 1],
  #[3, 4, 3, 1, 2, 0, 3, 2, 4, 3],
  #[2, 4, 4, 2, 3, 3, 0, 1, 3, 3],
  #[1, 3, 3, 1, 2, 2, 1, 0, 2, 2],
  #[1, 3, 4, 3, 3, 4, 3, 2, 0, 2],
  #[1, 1, 2, 2, 1, 3, 3, 2, 2, 0]
]

private def rowsA : Internals := table #[
  #[[], [512], [528], [128], [512], [136], [128], [0], [0], [0]],
  #[[], [], [528], [528], [512], [536], [641], [513], [513], [0]],
  #[[], [], [], [16], [0], [24], [152], [24], [529], [16]],
  #[[], [], [], [], [0], [0], [128], [0], [129], [16]],
  #[[], [], [], [], [], [8], [136], [8], [513], [0]],
  #[[], [], [], [], [], [], [136], [8], [137], [24]],
  #[[], [], [], [], [], [], [], [0], [129], [129]],
  #[[], [], [], [], [], [], [], [], [1], [1]],
  #[[], [], [], [], [], [], [], [], [], [1]],
  #[[], [], [], [], [], [], [], [], [], []]
]

private def distB : Distances := table #[
  #[0, 2, 2, 2, 2, 2, 2, 1, 1, 1],
  #[2, 0, 2, 2, 2, 1, 1, 2, 2, 1],
  #[2, 2, 0, 3, 4, 2, 1, 2, 1, 3],
  #[2, 2, 3, 0, 1, 1, 2, 1, 2, 2],
  #[2, 2, 4, 1, 0, 2, 3, 2, 3, 1],
  #[2, 1, 2, 1, 2, 0, 2, 2, 1, 2],
  #[2, 1, 1, 2, 3, 2, 0, 1, 2, 2],
  #[1, 2, 2, 1, 2, 2, 1, 0, 2, 2],
  #[1, 2, 1, 2, 3, 1, 2, 2, 0, 2],
  #[1, 1, 3, 2, 1, 2, 2, 2, 2, 0]
]

private def rowsB : Internals := table #[
  #[[], [512], [256], [128], [512], [256], [128], [0], [0], [0]],
  #[[], [], [64], [32], [512], [0], [0], [64], [32], [0]],
  #[[], [], [], [192, 288], [578, 200, 769, 296], [256], [0], [64], [0], [66, 257]],
  #[[], [], [], [], [0], [0], [128], [0], [32], [16]],
  #[[], [], [], [], [], [8], [136, 514], [8], [40, 513], [0]],
  #[[], [], [], [], [], [], [2], [8], [0], [2]],
  #[[], [], [], [], [], [], [], [0], [4], [2]],
  #[[], [], [], [], [], [], [], [], [1], [1]],
  #[[], [], [], [], [], [], [], [], [], [1]],
  #[[], [], [], [], [], [], [], [], [], []]
]

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem lowerA : lowerCheck edgesA distA = true := by decide
private theorem lowerB : lowerCheck edgesB distB = true := by decide
private theorem rowsA_spec : allPairs (rowCheck edgesA distA rowsA) = true := by decide
private theorem rowsB_spec : allPairs (rowCheck edgesB distB rowsB) = true := by decide

private theorem ordered_walkA (u v : V) (h : u < v) : ∃ n l, Walk edgesA u v n l := by
  obtain ⟨l, hl⟩ := row_walk lowerA h (allPairs_spec.mp rowsA_spec u v)
  exact ⟨_, l, hl⟩

private theorem ordered_walkB (u v : V) (h : u < v) : ∃ n l, Walk edgesB u v n l := by
  obtain ⟨l, hl⟩ := row_walk lowerB h (allPairs_spec.mp rowsB_spec u v)
  exact ⟨_, l, hl⟩

/-- Enumerate every ten-bit mask in eight blocks of 128 masks. -/
private def checkBlock (f : Mask → Bool) (hi : Fin 8) : Bool :=
  (List.finRange 128).all fun lo => f (BitVec.ofNat 10 (128 * hi.val + lo.val))

private theorem checkMasks_spec {f : Mask → Bool} (h : ∀ hi, checkBlock f hi = true)
    (m : Mask) : f m = true := by
  have hm : m.toNat < 1024 := m.isLt
  let hi : Fin 8 := ⟨m.toNat / 128, by omega⟩
  let lo : Fin 128 := ⟨m.toNat % 128, Nat.mod_lt _ (by decide)⟩
  have hn : 128 * hi.val + lo.val = m.toNat := Nat.div_add_mod m.toNat 128
  have hl := List.all_eq_true.mp (h hi) lo (List.mem_finRange lo)
  simpa [hn] using hl

private theorem allBlocks {f : Mask → Bool} (h : ∀ hi : Fin 8,
    checkBlock f (Fin.ofNat 8 hi.val) = true) :
    ∀ hi, checkBlock f hi = true := by
  intro hi
  simpa using h hi

private theorem blockZero (f : Mask → Bool) :
    ∀ i : Fin 0, checkBlock f (Fin.ofNat 8 i.val) = true :=
  fun i => i.elim0

private theorem blockSucc (f : Mask → Bool) {n : Nat}
    (init : ∀ i : Fin n, checkBlock f (Fin.ofNat 8 i.val) = true)
    (last : checkBlock f (Fin.ofNat 8 n) = true) :
    ∀ i : Fin (n+1), checkBlock f (Fin.ofNat 8 i.val) = true :=
  Fin.lastCases last (fun i => init i)

def witnessA : Mask := 358

private theorem witnessA_size : size witnessA = 5 := by decide

private theorem witnessA_outer : Outer edgesA witnessA :=
  (outer_spec lowerA rowsA_spec _).mp (by decide)

private theorem witnessA_dual : Dual edgesA witnessA :=
  (dual_spec lowerA rowsA_spec _).mp (by decide)

private def checkLargeA (m : Mask) : Bool :=
  decide (size m < 5) || m == witnessA || !checkVisibility (· && ·) rowsA m

private theorem checkLargeA_0 : checkBlock checkLargeA 0 = true := by decide
private theorem checkLargeA_1 : checkBlock checkLargeA 1 = true := by decide
private theorem checkLargeA_2 : checkBlock checkLargeA 2 = true := by decide
private theorem checkLargeA_3 : checkBlock checkLargeA 3 = true := by decide
private theorem checkLargeA_4 : checkBlock checkLargeA 4 = true := by decide
private theorem checkLargeA_5 : checkBlock checkLargeA 5 = true := by decide
private theorem checkLargeA_6 : checkBlock checkLargeA 6 = true := by decide
private theorem checkLargeA_7 : checkBlock checkLargeA 7 = true := by decide

private theorem checkLargeA_valid : ∀ hi, checkBlock checkLargeA hi = true := by
  apply allBlocks
  refine blockSucc _ ?_ checkLargeA_7
  refine blockSucc _ ?_ checkLargeA_6
  refine blockSucc _ ?_ checkLargeA_5
  refine blockSucc _ ?_ checkLargeA_4
  refine blockSucc _ ?_ checkLargeA_3
  refine blockSucc _ ?_ checkLargeA_2
  refine blockSucc _ ?_ checkLargeA_1
  refine blockSucc _ ?_ checkLargeA_0
  exact blockZero _

private theorem large_mutualA_unique {m : Mask} (hs : 5 ≤ size m) (hm : Mutual edgesA m) :
    m = witnessA := by
  have h := checkMasks_spec checkLargeA_valid m
  have hc := (mutual_spec lowerA rowsA_spec m).mpr hm
  simpa [checkLargeA, hc, Nat.not_lt.mpr hs] using h

private theorem slide_ne {es : List (V × V)} {m n : Mask} (h : Slide es m n) : m ≠ n := by
  rintro rfl
  obtain ⟨u, _, _, hu, _⟩ := h
  have h0 := congrArg (fun b : Mask => b.getLsbD u.val) hu
  simp [singletonMask, u.isLt] at h0

private theorem no_large_mobileA (m : Mask) (hs : 5 ≤ size m) : ¬ Mobile edgesA m := by
  rintro ⟨tail, hchain, hall, hcover⟩
  have hm := large_mutualA_unique hs (hall m (List.mem_cons_self ..)).2
  cases tail with
  | nil =>
    obtain ⟨t, ht, h0⟩ := hcover 0
    have htm : t = m := by simpa using ht
    rw [htm, hm] at h0
    exact (by decide : occupied witnessA 0 ≠ true) h0
  | cons t tail =>
    cases hchain with
    | cons hstep _ =>
      have ht := hall t (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have ht' := large_mutualA_unique (ht.1 ▸ hs) ht.2
      exact slide_ne hstep (hm.trans ht'.symm)

private def checkLargeB (required : Bool → Bool → Bool) (m : Mask) : Bool :=
  decide (size m < 4) || !checkVisibility required rowsB m

private theorem checkLargeOuterB_0 : checkBlock (checkLargeB (· || ·)) 0 = true := by decide
private theorem checkLargeOuterB_1 : checkBlock (checkLargeB (· || ·)) 1 = true := by decide
private theorem checkLargeOuterB_2 : checkBlock (checkLargeB (· || ·)) 2 = true := by decide
private theorem checkLargeOuterB_3 : checkBlock (checkLargeB (· || ·)) 3 = true := by decide
private theorem checkLargeOuterB_4 : checkBlock (checkLargeB (· || ·)) 4 = true := by decide
private theorem checkLargeOuterB_5 : checkBlock (checkLargeB (· || ·)) 5 = true := by decide
private theorem checkLargeOuterB_6 : checkBlock (checkLargeB (· || ·)) 6 = true := by decide
private theorem checkLargeOuterB_7 : checkBlock (checkLargeB (· || ·)) 7 = true := by decide

private theorem checkLargeOuterB_valid : ∀ hi, checkBlock (checkLargeB (· || ·)) hi = true := by
  apply allBlocks
  refine blockSucc _ ?_ checkLargeOuterB_7
  refine blockSucc _ ?_ checkLargeOuterB_6
  refine blockSucc _ ?_ checkLargeOuterB_5
  refine blockSucc _ ?_ checkLargeOuterB_4
  refine blockSucc _ ?_ checkLargeOuterB_3
  refine blockSucc _ ?_ checkLargeOuterB_2
  refine blockSucc _ ?_ checkLargeOuterB_1
  refine blockSucc _ ?_ checkLargeOuterB_0
  exact blockZero _

private theorem checkLargeDualB_0 : checkBlock (checkLargeB (· == ·)) 0 = true := by decide
private theorem checkLargeDualB_1 : checkBlock (checkLargeB (· == ·)) 1 = true := by decide
private theorem checkLargeDualB_2 : checkBlock (checkLargeB (· == ·)) 2 = true := by decide
private theorem checkLargeDualB_3 : checkBlock (checkLargeB (· == ·)) 3 = true := by decide
private theorem checkLargeDualB_4 : checkBlock (checkLargeB (· == ·)) 4 = true := by decide
private theorem checkLargeDualB_5 : checkBlock (checkLargeB (· == ·)) 5 = true := by decide
private theorem checkLargeDualB_6 : checkBlock (checkLargeB (· == ·)) 6 = true := by decide
private theorem checkLargeDualB_7 : checkBlock (checkLargeB (· == ·)) 7 = true := by decide

private theorem checkLargeDualB_valid : ∀ hi, checkBlock (checkLargeB (· == ·)) hi = true := by
  apply allBlocks
  refine blockSucc _ ?_ checkLargeDualB_7
  refine blockSucc _ ?_ checkLargeDualB_6
  refine blockSucc _ ?_ checkLargeDualB_5
  refine blockSucc _ ?_ checkLargeDualB_4
  refine blockSucc _ ?_ checkLargeDualB_3
  refine blockSucc _ ?_ checkLargeDualB_2
  refine blockSucc _ ?_ checkLargeDualB_1
  refine blockSucc _ ?_ checkLargeDualB_0
  exact blockZero _

private theorem no_large_outerB (m : Mask) (hs : 4 ≤ size m) : ¬ Outer edgesB m := by
  intro h
  have hc := (outer_spec lowerB rowsB_spec m).mpr h
  have hcheck := checkMasks_spec checkLargeOuterB_valid m
  simp [checkLargeB, Nat.not_lt.mpr hs, hc] at hcheck

private theorem no_large_dualB (m : Mask) (hs : 4 ≤ size m) : ¬ Dual edgesB m := by
  intro h
  have hc := (dual_spec lowerB rowsB_spec m).mpr h
  have hcheck := checkMasks_spec checkLargeDualB_valid m
  simp [checkLargeB, Nat.not_lt.mpr hs, hc] at hcheck

def witnessB : Mask := 525
def witnessBTail : List Mask := [652, 904, 912, 848, 338, 368]

private theorem witnessB_size : size witnessB = 4 := by decide

private theorem witnessB_moves : Chain (Slide edgesB) witnessB witnessBTail := by
  refine .cons ⟨0, 7, by decide, by decide, by decide⟩ ?_
  refine .cons ⟨2, 8, by decide, by decide, by decide⟩ ?_
  refine .cons ⟨3, 4, by decide, by decide, by decide⟩ ?_
  refine .cons ⟨7, 6, by decide, by decide, by decide⟩ ?_
  refine .cons ⟨9, 1, by decide, by decide, by decide⟩ ?_
  refine .cons ⟨1, 5, by decide, by decide, by decide⟩ ?_
  exact .nil _

private theorem witnessB_mobile : Mobile edgesB witnessB := by
  refine ⟨witnessBTail, witnessB_moves, ?_, ?_⟩
  · have h : (witnessB :: witnessBTail).all (fun m =>
        (size m == size witnessB) && checkVisibility (· && ·) rowsB m) = true := by decide
    intro t ht
    have hh := List.all_eq_true.mp h t ht
    simp only [Bool.and_eq_true, beq_iff_eq] at hh
    exact ⟨hh.1, (mutual_spec lowerB rowsB_spec t).mp hh.2⟩
  · have h : vertices.all (fun v => (witnessB :: witnessBTail).any (occupied · v)) =
        true := by decide
    intro v
    exact List.any_eq_true.mp (List.all_eq_true.mp h v (mem_vertices v))

private theorem comparisonA :
    ∃ m, size m = 5 ∧ Outer edgesA m ∧ Dual edgesA m ∧
      ∀ t, Mobile edgesA t → size t < size m := by
  refine ⟨witnessA, witnessA_size, witnessA_outer, witnessA_dual, ?_⟩
  intro t ht
  rw [witnessA_size]
  exact Nat.lt_of_not_ge fun hn => no_large_mobileA t hn ht

private theorem comparisonB :
    ∃ m, size m = 4 ∧ Mobile edgesB m ∧
      (∀ t, Outer edgesB t → size t < size m) ∧
      (∀ t, Dual edgesB t → size t < size m) := by
  refine ⟨witnessB, witnessB_size, witnessB_mobile, ?_, ?_⟩
  · intro t ht
    rw [witnessB_size]
    exact Nat.lt_of_not_ge fun hn => no_large_outerB t hn ht
  · intro t ht
    rw [witnessB_size]
    exact Nat.lt_of_not_ge fun hn => no_large_dualB t hn ht

end FivePointVisibility
