/- GID: D5/S3/Combinatorics/Graph/SpiderExactness/AttachmentReplay
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/SpiderExactness/AttachmentReplay
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/SpiderExactness/ConnectedObstructions.result; instance=D5/S3/Combinatorics/Graph/SpiderExactness/ConnectedObstructions.result
   digest: Checked vertex attachments extend representative covers for connected exact spider hosts. -/

import D5.S3.Combinatorics.Graph.SpiderExactness.ConnectedInduced
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.BinaryRec

namespace D5.S3.Combinatorics.Graph.SpiderExactness.AttachmentReplay

open SimpleGraph
open scoped SimpleGraph

/- Row semantics -/

private def triangular (v : Nat) : Nat := v * (v - 1) / 2

private def edgeBit (testBit : Nat → Nat → Bool) (mask u v : Nat) : Bool :=
  if u < v then testBit mask (triangular v + u)
  else if v < u then testBit mask (triangular u + v)
  else false

private def pairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun v => (List.range v).map fun u => (u, v)

private def attach (n parent neighbors : Nat) : Nat :=
  -- Valid parent masks lie below the first bit of the shifted neighbor mask.
  parent + (neighbors <<< triangular (n - 1))

private def spiderEdge (u v : Nat) : Bool :=
  ((u == 0) && (v == 1 || v == 3 || v == 5)) ||
  (u == 1 && v == 2) || (u == 3 && v == 4)

private def pathEdge (u v : Nat) : Bool := u + 1 == v

private def subsetBits (n : Nat) (a b : Nat → Nat → Bool) : Bool :=
  (pairs n).all fun (u, v) => !a u v || b u v

private def strictBits (n : Nat) (a b : Nat → Nat → Bool) : Bool :=
  subsetBits n a b && (pairs n).any (fun (u, v) => !a u v && b u v)

private def entry : List Nat → Nat → Nat
  | [], _ => 0
  | value :: _, 0 => value
  | _ :: rest, i + 1 => entry rest i

private def along (edge : Nat → Nat → Bool) (vertices : List Nat) (u v : Nat) : Bool :=
  edge (entry vertices u) (entry vertices v)

-- A retained row transports adjacency to a target representative.
-- A rejected row exhibits a strict comparison with the spider.
private inductive Row where
  | retained (target : Nat) (vertices : List Nat)
  | rejected (vertices : List Nat)

/- Format validation -/

private def distinctVertices : List Nat → Bool
  | [] => true
  | v :: rest => (rest.all (fun u => u != v)) && distinctVertices rest

private def vertexFormat (size bound : Nat) (vertices : List Nat) : Bool :=
  (vertices.length == size) &&
    vertices.all (fun v => decide (v < bound)) &&
    distinctVertices vertices

private def rowFormat (n : Nat) (targets : List Nat) : Row → Bool
  | .retained target vertices =>
    decide (target < targets.length) && vertexFormat n n vertices
  | .rejected vertices => vertexFormat 6 n vertices

private def maskFormat (n mask : Nat) : Bool := decide (mask < 2 ^ triangular n)

private def width (n : Nat) : Nat := 2 ^ (n - 1) - 1

private def blockFormat (n : Nat) (targets : List Nat) (rows : List Row) : Bool :=
  rows.all (rowFormat n targets)

/- Arithmetic replay -/

private def rowReplay (testBit : Nat → Nat → Bool) (n : Nat) (targets : List Nat) (parent neighbors : Nat) : Row → Bool
  | .retained target vertices =>
    let candidate := edgeBit testBit (attach n parent neighbors)
    let targetEdge := edgeBit testBit (entry targets target)
    (pairs n).all fun (u, v) => candidate u v == along targetEdge vertices u v
  | .rejected vertices =>
    let induced := along (edgeBit testBit (attach n parent neighbors)) vertices
    strictBits 6 induced spiderEdge || strictBits 6 spiderEdge induced

private def blockReplay (testBit : Nat → Nat → Bool) (n : Nat) (targets : List Nat) (parent start : Nat) (rows : List Row) : Bool :=
  (rows.zipIdx start).all fun (row, neighbors) => rowReplay testBit n targets parent neighbors row

/-- Check that four distinct vertices of an order-six mask induce a spanning subgraph of
the four-vertex path in the specified order. -/
def checkPath (mask : Nat) (vertices : List Nat) : Bool :=
  vertexFormat 4 6 vertices &&
    subsetBits 4 (along (edgeBit Nat.testBit mask) vertices) pathEdge


private inductive BlocksChecked (testBit : Nat → Nat → Bool) (n : Nat) (targets : List Nat) :
    List Nat → List (List Row) → Prop
  | nil : BlocksChecked testBit n targets [] []
  | cons {parent parents rows blocks} :
      rows.length = width n →
      blockFormat n targets rows = true →
      blockReplay testBit n targets parent 1 rows = true →
      BlocksChecked testBit n targets parents blocks →
      BlocksChecked testBit n targets (parent :: parents) (rows :: blocks)

/- Low base-eight digits give vertex labels in increasing list-index order. -/
private def unpackVertices : Nat → Nat → List Nat
  | 0, _ => []
  | count + 1, code => code % 8 :: unpackVertices count (code / 8)

/-- The low bit tags a row. A zero bit marks rejection and is followed by six base-eight
vertex digits. A one bit marks retention and is followed by `n` vertex digits and then
the target index. The least significant vertex digit is the first vertex. -/
private def decodeRow (n code : Nat) : Row :=
  let payload := code / 2
  if code % 2 = 0 then
    .rejected (unpackVertices 6 payload)
  else
    .retained (payload / 8 ^ n) (unpackVertices n payload)

/-- Check a parent block in neighbor-mask order, starting with mask one. This checks its
length, the format of each decoded row, and each row's adjacency replay. -/
def checkAttachment (n : Nat) (targets : List Nat) (parent : Nat) (codes : List Nat) : Bool :=
  let rows := codes.map (decodeRow n)
  (rows.length == width n) && blockFormat n targets rows &&
    blockReplay Nat.testBit n targets parent 1 rows

private theorem blocksChecked_of_checkAttachment {n : Nat} {targets parents : List Nat}
    {codes : List (List Nat)}
    (h : List.Forall₂ (fun parent block => checkAttachment n targets parent block = true)
      parents codes) :
    BlocksChecked Nat.testBit n targets parents (codes.map (List.map (decodeRow n))) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    obtain ⟨hsizeFormat, hreplay⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hsize, hformat⟩ := Bool.and_eq_true_iff.mp hsizeFormat
    exact .cons (Nat.eq_of_beq_eq_true hsize) hformat hreplay ih

private theorem triangular_succ (n : Nat) : triangular (n + 1) = triangular n + n := by
  cases n with
  | zero => rfl
  | succ k =>
    change ((k + 1 + 1) * (k + 1)) / 2 = ((k + 1) * k) / 2 + (k + 1)
    rw [Nat.mul_comm (k + 1 + 1), show k + 1 + 1 = k + 2 by rfl, Nat.mul_add,
      Nat.add_mul_div_right _ _ (by decide)]

private theorem triangular_le {m n : Nat} (h : m ≤ n) : triangular m ≤ triangular n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (triangular_succ _ ▸ Nat.le_add_right _ _)

private theorem edgeIndex_lt {n u v : Nat} (huv : u < v) (hv : v < n) :
    triangular v + u < triangular n := by
  calc
    triangular v + u < triangular v + v := Nat.add_lt_add_left huv _
    _ = triangular (v + 1) := (triangular_succ v).symm
    _ ≤ triangular n := triangular_le hv

private theorem testBit_attach {n parent : Nat} (neighbors j : Nat)
    (hparent : maskFormat n parent = true) :
    (attach (n + 1) parent neighbors).testBit j =
      if j < triangular n then parent.testBit j else neighbors.testBit (j - triangular n) := by
  have hbound : parent < 2 ^ triangular n := of_decide_eq_true hparent
  rw [attach, Nat.succ_sub_one, Nat.shiftLeft_eq, Nat.mul_comm neighbors, Nat.add_comm parent]
  exact Nat.testBit_two_pow_mul_add neighbors hbound j

/-- Appending a vertex preserves all edges between old vertices. -/
private theorem edgeBit_attach_castSucc {n parent : Nat} (neighbors : Nat)
    (hparent : maskFormat n parent = true) (u v : Fin n) :
    edgeBit Nat.testBit (attach (n + 1) parent neighbors) u.castSucc.val v.castSucc.val =
      edgeBit Nat.testBit parent u.val v.val := by
  change edgeBit Nat.testBit (attach (n + 1) parent neighbors) u.val v.val =
    edgeBit Nat.testBit parent u.val v.val
  by_cases huv : u.val < v.val
  · simp only [edgeBit, ite_eq_left huv, testBit_attach neighbors _ hparent,
      ite_eq_left (edgeIndex_lt huv v.isLt)]
  · by_cases hvu : v.val < u.val
    · simp only [edgeBit, ite_eq_right huv, ite_eq_left hvu, testBit_attach neighbors _ hparent,
        ite_eq_left (edgeIndex_lt hvu u.isLt)]
    · simp only [edgeBit, ite_eq_right huv, ite_eq_right hvu]

/-- The edge to the last vertex is the corresponding bit of the neighbor mask. -/
private theorem edgeBit_attach_last {n parent : Nat} (neighbors : Nat)
    (hparent : maskFormat n parent = true) (u : Fin n) :
    edgeBit Nat.testBit (attach (n + 1) parent neighbors) u.castSucc.val (Fin.last n).val =
      neighbors.testBit u.val := by
  change edgeBit Nat.testBit (attach (n + 1) parent neighbors) u.val n = neighbors.testBit u.val
  rw [edgeBit, ite_eq_left u.isLt, testBit_attach neighbors _ hparent,
    ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _)), Nat.add_sub_cancel_left]

/-- The simple graph decoded by the table's triangular edge indexing. -/
private def graphOfMask (n mask : Nat) : SimpleGraph (Fin n) where
  Adj u v := edgeBit Nat.testBit mask u.val v.val = true
  symm.symm u v huv := by
    change edgeBit Nat.testBit mask u.val v.val = true at huv
    rcases Nat.lt_trichotomy u.val v.val with huv' | heq | hvu
    · simpa only [edgeBit, ite_eq_left huv', ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt huv'))] using huv
    · simp [edgeBit, heq] at huv
    · simpa only [edgeBit, ite_eq_left hvu, ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt hvu))] using huv
  loopless.irrefl u := by simp [edgeBit]

private theorem graphOfMask_attach_comap {n parent : Nat} (neighbors : Nat)
    (hparent : maskFormat n parent = true) :
    (graphOfMask (n + 1) (attach (n + 1) parent neighbors)).comap Fin.castSucc =
      graphOfMask n parent := by
  ext u v
  change (edgeBit Nat.testBit (attach (n + 1) parent neighbors) u.castSucc.val v.castSucc.val =
    true) ↔ edgeBit Nat.testBit parent u.val v.val = true
  rw [edgeBit_attach_castSucc neighbors hparent]

private theorem graphOfMask_attach_adj_last {n parent : Nat} (neighbors : Nat)
    (hparent : maskFormat n parent = true) (u : Fin n) :
    (graphOfMask (n + 1) (attach (n + 1) parent neighbors)).Adj u.castSucc (Fin.last n) ↔
      neighbors.testBit u.val = true := by
  change (edgeBit Nat.testBit (attach (n + 1) parent neighbors) u.castSucc.val (Fin.last n).val =
    true) ↔ neighbors.testBit u.val = true
  rw [edgeBit_attach_last neighbors hparent]

private def maskOfBits : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, bit => Nat.bit (bit 0) (maskOfBits n (fun i => bit i.succ))

private theorem maskOfBits_lt (n : Nat) (bit : Fin n → Bool) : maskOfBits n bit < 2 ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have htail := ih (fun i => bit i.succ)
    have hlow : (bit 0).toNat < 2 := by
      cases bit 0 <;> decide
    rw [maskOfBits, Nat.bit_val, Nat.pow_succ, Nat.mul_comm (2 ^ n)]
    omega

private theorem testBit_maskOfBits {n : Nat} (bit : Fin n → Bool) (i : Fin n) :
    (maskOfBits n bit).testBit i.val = bit i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Nat.testBit_bit_zero _ _
    · change (Nat.bit (bit 0) (maskOfBits n (fun j => bit j.succ))).testBit (j.val + 1) =
        bit j.succ
      rw [Nat.testBit_add_one, Nat.bit_div_two]
      exact ih _ j

/-- A graph with the specified restriction is represented by one bounded neighbor mask. -/
private theorem exists_attach_mask {n parent : Nat} (G : SimpleGraph (Fin (n + 1)))
    [DecidableRel G.Adj] (hparent : maskFormat n parent = true)
    (hold : G.comap Fin.castSucc = graphOfMask n parent) :
    ∃ neighbors ≤ width (n + 1),
      G = graphOfMask (n + 1) (attach (n + 1) parent neighbors) ∧
      ((∃ u : Fin n, G.Adj u.castSucc (Fin.last n)) → 0 < neighbors) := by
  let bit := fun u : Fin n => decide (G.Adj u.castSucc (Fin.last n))
  let neighbors := maskOfBits n bit
  have hbits (u : Fin n) : neighbors.testBit u.val = true ↔ G.Adj u.castSucc (Fin.last n) := by
    rw [testBit_maskOfBits bit u]
    exact decide_eq_true_iff
  have hbound : neighbors < 2 ^ n := maskOfBits_lt n bit
  refine ⟨neighbors, ?_, ?_, ?_⟩
  · simpa only [width, Nat.succ_sub_one] using
      Nat.le_sub_one_of_lt hbound
  · let H := graphOfMask (n + 1) (attach (n + 1) parent neighbors)
    have hlast (u : Fin n) : G.Adj u.castSucc (Fin.last n) ↔ H.Adj u.castSucc (Fin.last n) :=
      (hbits u).symm.trans (graphOfMask_attach_adj_last neighbors hparent u).symm
    have hrest : G.comap Fin.castSucc = H.comap Fin.castSucc :=
      hold.trans (graphOfMask_attach_comap neighbors hparent).symm
    change G = H
    ext u v
    refine Fin.lastCases ?_ (fun i => ?_) u
    · refine Fin.lastCases ?_ (fun j => ?_) v
      · exact ⟨fun h => (G.irrefl h).elim, fun h => (H.irrefl h).elim⟩
      · exact (G.adj_comm _ _).trans ((hlast j).trans (H.adj_comm _ _))
    · refine Fin.lastCases (hlast i) (fun j => ?_) v
      change (G.comap Fin.castSucc).Adj i j ↔ (H.comap Fin.castSucc).Adj i j
      rw [hrest]
  · rintro ⟨u, hu⟩
    apply Nat.pos_of_ne_zero
    intro hzero
    have h := (hbits u).mpr hu
    rw [hzero, Nat.zero_testBit] at h
    contradiction


private theorem BlocksChecked.lookupRowIndexed
    {testBit : Nat → Nat → Bool} {n : Nat} {targets parents : List Nat}
    {blocks : List (List Row)}
    (checked : BlocksChecked testBit n targets parents blocks)
    {parent neighbors : Nat} (hp : parent ∈ parents)
    (hlo : 1 ≤ neighbors) (hhi : neighbors ≤ width n) :
    ∃ (i : Nat) (rows : List Row) (row : Row),
      parents[i]? = some parent ∧ blocks[i]? = some rows ∧
      rows[neighbors - 1]? = some row ∧
      rowFormat n targets row = true ∧
      rowReplay testBit n targets parent neighbors row = true := by
  induction checked with
  | nil => simp at hp
  | @cons head tail rows rest hlen hformat hreplay hchecked ih =>
    rcases List.mem_cons.mp hp with h | h
    · subst parent
      have hj : neighbors - 1 < rows.length := by omega
      let row := rows[neighbors - 1]
      have hrow : rows[neighbors - 1]? = some row :=
        List.getElem?_eq_some_iff.mpr ⟨hj, rfl⟩
      have hz : (row, neighbors) ∈ rows.zipIdx 1 :=
        List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨hlo, hrow⟩
      exact ⟨0, rows, row, rfl, rfl, hrow,
        List.all_eq_true.mp hformat row (List.mem_of_getElem? hrow),
        List.all_eq_true.mp hreplay (row, neighbors) hz⟩
    · obtain ⟨i, block, row, hparent, hblock, hrow, hf, hr⟩ := ih h
      exact ⟨i + 1, block, row, hparent, hblock, hrow, hf, hr⟩

private theorem BlocksChecked.lookupRow
    {testBit : Nat → Nat → Bool} {n : Nat} {targets parents : List Nat}
    {blocks : List (List Row)}
    (checked : BlocksChecked testBit n targets parents blocks)
    {parent neighbors : Nat} (hp : parent ∈ parents)
    (hlo : 1 ≤ neighbors) (hhi : neighbors ≤ width n) :
    ∃ row, rowFormat n targets row = true ∧
      rowReplay testBit n targets parent neighbors row = true := by
  obtain ⟨_, _, row, _, _, _, hf, hr⟩ := checked.lookupRowIndexed hp hlo hhi
  exact ⟨row, hf, hr⟩


/-- The spider with the vertex labels used by the replay. -/
def spiderGraph : SimpleGraph (Fin 6) where
  Adj u v := (u < v ∧ spiderEdge u.val v.val = true) ∨ (v < u ∧ spiderEdge v.val u.val = true)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun u h => Nat.lt_irrefl u.val (h.elim And.left And.left)⟩

namespace Reflect

-- These directions of Boolean reflection keep the bridge constructive.
private theorem and_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a
  · exact Bool.noConfusion h
  · exact ⟨rfl, h⟩

private theorem or_true {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a
  · exact Or.inr h
  · exact Or.inl rfl

private theorem all_true {p : α → Bool} {xs : List α} (h : xs.all p = true)
    {x : α} (hx : x ∈ xs) : p x = true := by
  induction hx with
  | head => exact (and_true h).1
  | tail _ _ ih => exact ih (and_true h).2

private theorem any_true {p : α → Bool} {xs : List α} (h : xs.any p = true) :
    ∃ x ∈ xs, p x = true := by
  induction xs with
  | nil => exact Bool.noConfusion h
  | cons x xs ih =>
    rcases or_true h with hx | hs
    · exact ⟨x, .head _, hx⟩
    · obtain ⟨y, hy, hp⟩ := ih hs
      exact ⟨y, .tail x hy, hp⟩

private theorem entry_mem (vertices : List Nat) (i : Nat) (hi : i < vertices.length) :
    entry vertices i ∈ vertices := by
  induction vertices generalizing i with
  | nil => exact (Nat.not_lt_zero _ hi).elim
  | cons v rest ih =>
    cases i with
    | zero => exact .head _
    | succ i => exact .tail _ (ih i (Nat.lt_of_succ_lt_succ hi))

private theorem nat_beq_self (n : Nat) : Nat.beq n n = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem entry_injective (vertices : List Nat) (h : distinctVertices vertices = true)
    {i j : Nat} (hi : i < vertices.length) (hj : j < vertices.length)
    (heq : entry vertices i = entry vertices j) : i = j := by
  induction vertices generalizing i j with
  | nil => exact (Nat.not_lt_zero _ hi).elim
  | cons v rest ih =>
    have ⟨hhead, htail⟩ := and_true h
    have hne : ∀ x ∈ rest, x ≠ v := fun x hx he => by
      subst x
      have hself : (v != v) = true := all_true hhead hx
      change (!Nat.beq v v) = true at hself
      rw [nat_beq_self v] at hself
      exact Bool.noConfusion hself
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j => exact (hne _ (entry_mem rest j (Nat.lt_of_succ_lt_succ hj)) heq.symm).elim
    | succ i =>
      cases j with
      | zero => exact (hne _ (entry_mem rest i (Nat.lt_of_succ_lt_succ hi)) heq).elim
      | succ j =>
        exact congrArg Nat.succ (ih htail (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

private theorem vertexFormat_spec {k n : Nat} {vertices : List Nat}
    (h : vertexFormat k n vertices = true) :
    vertices.length = k ∧ (∀ v ∈ vertices, v < n) ∧ distinctVertices vertices = true := by
  have ⟨hlenBound, hdistinct⟩ := and_true h
  have ⟨hlen, hbound⟩ := and_true hlenBound
  exact ⟨Nat.eq_of_beq_eq_true hlen, fun _ hv => of_decide_eq_true (all_true hbound hv),
    hdistinct⟩

/-- Embed by reading the entry at each finite index. -/
private def vertexEmbedding {k n : Nat} {vertices : List Nat}
    (h : vertexFormat k n vertices = true) : Fin k ↪ Fin n where
  toFun i := ⟨entry vertices i.val, (vertexFormat_spec h).2.1 _
    (entry_mem vertices i.val ((vertexFormat_spec h).1 ▸ i.isLt))⟩
  inj' := by
    intro i j hij
    exact Fin.ext (entry_injective vertices (vertexFormat_spec h).2.2
      ((vertexFormat_spec h).1 ▸ i.isLt) ((vertexFormat_spec h).1 ▸ j.isLt)
      (congrArg (@Fin.val n) hij))

private theorem vertexEmbedding_val {k n : Nat} {vertices : List Nat}
    (h : vertexFormat k n vertices = true) (i : Fin k) :
    (vertexEmbedding h i).val = entry vertices i.val :=
  rfl

private theorem edgeBit_symm (mask u v : Nat) :
    edgeBit Nat.testBit mask u v = edgeBit Nat.testBit mask v u := by
  rcases Nat.lt_trichotomy u v with h | rfl | h
  · unfold edgeBit
    rw [ite_eq_left h, ite_eq_right (Nat.lt_asymm h), ite_eq_left h]
  · rfl
  · unfold edgeBit
    rw [ite_eq_left h, ite_eq_right (Nat.lt_asymm h), ite_eq_left h]

private def maskGraph (n mask : Nat) : SimpleGraph (Fin n) where
  Adj u v := edgeBit Nat.testBit mask u.val v.val = true
  symm := ⟨fun u v h => (edgeBit_symm mask v.val u.val).trans h⟩
  loopless := ⟨fun u h => by
    unfold edgeBit at h
    rw [ite_eq_right (Nat.lt_irrefl u.val), ite_eq_right (Nat.lt_irrefl u.val)] at h
    exact Bool.noConfusion h⟩

private theorem spiderGraph_adj {u v : Fin 6} (huv : u < v) :
    spiderGraph.Adj u v ↔ spiderEdge u.val v.val = true :=
  ⟨fun h => h.elim And.right (fun hback => (Nat.lt_asymm huv hback.1).elim),
   fun h => Or.inl ⟨huv, h⟩⟩

private theorem mem_append {x : α} {xs ys : List α} : x ∈ xs ++ ys ↔ x ∈ xs ∨ x ∈ ys := by
  refine ⟨?_, fun h => h.elim (List.mem_append_left ys) (List.mem_append_right xs)⟩
  induction xs with
  | nil => exact Or.inr
  | cons a xs ih =>
    intro h
    cases h with
    | head => exact Or.inl (.head _)
    | tail _ h => exact (ih h).elim (fun hx => Or.inl (.tail _ hx)) Or.inr

private theorem mem_map {f : α → β} {b : β} {xs : List α} :
    b ∈ xs.map f ↔ ∃ a ∈ xs, f a = b := by
  induction xs with
  | nil =>
    constructor
    · intro h
      nomatch h
    · rintro ⟨_, h, _⟩
      nomatch h
  | cons a xs ih =>
    constructor
    · intro h
      cases h with
      | head => exact ⟨a, .head _, rfl⟩
      | tail _ h =>
        obtain ⟨x, hx, he⟩ := ih.mp h
        exact ⟨x, .tail _ hx, he⟩
    · rintro ⟨x, hx, rfl⟩
      cases hx with
      | head => exact .head _
      | tail _ hx => exact .tail _ (ih.mpr ⟨x, hx, rfl⟩)

private theorem mem_flatMap {f : α → List β} {b : β} {xs : List α} :
    b ∈ xs.flatMap f ↔ ∃ a ∈ xs, b ∈ f a := by
  induction xs with
  | nil =>
    constructor
    · intro h
      nomatch h
    · rintro ⟨_, h, _⟩
      nomatch h
  | cons a xs ih =>
    change b ∈ f a ++ xs.flatMap f ↔ _
    constructor
    · intro h
      rcases mem_append.mp h with ha | hs
      · exact ⟨a, .head _, ha⟩
      · obtain ⟨x, hx, he⟩ := ih.mp hs
        exact ⟨x, .tail _ hx, he⟩
    · rintro ⟨x, hx, he⟩
      apply mem_append.mpr
      cases hx with
      | head => exact Or.inl he
      | tail _ hx => exact Or.inr (ih.mpr ⟨x, hx, he⟩)

private theorem mem_range_loop {x : Nat} (n : Nat) (acc : List Nat) :
    x ∈ List.range.loop n acc ↔ x < n ∨ x ∈ acc := by
  induction n generalizing acc with
  | zero =>
    exact ⟨Or.inr, fun h => h.elim (fun hlt => (Nat.not_lt_zero _ hlt).elim) id⟩
  | succ n ih =>
    change x ∈ List.range.loop n (n :: acc) ↔ _
    constructor
    · intro h
      rcases (ih _).mp h with hlt | hm
      · exact Or.inl (Nat.lt_succ_of_lt hlt)
      · cases hm with
        | head => exact Or.inl (Nat.lt_succ_self _)
        | tail _ hs => exact Or.inr hs
    · intro h
      apply (ih _).mpr
      rcases h with hlt | hm
      · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt
        · exact Or.inr (.head _)
        · exact Or.inl hlt
      · exact Or.inr (.tail _ hm)

private theorem mem_range {x n : Nat} : x ∈ List.range n ↔ x < n :=
  ⟨fun h => ((mem_range_loop n []).mp h).elim id (fun h => nomatch h),
   fun h => (mem_range_loop n []).mpr (Or.inl h)⟩

private theorem mem_pairs {n u v : Nat} : (u, v) ∈ pairs n ↔ u < v ∧ v < n := by
  constructor
  · intro h
    obtain ⟨v', hv', hm⟩ := mem_flatMap.mp h
    obtain ⟨u', hu', heq⟩ := mem_map.mp hm
    cases heq
    exact ⟨mem_range.mp hu', mem_range.mp hv'⟩
  · intro h
    exact mem_flatMap.mpr ⟨v, mem_range.mpr h.2, mem_map.mpr ⟨u, mem_range.mpr h.1, rfl⟩⟩

private theorem graph_le_of_ordered {n : Nat} {G H : SimpleGraph (Fin n)}
    (h : ∀ u v, u < v → G.Adj u v → H.Adj u v) : G ≤ H := by
  intro u v huv
  rcases Nat.lt_trichotomy u.val v.val with hlt | heq | hgt
  · exact h u v hlt huv
  · exact False.elim (G.ne_of_adj huv (Fin.ext heq))
  · exact (h v u hgt huv.symm).symm

private theorem graph_strict_of_strictBits {n : Nat} {G H : SimpleGraph (Fin n)}
    {a b : Nat → Nat → Bool}
    (ha : ∀ u v : Fin n, u < v → (G.Adj u v ↔ a u.val v.val = true))
    (hb : ∀ u v : Fin n, u < v → (H.Adj u v ↔ b u.val v.val = true))
    (h : strictBits n a b = true) : G ≤ H ∧ ¬ H ≤ G := by
  have ⟨hsub, hwitness⟩ := and_true h
  constructor
  · apply graph_le_of_ordered
    intro u v huv hedge
    have hpair := mem_pairs.mpr ⟨huv, v.isLt⟩
    have himp : (!a u.val v.val || b u.val v.val) = true := all_true hsub hpair
    rw [(ha u v huv).mp hedge] at himp
    exact (hb u v huv).mpr himp
  · intro hge
    obtain ⟨⟨u, v⟩, hpair, hedges⟩ := any_true hwitness
    have ⟨huv, hv⟩ := mem_pairs.mp hpair
    let i : Fin n := ⟨u, Nat.lt_trans huv hv⟩
    let j : Fin n := ⟨v, hv⟩
    have ⟨hmissing, hpresent⟩ : (!a u v) = true ∧ b u v = true := and_true hedges
    have htrue := (ha i j huv).mp (hge ((hb i j huv).mpr hpresent))
    change a u v = true at htrue
    rw [htrue] at hmissing
    exact Bool.noConfusion hmissing

/-- Pull back adjacency along the checked embedding, as in `SimpleGraph.comap`. -/
private def inducedGraph {k n : Nat} (G : SimpleGraph (Fin n)) (e : Fin k ↪ Fin n) :
    SimpleGraph (Fin k) where
  Adj u v := G.Adj (e u) (e v)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ => G.irrefl⟩

private theorem induced_adj_along {k n mask : Nat} {vertices : List Nat}
    (h : vertexFormat k n vertices = true) (u v : Fin k) :
    (inducedGraph (maskGraph n mask) (vertexEmbedding h)).Adj u v ↔
      along (edgeBit Nat.testBit mask) vertices u.val v.val = true :=
  Iff.rfl

/-- The two strict comparisons are the unfolded graph order. -/
private theorem rejectedRow_strict {n : Nat} {targets vertices : List Nat} {parent neighbors : Nat}
    (hformat : rowFormat n targets (.rejected vertices) = true)
    (hreplay : rowReplay Nat.testBit n targets parent neighbors (.rejected vertices) = true) :
    let G := inducedGraph (maskGraph n (attach n parent neighbors)) (vertexEmbedding hformat)
    (G ≤ spiderGraph ∧ ¬ spiderGraph ≤ G) ∨ (spiderGraph ≤ G ∧ ¬ G ≤ spiderGraph) := by
  have hinduced := induced_adj_along (mask := attach n parent neighbors) hformat
  have hspider := fun (u v : Fin 6) huv => spiderGraph_adj (u := u) (v := v) huv
  rcases or_true hreplay with hbelow | habove
  · exact Or.inl (graph_strict_of_strictBits (fun u v _ => hinduced u v) hspider hbelow)
  · exact Or.inr (graph_strict_of_strictBits hspider (fun u v _ => hinduced u v) habove)

private def swapZero {n : Nat} (pivot x : Fin (n + 1)) : Fin (n + 1) :=
  if x = 0 then pivot else if x = pivot then 0 else x

private theorem swapZero_zero {n : Nat} (pivot : Fin (n + 1)) : swapZero pivot 0 = pivot :=
  ite_eq_left rfl

private theorem swapZero_pivot {n : Nat} (pivot : Fin (n + 1)) : swapZero pivot pivot = 0 := by
  unfold swapZero
  by_cases h : pivot = 0
  · exact (ite_eq_left h).trans h
  · rw [ite_eq_right h, ite_eq_left rfl]

private theorem swapZero_involutive {n : Nat} (pivot x : Fin (n + 1)) :
    swapZero pivot (swapZero pivot x) = x := by
  by_cases hzero : x = 0
  · rw [hzero, swapZero_zero, swapZero_pivot]
  by_cases hpivot : x = pivot
  · rw [hpivot, swapZero_pivot, swapZero_zero]
  have h : swapZero pivot x = x := by
    unfold swapZero
    rw [ite_eq_right hzero, ite_eq_right hpivot]
  exact (congrArg (swapZero pivot) h).trans h

private def finUnsucc {n : Nat} (x : Fin (n + 1)) (h : x ≠ 0) :
    {i : Fin n // i.succ = x} :=
  match x with
  | ⟨0, _⟩ => (h rfl).elim
  | ⟨i + 1, hi⟩ => ⟨⟨i, Nat.lt_of_succ_lt_succ hi⟩, rfl⟩

-- Fix zero by swapping its image with zero, then recurse on the successors.
private def finPreimage {n : Nat} (f : Fin n → Fin n) (hf : Function.Injective f)
    (y : Fin n) : {x : Fin n // f x = y} :=
  match n with
  | 0 => (Nat.not_lt_zero _ y.isLt).elim
  | n + 1 => by
    let swap := swapZero (f 0)
    have hswap : Function.Injective swap := fun {a b} he =>
      (swapZero_involutive (f 0) a).symm.trans
        ((congrArg swap he).trans (swapZero_involutive (f 0) b))
    let g := fun x => swap (f x)
    have hg : Function.Injective g := fun {a b} he => hf (hswap he)
    have hzero : g 0 = 0 := swapZero_pivot (f 0)
    let z := swap y
    refine if hz : z = 0 then ⟨0, hswap (hzero.trans hz.symm)⟩ else ?_
    have hne (i : Fin n) : g i.succ ≠ 0 := fun he =>
      Nat.noConfusion (congrArg (@Fin.val (n + 1)) (hg (he.trans hzero.symm)))
    let next (i : Fin n) := (finUnsucc (g i.succ) (hne i)).val
    have hnext (i : Fin n) : (next i).succ = g i.succ :=
      (finUnsucc (g i.succ) (hne i)).property
    have hnextInj : Function.Injective next := by
      intro i j he
      have hs := hg ((hnext i).symm.trans ((congrArg (@Fin.succ n) he).trans (hnext j)))
      exact Fin.ext (Nat.succ.inj (congrArg (@Fin.val (n + 1)) hs))
    let y' := finUnsucc z hz
    let x' := finPreimage next hnextInj y'.val
    refine ⟨x'.val.succ, hswap ?_⟩
    exact (hnext x'.val).symm.trans
      ((congrArg (@Fin.succ n) x'.property).trans y'.property)
termination_by n

private theorem bool_eq_of_beq {a b : Bool} (h : (a == b) = true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · rfl

/-- The retained row's vertex list gives the forward map of the isomorphism. -/
private def retainedRow_iso {n : Nat} {targets vertices : List Nat} {target parent neighbors : Nat}
    (hformat : rowFormat n targets (.retained target vertices) = true)
    (hreplay : rowReplay Nat.testBit n targets parent neighbors (.retained target vertices) = true) :
    maskGraph n (attach n parent neighbors) ≃g maskGraph n (entry targets target) := by
  let source := maskGraph n (attach n parent neighbors)
  let dest := maskGraph n (entry targets target)
  have hvertices : vertexFormat n n vertices = true := (and_true hformat).2
  let e := vertexEmbedding hvertices
  let preimage y := finPreimage e e.injective y
  have hordered (u v : Fin n) (huv : u < v) :
      (inducedGraph dest e).Adj u v ↔ source.Adj u v := by
    have he : edgeBit Nat.testBit (attach n parent neighbors) u.val v.val =
        along (edgeBit Nat.testBit (entry targets target)) vertices u.val v.val :=
      bool_eq_of_beq (all_true hreplay (mem_pairs.mpr ⟨huv, v.isLt⟩))
    change (along (edgeBit Nat.testBit (entry targets target)) vertices u.val v.val = true) ↔
       edgeBit Nat.testBit (attach n parent neighbors) u.val v.val = true
    exact ⟨fun h => he.trans h, fun h => he.symm.trans h⟩
  have hforward := graph_le_of_ordered (fun u v huv => (hordered u v huv).mp)
  have hbackward := graph_le_of_ordered (fun u v huv => (hordered u v huv).mpr)
  exact {
    toEquiv := {
      toFun := e
      invFun := fun y => (preimage y).val
      left_inv := fun x => e.injective (preimage (e x)).property
      right_inv := fun y => (preimage y).property
    }
    map_rel_iff' := by
      intro a b
      exact ⟨fun h => hforward h, fun h => hbackward h⟩
  }

private theorem retainedRow_target_mem {n target : Nat} {targets vertices : List Nat}
    (hformat : rowFormat n targets (.retained target vertices) = true) :
    entry targets target ∈ targets := by
  exact entry_mem targets target (of_decide_eq_true (and_true hformat).1)

end Reflect

/-- Every six-vertex pullback avoids strict spanning inclusion with the spider
in either direction. -/
def Exact {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ e : Fin 6 ↪ V, ¬ spiderGraph < G.comap e ∧ ¬ G.comap e < spiderGraph

private theorem Exact.comap {V W : Type*} {G : SimpleGraph V} (h : Exact G) (e : W ↪ V) :
    Exact (G.comap e) := fun f => h (f.trans e)

/-- Every connected exact graph of order `n` is isomorphic to a graph encoded
by one of the listed adjacency masks. -/
def RepCover (n : Nat) (reps : List Nat) : Prop :=
  ∀ G : SimpleGraph (Fin n), G.Connected → Exact G →
    ∃ m ∈ reps, Nonempty (G ≃g graphOfMask n m)

private noncomputable def appendLabel {n : Nat} (e : Fin n ↪ Fin (n + 1)) (w : Fin (n + 1))
    (hw : w ∉ Set.range e) : Fin (n + 1) ≃ Fin (n + 1) := by
  classical
  let f : Fin (n + 1) → Fin (n + 1) := Fin.snoc (fun i => e i) w
  have inj : Function.Injective f := by
    intro a b
    refine Fin.lastCases ?_ (fun i => ?_) a
    · refine Fin.lastCases (fun _ => rfl) (fun j h => ?_) b
      have heq : w = e j := by simpa [f] using h
      exact (hw ⟨j, heq.symm⟩).elim
    · refine Fin.lastCases (fun h => ?_) (fun j h => ?_) b
      · have heq : e i = w := by simpa [f] using h
        exact (hw ⟨i, heq⟩).elim
      · have heq : e i = e j := by simpa [f] using h
        exact congrArg Fin.castSucc (e.injective heq)
  exact Equiv.ofBijective f ⟨inj, Finite.surjective_of_injective inj⟩

private theorem appendLabel_castSucc {n : Nat}
    (e : Fin n ↪ Fin (n + 1)) (w : Fin (n + 1)) (h : w ∉ Set.range e) (i : Fin n) :
    appendLabel e w h i.castSucc = e i := by
  change Fin.snoc (α := fun _ => Fin (n + 1)) (fun j => e j) w i.castSucc = e i
  exact Fin.snoc_castSucc _ _ _

private theorem appendLabel_last {n : Nat}
    (e : Fin n ↪ Fin (n + 1)) (w : Fin (n + 1)) (h : w ∉ Set.range e) :
    appendLabel e w h (Fin.last n) = w := by
  change Fin.snoc (α := fun _ => Fin (n + 1)) (fun j => e j) w (Fin.last n) = w
  exact Fin.snoc_last _ _

private theorem graphOfMask_eq_reflect (n m : Nat) : graphOfMask n m = Reflect.maskGraph n m := by
  ext a b
  rfl

private theorem reflected_comap {k n : Nat} (G : SimpleGraph (Fin n)) (e : Fin k ↪ Fin n) :
    Reflect.inducedGraph G e = G.comap e := by
  ext a b
  rfl

/-- The single-vertex graph is represented by the empty adjacency mask. -/
theorem rep_cover_one : RepCover 1 [0] := by
  intro G _ _
  have eq : G = graphOfMask 1 0 := by
    ext a b
    have hab : a = b := Subsingleton.elim a b
    subst b
    exact ⟨fun h => (G.irrefl h).elim, fun h => ((graphOfMask 1 0).irrefl h).elim⟩
  exact ⟨0, by decide, ⟨eq ▸ RelIso.refl G.Adj⟩⟩

private theorem repCoverStep {n : Nat} {prev next : List Nat} {blocks : List (List Row)}
    (hn : 0 < n) (hprev : RepCover n prev)
    (hmasks : ∀ m ∈ prev, maskFormat n m = true)
    (checked : BlocksChecked Nat.testBit (n + 1) next prev blocks) :
    RepCover (n + 1) next := by
  classical
  intro G hG hExact
  obtain ⟨e, w, hConn, hw, _, i, hi⟩ := ConnectedInduced.exists_connected_prefix hG hn (Fintype.card_fin _)
  obtain ⟨parent, hparent, ⟨oldIso⟩⟩ := hprev (G.comap e) hConn (hExact.comap e)
  let oldVertices := oldIso.symm.toEquiv.toEmbedding.trans e
  have hw' : w ∉ Set.range oldVertices := by
    rintro ⟨j, hj⟩
    exact hw ⟨oldIso.symm j, hj⟩
  let label := appendLabel oldVertices w hw'
  let H := G.comap label
  have hHExact : Exact H := hExact.comap label.toEmbedding
  have hold : H.comap Fin.castSucc = graphOfMask n parent := by
    ext a b
    change G.Adj (label a.castSucc) (label b.castSucc) ↔ _
    rw [appendLabel_castSucc, appendLabel_castSucc]
    exact oldIso.symm.map_rel_iff
  have hlast : ∃ u : Fin n, H.Adj u.castSucc (Fin.last n) := by
    refine ⟨oldIso i, ?_⟩
    change G.Adj (label (oldIso i).castSucc) (label (Fin.last n))
    rw [appendLabel_castSucc, appendLabel_last]
    change G.Adj (e (oldIso.symm (oldIso i))) w
    simpa using hi.symm
  obtain ⟨neighbors, hbound, hgraph, hpos⟩ := exists_attach_mask H (hmasks _ hparent) hold
  obtain ⟨row, hformat, hreplay⟩ := checked.lookupRow hparent (hpos hlast) hbound
  cases row with
  | retained idx vertices =>
      refine ⟨entry next idx, Reflect.retainedRow_target_mem hformat, ⟨?_⟩⟩
      have re := Reflect.retainedRow_iso hformat hreplay
      rw [← graphOfMask_eq_reflect, ← graphOfMask_eq_reflect, ← hgraph] at re
      exact (Iso.comap label G).symm.trans re
  | rejected vertices =>
      exfalso
      have hmaskExact : Exact (Reflect.maskGraph (n + 1) (attach (n + 1) parent neighbors)) := by
        rw [← graphOfMask_eq_reflect, ← hgraph]
        exact hHExact
      have bad := Reflect.rejectedRow_strict hformat hreplay
      have good := hmaskExact (Reflect.vertexEmbedding hformat)
      dsimp only at bad
      rw [reflected_comap] at bad
      rcases bad with below | above
      · exact good.2 (lt_of_le_not_ge below.1 below.2)
      · exact good.1 (lt_of_le_not_ge above.1 above.2)

/-- A checked block for each parent extends the cover to the next order. The parents must
be valid order-`n` masks, so their bits do not overlap the appended neighbor mask. -/
theorem rep_cover_step {n : Nat} {prev next : List Nat} {codes : List (List Nat)}
    (hn : 0 < n) (hprev : RepCover n prev)
    (hmasks : prev.all (fun m => decide (m < 2 ^ (n * (n - 1) / 2))) = true)
    (h : List.Forall₂ (fun parent block => checkAttachment (n + 1) next parent block = true)
      prev codes) : RepCover (n + 1) next :=
  repCoverStep hn hprev (fun m hm => List.all_eq_true.mp hmasks m hm)
    (blocksChecked_of_checkAttachment h)

private theorem pathEdge_eq_true_iff_adj {i j : Fin 4} (hij : i.val < j.val) :
    pathEdge i.val j.val = true ↔ (SimpleGraph.pathGraph 4).Adj i j := by
  rw [SimpleGraph.pathGraph_adj]
  constructor
  · exact fun h => Or.inl (Nat.eq_of_beq_eq_true h)
  · rintro (h | h)
    · simp [pathEdge, h]
    · exact (Nat.lt_asymm hij (h ▸ Nat.lt_succ_self j.val)).elim

private theorem exists_comap_le_pathGraph_of_replay {mask : Nat} {vertices : List Nat}
    (h : checkPath mask vertices = true) :
    ∃ e : Fin 4 ↪ Fin 6, (graphOfMask 6 mask).comap e ≤ SimpleGraph.pathGraph 4 := by
  obtain ⟨hformat, hsub⟩ := Bool.and_eq_true_iff.mp h
  let e := Reflect.vertexEmbedding hformat
  let G := (graphOfMask 6 mask).comap e
  have ordered (i j : Fin 4) (hij : i.val < j.val) (hAdj : G.Adj i j) :
      (SimpleGraph.pathGraph 4).Adj i j := by
    have hpair := (Reflect.mem_pairs).2 ⟨hij, j.isLt⟩
    have hBit : along (edgeBit Nat.testBit mask) vertices i.val j.val = true := hAdj
    have hCheck : (!(along (edgeBit Nat.testBit mask) vertices i.val j.val) ||
        pathEdge i.val j.val) = true := List.all_eq_true.mp hsub _ hpair
    rw [hBit] at hCheck
    exact (pathEdge_eq_true_iff_adj hij).mp hCheck
  exact ⟨e, Reflect.graph_le_of_ordered ordered⟩

/-- If each representative of an order-six cover has a checked path witness, every
connected exact graph of order six has an induced four-vertex graph below the path. -/
theorem exists_comap_le_pathGraph_of_cover {reps : List Nat} {paths : List (List Nat)}
    (cover : RepCover 6 reps) (hlen : reps.length = paths.length)
    (hpaths : (reps.zip paths).all (fun (mask, vertices) => checkPath mask vertices) = true)
    (H : SimpleGraph (Fin 6)) (hconn : H.Connected) (hExact : Exact H) :
    ∃ e : Fin 4 ↪ Fin 6, H.comap e ≤ SimpleGraph.pathGraph 4 := by
  obtain ⟨mask, hm, ⟨iso⟩⟩ := cover H hconn hExact
  have hFst : (reps.zip paths).map Prod.fst = reps := List.map_fst_zip hlen.le
  rw [← hFst] at hm
  obtain ⟨⟨m, vertices⟩, hmem, rfl⟩ := List.mem_map.mp hm
  obtain ⟨e, he⟩ := exists_comap_le_pathGraph_of_replay (List.all_eq_true.mp hpaths _ hmem)
  refine ⟨e.trans iso.symm.toEquiv.toEmbedding, ?_⟩
  intro i j hij
  apply he
  exact iso.symm.map_rel_iff.mp hij

end D5.S3.Combinatorics.Graph.SpiderExactness.AttachmentReplay
