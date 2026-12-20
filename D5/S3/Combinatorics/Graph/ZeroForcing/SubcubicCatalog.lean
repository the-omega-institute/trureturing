/- GID: D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog
   mirror-E: none(waiver:kernel-replayed-certificate)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Acyclic]
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicMinimum.small_component_bound; instance=D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog.catalog
   digest: Checked vertex augmentations certify a connected subcubic graph catalog. -/
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.BitIndices
import Mathlib.Tactic
import D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicCertificates.SmallCatalog
import D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicCertificates.PackedCatalogSevenThroughNine
import D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicCertificates.PackedCatalogTen
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Sublists
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Augmentation certificates for connected subcubic graphs -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicCatalog

open Finset SimpleGraph

open private order2 order3 order4 order5 order6 rows1 rows2 rows3 rows4 rows5
  from D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicCertificates.SmallCatalog

private def index (x y : ℕ) : ℕ :=
  let high := max x y
  high * (high - 1) / 2 + min x y

/-- A bit code in lower-triangular edge order. -/
def decode (n code : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ code.testBit (index x y) = true
  symm := by
    refine ⟨fun {x y} h => ?_⟩
    exact ⟨h.1.symm, by simpa only [index, max_comm (y : ℕ) x, min_comm (y : ℕ) x] using h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n code : ℕ) : DecidableRel (decode n code).Adj := fun x y => by
  exact inferInstanceAs (Decidable (x ≠ y ∧ code.testBit (index x y) = true))

private def extend {n : ℕ} (G : SimpleGraph (Fin n)) (N : Finset (Fin n)) :
    SimpleGraph (Option (Fin n)) where
  Adj
    | none, none => False
    | none, some y => y ∈ N
    | some x, none => x ∈ N
    | some x, some y => G.Adj x y
  symm := by
    constructor
    rintro (_ | x) (_ | y) <;> intro h <;> first | exact h | exact G.adj_symm h
  loopless := by constructor; rintro (_ | v) <;> exact (by first | exact id | exact G.irrefl)

private instance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (N : Finset (Fin n)) :
    DecidableRel (extend G N).Adj
  | none, none => isFalse id
  | none, some y => inferInstanceAs (Decidable (y ∈ N))
  | some x, none => inferInstanceAs (Decidable (x ∈ N))
  | some x, some y => inferInstanceAs (Decidable (G.Adj x y))

private def allowed {n : ℕ} (code : ℕ) (N : Finset (Fin n)) : Prop :=
  N.Nonempty ∧ N.card ≤ 3 ∧ ∀ v ∈ N, ((decode n code).neighborFinset v).card < 3

private instance {n : ℕ} (code : ℕ) (N : Finset (Fin n)) : Decidable (allowed code N) := by
  unfold allowed
  infer_instance

/-- One row of augmentation certificates, with a child code and a packed permutation. -/
def Certificates (n : ℕ) := Finset (Fin n) → ℕ × ℕ

private def permutation {n : ℕ} (code : ℕ) (v : Option (Fin n)) : Fin (n + 1) :=
  let i := v.elim n Fin.val
  Fin.ofNat (n + 1) (code / (n + 1) ^ i % (n + 1))

private def checksIso {n : ℕ} (p c perm : ℕ) (N : Finset (Fin n)) : Prop :=
  let f : Option (Fin n) → Fin (n + 1) := permutation perm
  (∀ x y, f x = f y → x = y) ∧
    ∀ x y, (decode (n + 1) c).Adj (f x) (f y) ↔ (extend (decode n p) N).Adj x y

private instance {n : ℕ} (p c perm : ℕ) (N : Finset (Fin n)) :
    Decidable (checksIso p c perm N) := by
  unfold checksIso
  infer_instance

private theorem checkedIso {n : ℕ} {p c perm : ℕ} {N : Finset (Fin n)}
    (h : checksIso p c perm N) :
    Nonempty (extend (decode n p) N ≃g decode (n + 1) c) := by
  have hb := (Fintype.bijective_iff_injective_and_card (permutation (n := n) perm)).2
    ⟨h.1, by simp⟩
  exact ⟨⟨Equiv.ofBijective (permutation perm) hb, fun {_ _} => h.2 _ _⟩⟩

private def candidates (n : ℕ) : Finset (Finset (Fin n)) :=
  univ.powersetCard 1 ∪ univ.powersetCard 2 ∪ univ.powersetCard 3

/-- Check every nonempty neighborhood of size at most three that keeps the degrees subcubic. -/
def checkRow {n : ℕ} (children : List ℕ) (p : ℕ) (row : Certificates n) : Bool :=
  decide (∀ N ∈ candidates n, allowed p N →
    (row N).1 ∈ children ∧ checksIso p (row N).1 (row N).2 N)

/-- Each connected subcubic graph at the given order has an isomorphic representative. -/
def Covers (n : ℕ) (codes : List ℕ) : Prop :=
  ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected →
    (∀ v, (G.neighborFinset v).card ≤ 3) → ∃ p ∈ codes, Nonempty (G ≃g decode n p)

private theorem remove {n : ℕ} (G : SimpleGraph (Fin (n + 1))) (v : Fin (n + 1)) :
    (G.comap v.succAbove).Connected ↔ (G.induce {v}ᶜ).Connected := by
  let e : Fin n ≃ ↥({v}ᶜ : Set (Fin (n + 1))) := finSuccAboveEquiv v
  let ei : G.comap v.succAbove ≃g G.induce {v}ᶜ :=
    ⟨e, fun {_ _} => Iff.rfl⟩
  exact ei.connected_iff

private theorem candidate_of_allowed {n p : ℕ} {N : Finset (Fin n)}
    (h : allowed p N) : N ∈ candidates n := by
  simp only [candidates, mem_union, mem_powersetCard, subset_univ, true_and]
  have := card_pos.mpr h.1
  have := h.2.1
  omega

private theorem covers_succ_of_iso {n : ℕ} (hn : 0 < n) {parents children : List ℕ}
    (hprev : Covers n parents)
    (hrows : ∀ p ∈ parents, ∀ N : Finset (Fin n), allowed p N →
      ∃ c ∈ children, Nonempty (extend (decode n p) N ≃g decode (n + 1) c)) :
    Covers (n + 1) children := by
  intro G _ hG hdegree
  have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨v, hv⟩ := hG.exists_connected_induce_compl_singleton_of_finite_nontrivial
  let S := G.comap v.succAbove
  let _ : DecidableRel S.Adj := fun x y => by dsimp [S]; infer_instance
  have hmap (x : Fin n) :
      (S.neighborFinset x).map v.succAboveEmb =
        (G.neighborFinset (v.succAbove x)).erase v := by
    ext y
    simp only [mem_map, mem_erase, mem_neighborFinset]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨v.succAbove_ne z, hz⟩
    · rintro ⟨hy, ha⟩
      let z := (finSuccAboveEquiv v).symm ⟨y, hy⟩
      have hz : v.succAbove z = y := congrArg Subtype.val
        ((finSuccAboveEquiv v).apply_symm_apply ⟨y, hy⟩)
      exact ⟨z, by change G.Adj (v.succAbove x) (v.succAbove z); rwa [hz], hz⟩
  have hcard (x : Fin n) : (S.neighborFinset x).card =
      ((G.neighborFinset (v.succAbove x)).erase v).card := by rw [← hmap, card_map]
  obtain ⟨p, hp, ⟨e⟩⟩ := hprev S ((remove G v).2 hv) fun x => by
    rw [hcard]
    exact (card_le_card (erase_subset _ _)).trans (hdegree _)
  let N : Finset (Fin n) := univ.filter fun x => G.Adj v (v.succAbove (e.symm x))
  have hnmap : N.map ((e.symm.toEquiv.toEmbedding).trans v.succAboveEmb) = G.neighborFinset v := by
    ext y
    simp only [N, mem_map, mem_filter, mem_univ, true_and, mem_neighborFinset]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hy
      let z := (finSuccAboveEquiv v).symm ⟨y, hy.symm.ne⟩
      have hz : v.succAbove z = y := congrArg Subtype.val
        ((finSuccAboveEquiv v).apply_symm_apply ⟨y, hy.symm.ne⟩)
      refine ⟨e z, ?_, ?_⟩
      · simpa [Function.Embedding.trans, hz] using hy
      · simp [Function.Embedding.trans, hz]
  have hNcard : N.card = (G.neighborFinset v).card := by rw [← hnmap, card_map]
  have hNnonempty : N.Nonempty := by
    rw [← card_pos, hNcard, card_pos]
    obtain ⟨w, hw⟩ := hG.preconnected.exists_adj_of_nontrivial v
    exact ⟨w, (mem_neighborFinset _ _ _).mpr hw⟩
  have hallowed : allowed p N := by
    refine ⟨hNnonempty, hNcard ▸ hdegree v, fun x hx => ?_⟩
    have he : (S.neighborFinset (e.symm x)).map e.toEquiv.toEmbedding =
        (decode n p).neighborFinset x := by
      ext y
      simp only [mem_map, mem_neighborFinset]
      constructor
      · rintro ⟨z, hz, rfl⟩
        simpa using (e.map_rel_iff).2 hz
      · intro ha
        exact ⟨e.symm y, (e.symm.map_rel_iff).2 ha, e.apply_symm_apply y⟩
    have hxv : v ∈ G.neighborFinset (v.succAbove (e.symm x)) :=
      (mem_neighborFinset _ _ _).mpr (mem_filter.mp hx).2.symm
    rw [← he, card_map, hcard, card_erase_of_mem hxv]
    have := hdegree (v.succAbove (e.symm x))
    omega
  obtain ⟨c, hc, ⟨ei⟩⟩ := hrows p hp N hallowed
  let ef : G ≃g extend (decode n p) N :=
    { toEquiv := (finSuccEquiv' v).trans (e.toEquiv.optionCongr)
      map_rel_iff' := by
        intro a b
        refine Fin.succAboveCases v ?_ (fun x => ?_) a
        · refine Fin.succAboveCases v ?_ (fun y => ?_) b
          · simp [extend]
          · simp [extend, N]
        · refine Fin.succAboveCases v ?_ (fun y => ?_) b
          · simp [extend, N, adj_comm]
          · simp [extend, e.map_rel_iff, S] }
  exact ⟨c, hc, ⟨ef.trans ei⟩⟩

/-- Checked augmentation rows extend coverage by one vertex. -/
theorem covers_succ {n : ℕ} (hn : 0 < n) {parents children : List ℕ}
    (hprev : Covers n parents)
    (hrows : ∀ p ∈ parents, ∃ row : Certificates n, checkRow children p row = true) :
    Covers (n + 1) children := by
  apply covers_succ_of_iso hn hprev
  intro p hp N hN
  obtain ⟨row, hrow⟩ := hrows p hp
  unfold checkRow at hrow
  have hc := (of_decide_eq_true hrow) N (candidate_of_allowed hN) hN
  exact ⟨(row N).1, hc.1, checkedIso hc.2⟩

/-- The singleton is the starting row for connected graphs. -/
theorem covers_one : Covers 1 [0] := by
  intro G _ _ _
  exact ⟨0, by simp, ⟨⟨Equiv.refl _, by intro x y; fin_cases x; fin_cases y; simp [decode]⟩⟩⟩

private def neighborhoodCode {n : ℕ} (s : Finset (Fin n)) : ℕ :=
  s.fold (· ||| ·) 0 fun x => 2 ^ x.val

private def rowOf {n : ℕ} (data : List (ℕ × ℕ × ℕ)) : Certificates n := fun s =>
  match data.find? (fun e => e.1 == neighborhoodCode s) with
  | some (_, c, p) => (c, p)
  | none => (0, 0)

private def checkLevel {n : ℕ} (children : List ℕ)
    (rows : List (ℕ × List (ℕ × ℕ × ℕ))) : Bool :=
  rows.all fun (p, r) => checkRow (n := n) children p (rowOf r)

private theorem extendLevel {n : ℕ} {parents children : List ℕ}
    {rows : List (ℕ × List (ℕ × ℕ × ℕ))} (hn : 0 < n)
    (hP : Covers n parents) (hparents : rows.map Prod.fst = parents)
    (hr : checkLevel (n := n) children rows = true) : Covers (n + 1) children := by
  apply covers_succ hn hP
  intro p hp
  obtain ⟨⟨q, r⟩, hmem, heq⟩ := List.mem_map.mp (hparents ▸ hp : p ∈ rows.map Prod.fst)
  change q = p at heq
  subst q
  exact ⟨rowOf r, List.all_eq_true.mp hr (p, r) hmem⟩

private theorem covers2 : Covers 2 order2 :=
  extendLevel (rows := rows1) (by decide) covers_one rfl (by decide +kernel)

private theorem covers3 : Covers 3 order3 :=
  extendLevel (rows := rows2) (by decide) covers2 rfl (by decide +kernel)

private theorem covers4 : Covers 4 order4 :=
  extendLevel (rows := rows3) (by decide) covers3 rfl (by decide +kernel)

private theorem covers5 : Covers 5 order5 :=
  extendLevel (rows := rows4) (by decide) covers4 rfl (by decide +kernel)

private theorem covers6 : Covers 6 order6 :=
  extendLevel (rows := rows5) (by decide) covers5 rfl (by decide +kernel)

#print axioms covers_one
#print axioms covers_succ

private def edgeBit (p u v : ℕ) : Bool :=
  (u != v) && p.testBit (index u v)

private theorem edgeBit_iff {n p : ℕ} (u v : Fin n) :
    edgeBit p u v = true ↔ (decode n p).Adj u v := by
  simp [edgeBit, decode, Fin.ext_iff]

private def eligible (n p : ℕ) : List (Fin n) :=
  (List.finRange n).filter fun u =>
    ((List.finRange n).filter fun (v : Fin n) => edgeBit p u v).length < 3

private theorem mem_eligible {n p : ℕ} (u : Fin n) :
    u ∈ eligible n p ↔ ((decode n p).neighborFinset u).card < 3 := by
  have h : ((List.finRange n).filter fun (v : Fin n) => edgeBit p u v).toFinset =
      (decode n p).neighborFinset u := by
    ext v
    simp [edgeBit_iff]
  rw [← h, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  simp [eligible]

private def candidateLists (n p : ℕ) : List (List (Fin n)) :=
  let l := eligible n p
  l.sublistsLen 1 ++ l.sublistsLen 2 ++ l.sublistsLen 3

private theorem exists_candidate_list {n p : ℕ} {N : Finset (Fin n)}
    (h : allowed p N) :
    ∃ s ∈ candidateLists n p, s.toFinset = N := by
  let s := (eligible n p).filter fun u => u ∈ N
  have hs : s.toFinset = N := by
    ext u
    simp only [s, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hu => ⟨(mem_eligible u).2 (h.2.2 _ hu), hu⟩⟩
  have hlength : s.length = N.card := by
    have hsnd : s.Nodup := ((List.nodup_finRange _).filter _).filter _
    rw [← hs, List.toFinset_card_of_nodup hsnd]
  refine ⟨s, ?_, hs⟩
  rw [candidateLists]
  have hsub : List.Sublist s (eligible n p) := List.filter_sublist
  simp only [List.mem_append, List.mem_sublistsLen, hsub, true_and, hlength]
  have := card_pos.mpr h.1
  have := h.2.1
  omega

private def maskOf {n : ℕ} : List (Fin n) → ℕ
  | [] => 0
  | u :: us => 2 ^ u.val ||| maskOf us

private theorem testBit_maskOf {n : ℕ} (s : List (Fin n)) (u : Fin n) :
    (maskOf s).testBit u = true ↔ u ∈ s := by
  induction s with
  | nil => simp [maskOf]
  | cons v vs ih =>
    simp only [maskOf, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
      ih, List.mem_cons, Fin.val_inj]
    exact or_congr eq_comm Iff.rfl

private def augmentedBit (n p mask u v : ℕ) : Bool :=
  if u = n then (v != n) && mask.testBit v
  else if v = n then mask.testBit u else edgeBit p u v

private def vertexIndex {n : ℕ} (v : Option (Fin n)) : Fin (n + 1) :=
  v.elim (Fin.last n) Fin.castSucc

private theorem vertexIndex_injective {n : ℕ} :
    Function.Injective (vertexIndex (n := n)) := by
  intro u v h
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some v => exact (Nat.ne_of_lt v.isLt (congrArg Fin.val h).symm).elim
  | some u =>
    cases v with
    | none => exact (Nat.ne_of_lt u.isLt (congrArg Fin.val h)).elim
    | some v => exact congrArg some (Fin.ext (congrArg (fun i : Fin (n + 1) => i.val) h))

private theorem augmentedBit_iff {n p : ℕ} (s : List (Fin n)) (u v : Option (Fin n)) :
    augmentedBit n p (maskOf s) (vertexIndex u) (vertexIndex v) = true ↔
      (extend (decode n p) s.toFinset).Adj u v := by
  have hlt (a : Fin n) : a.val ≠ n := Nat.ne_of_lt a.isLt
  cases u <;> cases v <;> simp [vertexIndex, augmentedBit, extend, testBit_maskOf, edgeBit_iff, hlt]

namespace TriangularEdgeIndex

private def row (v : ℕ) : ℕ := v * (v - 1) / 2

private theorem row_step (v : ℕ) : row (v + 1) = row v + v :=
  Nat.triangle_succ v

private theorem row_mono : Monotone row :=
  monotone_nat_of_le_succ (fun v => by rw [row_step]; omega)

private def key (u v : ℕ) : ℕ := row (max u v) + min u v

private theorem ordered {u v : ℕ} (h : u < v) : key u v = row v + u := by
  simp [key, max_eq_right h.le, min_eq_left h.le]

private theorem ordered_injective {u v a b : ℕ} (hu : u < v) (ha : a < b)
    (h : key u v = key a b) : u = a ∧ v = b := by
  rw [ordered hu, ordered ha] at h
  have below {first second left right : ℕ} (hf : first < second) (hr : second < right) :
      row second + first < row right + left := by
    have hm := row_mono (show second + 1 ≤ right by omega)
    rw [row_step] at hm
    omega
  have hv : v = b := by
    rcases lt_trichotomy v b with hl | he | hr
    · have hlt : row v + u < row b + a := below hu hl
      omega
    · exact he
    · have hlt : row b + a < row v + u := below ha hr
      omega
  subst b
  exact ⟨by omega, rfl⟩

private theorem commute (u v : ℕ) : key u v = key v u := by
  simp [key, max_comm, min_comm]


end TriangularEdgeIndex

namespace SparseEdgeMask

private def encode : List ℕ → ℕ
  | [] => 0
  | i :: rest => (2 ^ i) ||| encode rest

private theorem testBit_encode (edges : List ℕ) (i : ℕ) :
    (encode edges).testBit i = true ↔ i ∈ edges := by
  induction edges with
  | nil => simp [encode]
  | cons edge rest ih =>
    simp only [encode, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
      ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

end SparseEdgeMask

namespace EdgeMaskPermutation

open TriangularEdgeIndex

private theorem key_injective_up_to_swap {u v x y : ℕ} (huv : u ≠ v) (hxy : x ≠ y)
    (h : key u v = key x y) : (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  rcases lt_or_gt_of_ne huv with h₁ | h₁ <;> rcases lt_or_gt_of_ne hxy with h₂ | h₂
  · exact Or.inl (ordered_injective h₁ h₂ h)
  · exact Or.inr (ordered_injective h₁ h₂ (h.trans (commute x y)))
  · obtain ⟨hvy, hux⟩ := ordered_injective h₁ h₂ ((commute v u).trans h)
    exact Or.inr ⟨hux, hvy⟩
  · obtain ⟨hvy, hux⟩ := ordered_injective h₁ h₂ ((commute v u).trans (h.trans (commute x y)))
    exact Or.inl ⟨hux, hvy⟩

private def orderedPairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun v => (List.range v).map fun u => (u, v)

private theorem mem_orderedPairs {n u v : ℕ} :
    (u, v) ∈ orderedPairs n ↔ u < v ∧ v < n := by
  simp only [orderedPairs, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨last, hlast, first, hfirst, hpair⟩
    cases hpair
    exact ⟨hfirst, hlast⟩
  · rintro ⟨huv, hvn⟩
    exact ⟨v, hvn, u, huv, rfl⟩

private def encodedImage (n : ℕ) (source : ℕ → ℕ → Bool) (image : ℕ → ℕ) : ℕ :=
  SparseEdgeMask.encode (((orderedPairs n).filter fun (u, v) => source u v).map
    fun (u, v) => key (image u) (image v))

private theorem sound {n mask : ℕ} {source : ℕ → ℕ → Bool} {image : ℕ → ℕ}
    (hsymm : ∀ u v, source u v = source v u)
    (hinj : ∀ {u v}, u < n → v < n → image u = image v → u = v)
    (valid : encodedImage n source image = mask)
    {u v : ℕ} (hu : u < n) (hv : v < n) (huv : u ≠ v) :
    mask.testBit (key (image u) (image v)) = true ↔ source u v = true := by
  have hpair : image u ≠ image v := fun h => huv (hinj hu hv h)
  unfold encodedImage at valid
  rw [← valid, SparseEdgeMask.testBit_encode, List.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, hmem, hkey⟩
    obtain ⟨hp, hs⟩ := List.mem_filter.mp hmem
    obtain ⟨hab, hb⟩ := mem_orderedPairs.mp hp
    have ha := hab.trans hb
    have hpair' : image a ≠ image b := fun h => hab.ne (hinj ha hb h)
    rcases key_injective_up_to_swap hpair' hpair hkey with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · obtain rfl := hinj ha hu h₁
      obtain rfl := hinj hb hv h₂
      exact hs
    · obtain rfl := hinj ha hv h₁
      obtain rfl := hinj hb hu h₂
      exact (hsymm b a).trans hs
  · intro hs
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · exact ⟨(u, v), List.mem_filter.mpr ⟨mem_orderedPairs.mpr ⟨hlt, hv⟩, hs⟩, rfl⟩
    · have hrev : source v u = true := (hsymm v u).trans hs
      exact ⟨(v, u), List.mem_filter.mpr ⟨mem_orderedPairs.mpr ⟨hgt, hu⟩, hrev⟩,
        commute _ _⟩


end EdgeMaskPermutation

private def permDigit (m code i : ℕ) : ℕ :=
  code / m ^ i % m

private def vertexAt {n : ℕ} (i : ℕ) : Option (Fin n) :=
  if h : i < n then some ⟨i, h⟩ else none

private theorem vertexIndex_at {n i : ℕ} (hi : i < n + 1) :
    (vertexIndex (vertexAt (n := n) i)).val = i := by
  by_cases h : i < n
  · simp [vertexAt, h, vertexIndex]
  · have he : i = n := by omega
    simp [vertexAt, vertexIndex, he]

private theorem perm_value {n perm : ℕ} (u : Option (Fin n)) :
    (permutation perm u).val = permDigit (n + 1) perm (vertexIndex u) := by
  cases u <;> simp [vertexIndex, permutation, permDigit, Fin.ofNat]

private def checkPermutation {n : ℕ} (p c perm : ℕ) (s : List (Fin n)) : Bool :=
  let f := permutation (n := n) perm
  decide (∀ u v : Option (Fin n), f u = f v → u = v) &&
    (EdgeMaskPermutation.encodedImage (n + 1) (augmentedBit n p (maskOf s))
      (permDigit (n + 1) perm) == c)

private theorem checkedPermutation {n p c perm : ℕ} {s : List (Fin n)}
    (h : checkPermutation p c perm s = true) : checksIso p c perm s.toFinset := by
  simp only [checkPermutation, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hinj, hmask⟩ := h
  have hsymm (a b : ℕ) : augmentedBit n p (maskOf s) a b =
      augmentedBit n p (maskOf s) b a := by
    by_cases ha : a = n
    · subst a
      by_cases hb : b = n
      · subst b
        rfl
      · simp [augmentedBit, hb]
    · by_cases hb : b = n
      · subst b
        simp [augmentedBit, ha]
      · simp only [augmentedBit, ha, hb, ite_false]
        by_cases hab : a = b
        · subst b
          rfl
        · have he : index a b = index b a := TriangularEdgeIndex.commute a b
          have hab' : (a != b) = true := (show (a != b) = true ↔ a ≠ b from bne_iff_ne).2 hab
          have hba' : (b != a) = true := (show (b != a) = true ↔ b ≠ a from bne_iff_ne).2 (fun h => hab h.symm)
          simp only [edgeBit, he, hab', hba']
  have hdigits {a b : ℕ} (ha : a < n + 1) (hb : b < n + 1)
      (he : permDigit (n + 1) perm a = permDigit (n + 1) perm b) : a = b := by
    have hp : permutation perm (vertexAt (n := n) a) = permutation perm (vertexAt (n := n) b) := by
      apply Fin.ext
      simpa only [perm_value, vertexIndex_at ha, vertexIndex_at hb] using he
    have eq := congrArg (fun w : Option (Fin n) => (vertexIndex w).val) (hinj _ _ hp)
    simpa only [vertexIndex_at ha, vertexIndex_at hb] using eq
  refine ⟨fun _ _ => hinj _ _, ?_⟩
  intro u v
  by_cases huv : u = v
  · subst v
    simp
  have hvIndex : (vertexIndex u).val ≠ (vertexIndex v).val :=
    fun he => huv (vertexIndex_injective (Fin.ext he))
  have hbit := EdgeMaskPermutation.sound hsymm hdigits hmask
    (vertexIndex u).isLt (vertexIndex v).isLt hvIndex
  have hne : (permutation perm u).val ≠ (permutation perm v).val :=
    fun he => huv (hinj _ _ (Fin.ext he))
  rw [← edgeBit_iff, ← augmentedBit_iff]
  have hd : ((permutation perm u).val != (permutation perm v).val) = true :=
    (show ((permutation perm u).val != (permutation perm v).val) = true ↔
      (permutation perm u).val ≠ (permutation perm v).val from bne_iff_ne).2 hne
  simp only [edgeBit, hd, Bool.true_and]
  change c.testBit (TriangularEdgeIndex.key (permutation perm u).val (permutation perm v).val) = true ↔ _
  rw [perm_value, perm_value]
  exact hbit

/-- Extract the digit at a given index from a packed list of fixed-width words. -/
private def word (width data i : ℕ) : ℕ :=
  data / 2 ^ (width * i) % 2 ^ width

private structure PackedCatalog where
  size : ℕ
  width : ℕ
  data : ℕ

private def PackedCatalog.at (c : PackedCatalog) (i : ℕ) : ℕ :=
  word c.width c.data i

private def PackedCatalog.codes (c : PackedCatalog) : List ℕ :=
  (List.range c.size).map c.at

private def checkPackedRow {n : ℕ} (children : PackedCatalog) (indexWidth : ℕ)
    (p data : ℕ) : Bool :=
  let width := indexWidth + Nat.log2 ((n + 1) ^ (n + 1)) + 1
  (candidateLists n p).zipIdx.all fun (s, j) =>
    let entry := word width data j
    let i := entry % 2 ^ indexWidth
    (i < children.size) && checkPermutation p (children.at i) (entry / 2 ^ indexWidth) s

private theorem checkedPackedRow {n : ℕ} {children : PackedCatalog} {indexWidth p data : ℕ}
    (h : checkPackedRow (n := n) children indexWidth p data = true)
    {N : Finset (Fin n)} (hN : allowed p N) :
    ∃ c ∈ children.codes, Nonempty (extend (decode n p) N ≃g decode (n + 1) c) := by
  obtain ⟨s, hs, rfl⟩ := exists_candidate_list hN
  obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hs
  have hmem : (s, j) ∈ (candidateLists n p).zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨hj, hget⟩)
  have hcheck := List.all_eq_true.mp h _ hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  exact ⟨_, List.mem_map.mpr ⟨_, List.mem_range.mpr hcheck.1, rfl⟩,
    checkedIso (checkedPermutation hcheck.2)⟩

private def checkBatch (n : ℕ) (children : PackedCatalog) (indexWidth : ℕ)
    (rows : List (ℕ × ℕ)) : Bool :=
  rows.all fun (p, data) => checkPackedRow (n := n) children indexWidth p data

private theorem extendPackedLevel {n : ℕ} {parents : List ℕ}
    {children : PackedCatalog} {indexWidth : ℕ} {rows : List (ℕ × ℕ)}
    (hn : 0 < n) (hP : Covers n parents) (hparents : rows.map Prod.fst = parents)
    (hr : checkBatch n children indexWidth rows = true) : Covers (n + 1) children.codes := by
  apply covers_succ_of_iso hn hP
  intro p hp N hN
  obtain ⟨⟨q, data⟩, hmem, heq⟩ := List.mem_map.mp (hparents ▸ hp : p ∈ rows.map Prod.fst)
  change q = p at heq
  subst q
  exact checkedPackedRow (List.all_eq_true.mp hr _ hmem) hN

private theorem checkBatch_append {n : ℕ} {children : PackedCatalog} {indexWidth : ℕ}
    {xs ys : List (ℕ × ℕ)}
    (hx : checkBatch n children indexWidth xs = true)
    (hy : checkBatch n children indexWidth ys = true) :
    checkBatch n children indexWidth (xs ++ ys) = true := by
  simpa only [checkBatch, List.all_append, Bool.and_eq_true] using ⟨hx, hy⟩

-- Each closed kernel reduction checks at most eight parent rows.

section
set_option maxRecDepth 4096
set_option exponentiation.threshold 100000

open private masks7 rows7 rows7Batch0 rows7Batch1 rows7Batch2 rows7Batch3
  from D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicCertificates.PackedCatalogSevenThroughNine

private def packed7 : PackedCatalog := ⟨64, 21, masks7⟩

private theorem rows7Batch0_checked :
    checkBatch 6 packed7 6 rows7Batch0 = true := by decide +kernel
private theorem rows7Batch1_checked :
    checkBatch 6 packed7 6 rows7Batch1 = true := by decide +kernel
private theorem rows7Batch2_checked :
    checkBatch 6 packed7 6 rows7Batch2 = true := by decide +kernel
private theorem rows7Batch3_checked :
    checkBatch 6 packed7 6 rows7Batch3 = true := by decide +kernel

private theorem covers7 : Covers 7 packed7.codes := by
  apply extendPackedLevel (rows := rows7) (indexWidth := 6) (by decide) covers6 rfl
  unfold rows7
  apply checkBatch_append rows7Batch0_checked
  apply checkBatch_append rows7Batch1_checked
  apply checkBatch_append rows7Batch2_checked
  exact rows7Batch3_checked

open private masks8 rows8 rows8Batch0 rows8Batch1 rows8Batch2 rows8Batch3 rows8Batch4 rows8Batch5
   rows8Batch6 rows8Batch7
  from D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicCertificates.PackedCatalogSevenThroughNine

private def packed8 : PackedCatalog := ⟨194, 28, masks8⟩

private theorem rows8Batch0_checked :
    checkBatch 7 packed8 8 rows8Batch0 = true := by decide +kernel
private theorem rows8Batch1_checked :
    checkBatch 7 packed8 8 rows8Batch1 = true := by decide +kernel
private theorem rows8Batch2_checked :
    checkBatch 7 packed8 8 rows8Batch2 = true := by decide +kernel
private theorem rows8Batch3_checked :
    checkBatch 7 packed8 8 rows8Batch3 = true := by decide +kernel
private theorem rows8Batch4_checked :
    checkBatch 7 packed8 8 rows8Batch4 = true := by decide +kernel
private theorem rows8Batch5_checked :
    checkBatch 7 packed8 8 rows8Batch5 = true := by decide +kernel
private theorem rows8Batch6_checked :
    checkBatch 7 packed8 8 rows8Batch6 = true := by decide +kernel
private theorem rows8Batch7_checked :
    checkBatch 7 packed8 8 rows8Batch7 = true := by decide +kernel

private theorem covers8 : Covers 8 packed8.codes := by
  apply extendPackedLevel (rows := rows8) (indexWidth := 8) (by decide) covers7 rfl
  unfold rows8
  apply checkBatch_append rows8Batch0_checked
  apply checkBatch_append rows8Batch1_checked
  apply checkBatch_append rows8Batch2_checked
  apply checkBatch_append rows8Batch3_checked
  apply checkBatch_append rows8Batch4_checked
  apply checkBatch_append rows8Batch5_checked
  apply checkBatch_append rows8Batch6_checked
  exact rows8Batch7_checked

open private masks9 rows9 rows9Batch0 rows9Batch1 rows9Batch2 rows9Batch3 rows9Batch4 rows9Batch5
   rows9Batch6 rows9Batch7 rows9Batch8 rows9Batch9 rows9Batch10 rows9Batch11 rows9Batch12
   rows9Batch13 rows9Batch14 rows9Batch15 rows9Batch16 rows9Batch17 rows9Batch18 rows9Batch19
   rows9Batch20 rows9Batch21 rows9Batch22 rows9Batch23 rows9Batch24
  from D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicCertificates.PackedCatalogSevenThroughNine

private def packed9 : PackedCatalog := ⟨531, 36, masks9⟩

private theorem rows9Batch0_checked :
    checkBatch 8 packed9 10 rows9Batch0 = true := by decide +kernel
private theorem rows9Batch1_checked :
    checkBatch 8 packed9 10 rows9Batch1 = true := by decide +kernel
private theorem rows9Batch2_checked :
    checkBatch 8 packed9 10 rows9Batch2 = true := by decide +kernel
private theorem rows9Batch3_checked :
    checkBatch 8 packed9 10 rows9Batch3 = true := by decide +kernel
private theorem rows9Batch4_checked :
    checkBatch 8 packed9 10 rows9Batch4 = true := by decide +kernel
private theorem rows9Batch5_checked :
    checkBatch 8 packed9 10 rows9Batch5 = true := by decide +kernel
private theorem rows9Batch6_checked :
    checkBatch 8 packed9 10 rows9Batch6 = true := by decide +kernel
private theorem rows9Batch7_checked :
    checkBatch 8 packed9 10 rows9Batch7 = true := by decide +kernel
private theorem rows9Batch8_checked :
    checkBatch 8 packed9 10 rows9Batch8 = true := by decide +kernel
private theorem rows9Batch9_checked :
    checkBatch 8 packed9 10 rows9Batch9 = true := by decide +kernel
private theorem rows9Batch10_checked :
    checkBatch 8 packed9 10 rows9Batch10 = true := by decide +kernel
private theorem rows9Batch11_checked :
    checkBatch 8 packed9 10 rows9Batch11 = true := by decide +kernel
private theorem rows9Batch12_checked :
    checkBatch 8 packed9 10 rows9Batch12 = true := by decide +kernel
private theorem rows9Batch13_checked :
    checkBatch 8 packed9 10 rows9Batch13 = true := by decide +kernel
private theorem rows9Batch14_checked :
    checkBatch 8 packed9 10 rows9Batch14 = true := by decide +kernel
private theorem rows9Batch15_checked :
    checkBatch 8 packed9 10 rows9Batch15 = true := by decide +kernel
private theorem rows9Batch16_checked :
    checkBatch 8 packed9 10 rows9Batch16 = true := by decide +kernel
private theorem rows9Batch17_checked :
    checkBatch 8 packed9 10 rows9Batch17 = true := by decide +kernel
private theorem rows9Batch18_checked :
    checkBatch 8 packed9 10 rows9Batch18 = true := by decide +kernel
private theorem rows9Batch19_checked :
    checkBatch 8 packed9 10 rows9Batch19 = true := by decide +kernel
private theorem rows9Batch20_checked :
    checkBatch 8 packed9 10 rows9Batch20 = true := by decide +kernel
private theorem rows9Batch21_checked :
    checkBatch 8 packed9 10 rows9Batch21 = true := by decide +kernel
private theorem rows9Batch22_checked :
    checkBatch 8 packed9 10 rows9Batch22 = true := by decide +kernel
private theorem rows9Batch23_checked :
    checkBatch 8 packed9 10 rows9Batch23 = true := by decide +kernel
private theorem rows9Batch24_checked :
    checkBatch 8 packed9 10 rows9Batch24 = true := by decide +kernel

private theorem covers9 : Covers 9 packed9.codes := by
  apply extendPackedLevel (rows := rows9) (indexWidth := 10) (by decide) covers8 rfl
  unfold rows9
  apply checkBatch_append rows9Batch0_checked
  apply checkBatch_append rows9Batch1_checked
  apply checkBatch_append rows9Batch2_checked
  apply checkBatch_append rows9Batch3_checked
  apply checkBatch_append rows9Batch4_checked
  apply checkBatch_append rows9Batch5_checked
  apply checkBatch_append rows9Batch6_checked
  apply checkBatch_append rows9Batch7_checked
  apply checkBatch_append rows9Batch8_checked
  apply checkBatch_append rows9Batch9_checked
  apply checkBatch_append rows9Batch10_checked
  apply checkBatch_append rows9Batch11_checked
  apply checkBatch_append rows9Batch12_checked
  apply checkBatch_append rows9Batch13_checked
  apply checkBatch_append rows9Batch14_checked
  apply checkBatch_append rows9Batch15_checked
  apply checkBatch_append rows9Batch16_checked
  apply checkBatch_append rows9Batch17_checked
  apply checkBatch_append rows9Batch18_checked
  apply checkBatch_append rows9Batch19_checked
  apply checkBatch_append rows9Batch20_checked
  apply checkBatch_append rows9Batch21_checked
  apply checkBatch_append rows9Batch22_checked
  apply checkBatch_append rows9Batch23_checked
  exact rows9Batch24_checked

open private masks10 rows10 rows10Batch0 rows10Batch1 rows10Batch2 rows10Batch3 rows10Batch4
   rows10Batch5 rows10Batch6 rows10Batch7 rows10Batch8 rows10Batch9 rows10Batch10 rows10Batch11
   rows10Batch12 rows10Batch13 rows10Batch14 rows10Batch15 rows10Batch16 rows10Batch17
   rows10Batch18 rows10Batch19 rows10Batch20 rows10Batch21 rows10Batch22 rows10Batch23
   rows10Batch24 rows10Batch25 rows10Batch26 rows10Batch27 rows10Batch28 rows10Batch29
   rows10Batch30 rows10Batch31 rows10Batch32 rows10Batch33 rows10Batch34 rows10Batch35
   rows10Batch36 rows10Batch37 rows10Batch38 rows10Batch39 rows10Batch40 rows10Batch41
   rows10Batch42 rows10Batch43 rows10Batch44 rows10Batch45 rows10Batch46 rows10Batch47
   rows10Batch48 rows10Batch49 rows10Batch50 rows10Batch51 rows10Batch52 rows10Batch53
   rows10Batch54 rows10Batch55 rows10Batch56 rows10Batch57 rows10Batch58 rows10Batch59
   rows10Batch60 rows10Batch61 rows10Batch62 rows10Batch63 rows10Batch64 rows10Batch65
   rows10Batch66
  from D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicCertificates.PackedCatalogTen

private def packed10 : PackedCatalog := ⟨1733, 45, masks10⟩

private theorem rows10Batch0_checked :
    checkBatch 9 packed10 11 rows10Batch0 = true := by decide +kernel
private theorem rows10Batch1_checked :
    checkBatch 9 packed10 11 rows10Batch1 = true := by decide +kernel
private theorem rows10Batch2_checked :
    checkBatch 9 packed10 11 rows10Batch2 = true := by decide +kernel
private theorem rows10Batch3_checked :
    checkBatch 9 packed10 11 rows10Batch3 = true := by decide +kernel
private theorem rows10Batch4_checked :
    checkBatch 9 packed10 11 rows10Batch4 = true := by decide +kernel
private theorem rows10Batch5_checked :
    checkBatch 9 packed10 11 rows10Batch5 = true := by decide +kernel
private theorem rows10Batch6_checked :
    checkBatch 9 packed10 11 rows10Batch6 = true := by decide +kernel
private theorem rows10Batch7_checked :
    checkBatch 9 packed10 11 rows10Batch7 = true := by decide +kernel
private theorem rows10Batch8_checked :
    checkBatch 9 packed10 11 rows10Batch8 = true := by decide +kernel
private theorem rows10Batch9_checked :
    checkBatch 9 packed10 11 rows10Batch9 = true := by decide +kernel
private theorem rows10Batch10_checked :
    checkBatch 9 packed10 11 rows10Batch10 = true := by decide +kernel
private theorem rows10Batch11_checked :
    checkBatch 9 packed10 11 rows10Batch11 = true := by decide +kernel
private theorem rows10Batch12_checked :
    checkBatch 9 packed10 11 rows10Batch12 = true := by decide +kernel
private theorem rows10Batch13_checked :
    checkBatch 9 packed10 11 rows10Batch13 = true := by decide +kernel
private theorem rows10Batch14_checked :
    checkBatch 9 packed10 11 rows10Batch14 = true := by decide +kernel
private theorem rows10Batch15_checked :
    checkBatch 9 packed10 11 rows10Batch15 = true := by decide +kernel
private theorem rows10Batch16_checked :
    checkBatch 9 packed10 11 rows10Batch16 = true := by decide +kernel
private theorem rows10Batch17_checked :
    checkBatch 9 packed10 11 rows10Batch17 = true := by decide +kernel
private theorem rows10Batch18_checked :
    checkBatch 9 packed10 11 rows10Batch18 = true := by decide +kernel
private theorem rows10Batch19_checked :
    checkBatch 9 packed10 11 rows10Batch19 = true := by decide +kernel
private theorem rows10Batch20_checked :
    checkBatch 9 packed10 11 rows10Batch20 = true := by decide +kernel
private theorem rows10Batch21_checked :
    checkBatch 9 packed10 11 rows10Batch21 = true := by decide +kernel
private theorem rows10Batch22_checked :
    checkBatch 9 packed10 11 rows10Batch22 = true := by decide +kernel
private theorem rows10Batch23_checked :
    checkBatch 9 packed10 11 rows10Batch23 = true := by decide +kernel
private theorem rows10Batch24_checked :
    checkBatch 9 packed10 11 rows10Batch24 = true := by decide +kernel
private theorem rows10Batch25_checked :
    checkBatch 9 packed10 11 rows10Batch25 = true := by decide +kernel
private theorem rows10Batch26_checked :
    checkBatch 9 packed10 11 rows10Batch26 = true := by decide +kernel
private theorem rows10Batch27_checked :
    checkBatch 9 packed10 11 rows10Batch27 = true := by decide +kernel
private theorem rows10Batch28_checked :
    checkBatch 9 packed10 11 rows10Batch28 = true := by decide +kernel
private theorem rows10Batch29_checked :
    checkBatch 9 packed10 11 rows10Batch29 = true := by decide +kernel
private theorem rows10Batch30_checked :
    checkBatch 9 packed10 11 rows10Batch30 = true := by decide +kernel
private theorem rows10Batch31_checked :
    checkBatch 9 packed10 11 rows10Batch31 = true := by decide +kernel
private theorem rows10Batch32_checked :
    checkBatch 9 packed10 11 rows10Batch32 = true := by decide +kernel
private theorem rows10Batch33_checked :
    checkBatch 9 packed10 11 rows10Batch33 = true := by decide +kernel
private theorem rows10Batch34_checked :
    checkBatch 9 packed10 11 rows10Batch34 = true := by decide +kernel
private theorem rows10Batch35_checked :
    checkBatch 9 packed10 11 rows10Batch35 = true := by decide +kernel
private theorem rows10Batch36_checked :
    checkBatch 9 packed10 11 rows10Batch36 = true := by decide +kernel
private theorem rows10Batch37_checked :
    checkBatch 9 packed10 11 rows10Batch37 = true := by decide +kernel
private theorem rows10Batch38_checked :
    checkBatch 9 packed10 11 rows10Batch38 = true := by decide +kernel
private theorem rows10Batch39_checked :
    checkBatch 9 packed10 11 rows10Batch39 = true := by decide +kernel
private theorem rows10Batch40_checked :
    checkBatch 9 packed10 11 rows10Batch40 = true := by decide +kernel
private theorem rows10Batch41_checked :
    checkBatch 9 packed10 11 rows10Batch41 = true := by decide +kernel
private theorem rows10Batch42_checked :
    checkBatch 9 packed10 11 rows10Batch42 = true := by decide +kernel
private theorem rows10Batch43_checked :
    checkBatch 9 packed10 11 rows10Batch43 = true := by decide +kernel
private theorem rows10Batch44_checked :
    checkBatch 9 packed10 11 rows10Batch44 = true := by decide +kernel
private theorem rows10Batch45_checked :
    checkBatch 9 packed10 11 rows10Batch45 = true := by decide +kernel
private theorem rows10Batch46_checked :
    checkBatch 9 packed10 11 rows10Batch46 = true := by decide +kernel
private theorem rows10Batch47_checked :
    checkBatch 9 packed10 11 rows10Batch47 = true := by decide +kernel
private theorem rows10Batch48_checked :
    checkBatch 9 packed10 11 rows10Batch48 = true := by decide +kernel
private theorem rows10Batch49_checked :
    checkBatch 9 packed10 11 rows10Batch49 = true := by decide +kernel
private theorem rows10Batch50_checked :
    checkBatch 9 packed10 11 rows10Batch50 = true := by decide +kernel
private theorem rows10Batch51_checked :
    checkBatch 9 packed10 11 rows10Batch51 = true := by decide +kernel
private theorem rows10Batch52_checked :
    checkBatch 9 packed10 11 rows10Batch52 = true := by decide +kernel
private theorem rows10Batch53_checked :
    checkBatch 9 packed10 11 rows10Batch53 = true := by decide +kernel
private theorem rows10Batch54_checked :
    checkBatch 9 packed10 11 rows10Batch54 = true := by decide +kernel
private theorem rows10Batch55_checked :
    checkBatch 9 packed10 11 rows10Batch55 = true := by decide +kernel
private theorem rows10Batch56_checked :
    checkBatch 9 packed10 11 rows10Batch56 = true := by decide +kernel
private theorem rows10Batch57_checked :
    checkBatch 9 packed10 11 rows10Batch57 = true := by decide +kernel
private theorem rows10Batch58_checked :
    checkBatch 9 packed10 11 rows10Batch58 = true := by decide +kernel
private theorem rows10Batch59_checked :
    checkBatch 9 packed10 11 rows10Batch59 = true := by decide +kernel
private theorem rows10Batch60_checked :
    checkBatch 9 packed10 11 rows10Batch60 = true := by decide +kernel
private theorem rows10Batch61_checked :
    checkBatch 9 packed10 11 rows10Batch61 = true := by decide +kernel
private theorem rows10Batch62_checked :
    checkBatch 9 packed10 11 rows10Batch62 = true := by decide +kernel
private theorem rows10Batch63_checked :
    checkBatch 9 packed10 11 rows10Batch63 = true := by decide +kernel
private theorem rows10Batch64_checked :
    checkBatch 9 packed10 11 rows10Batch64 = true := by decide +kernel
private theorem rows10Batch65_checked :
    checkBatch 9 packed10 11 rows10Batch65 = true := by decide +kernel
private theorem rows10Batch66_checked :
    checkBatch 9 packed10 11 rows10Batch66 = true := by decide +kernel

private theorem covers10 : Covers 10 packed10.codes := by
  apply extendPackedLevel (rows := rows10) (indexWidth := 11) (by decide) covers9 rfl
  unfold rows10
  apply checkBatch_append rows10Batch0_checked
  apply checkBatch_append rows10Batch1_checked
  apply checkBatch_append rows10Batch2_checked
  apply checkBatch_append rows10Batch3_checked
  apply checkBatch_append rows10Batch4_checked
  apply checkBatch_append rows10Batch5_checked
  apply checkBatch_append rows10Batch6_checked
  apply checkBatch_append rows10Batch7_checked
  apply checkBatch_append rows10Batch8_checked
  apply checkBatch_append rows10Batch9_checked
  apply checkBatch_append rows10Batch10_checked
  apply checkBatch_append rows10Batch11_checked
  apply checkBatch_append rows10Batch12_checked
  apply checkBatch_append rows10Batch13_checked
  apply checkBatch_append rows10Batch14_checked
  apply checkBatch_append rows10Batch15_checked
  apply checkBatch_append rows10Batch16_checked
  apply checkBatch_append rows10Batch17_checked
  apply checkBatch_append rows10Batch18_checked
  apply checkBatch_append rows10Batch19_checked
  apply checkBatch_append rows10Batch20_checked
  apply checkBatch_append rows10Batch21_checked
  apply checkBatch_append rows10Batch22_checked
  apply checkBatch_append rows10Batch23_checked
  apply checkBatch_append rows10Batch24_checked
  apply checkBatch_append rows10Batch25_checked
  apply checkBatch_append rows10Batch26_checked
  apply checkBatch_append rows10Batch27_checked
  apply checkBatch_append rows10Batch28_checked
  apply checkBatch_append rows10Batch29_checked
  apply checkBatch_append rows10Batch30_checked
  apply checkBatch_append rows10Batch31_checked
  apply checkBatch_append rows10Batch32_checked
  apply checkBatch_append rows10Batch33_checked
  apply checkBatch_append rows10Batch34_checked
  apply checkBatch_append rows10Batch35_checked
  apply checkBatch_append rows10Batch36_checked
  apply checkBatch_append rows10Batch37_checked
  apply checkBatch_append rows10Batch38_checked
  apply checkBatch_append rows10Batch39_checked
  apply checkBatch_append rows10Batch40_checked
  apply checkBatch_append rows10Batch41_checked
  apply checkBatch_append rows10Batch42_checked
  apply checkBatch_append rows10Batch43_checked
  apply checkBatch_append rows10Batch44_checked
  apply checkBatch_append rows10Batch45_checked
  apply checkBatch_append rows10Batch46_checked
  apply checkBatch_append rows10Batch47_checked
  apply checkBatch_append rows10Batch48_checked
  apply checkBatch_append rows10Batch49_checked
  apply checkBatch_append rows10Batch50_checked
  apply checkBatch_append rows10Batch51_checked
  apply checkBatch_append rows10Batch52_checked
  apply checkBatch_append rows10Batch53_checked
  apply checkBatch_append rows10Batch54_checked
  apply checkBatch_append rows10Batch55_checked
  apply checkBatch_append rows10Batch56_checked
  apply checkBatch_append rows10Batch57_checked
  apply checkBatch_append rows10Batch58_checked
  apply checkBatch_append rows10Batch59_checked
  apply checkBatch_append rows10Batch60_checked
  apply checkBatch_append rows10Batch61_checked
  apply checkBatch_append rows10Batch62_checked
  apply checkBatch_append rows10Batch63_checked
  apply checkBatch_append rows10Batch64_checked
  apply checkBatch_append rows10Batch65_checked
  exact rows10Batch66_checked

end

/-- The checked connected subcubic catalog at orders one through ten. -/
def catalog : ℕ → List ℕ
  | 1 => [0]
  | 2 => order2
  | 3 => order3
  | 4 => order4
  | 5 => order5
  | 6 => order6
  | 7 => packed7.codes
  | 8 => packed8.codes
  | 9 => packed9.codes
  | 10 => packed10.codes
  | _ => []

/-- Every connected subcubic graph of order one through ten has a catalog representative. -/
theorem covers_through_ten (n : ℕ) (h₁ : 1 ≤ n) (h₁₀ : n ≤ 10) :
    Covers n (catalog n) := by
  have hn : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨
      n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact covers_one
  · exact covers2
  · exact covers3
  · exact covers4
  · exact covers5
  · exact covers6
  · exact covers7
  · exact covers8
  · exact covers9
  · exact covers10

#print axioms covers_through_ten

end D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicCatalog
