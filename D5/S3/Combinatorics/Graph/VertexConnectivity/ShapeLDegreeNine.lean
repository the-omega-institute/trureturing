/- GID: D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeNine
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeNine
   mirror-E: none(waiver:no-computational-evidence)
   anchors: [mathlib/module/Mathlib.Combinatorics.Enumerative.DoubleCounting]
   utility: none
   digest: The minimum vertex connectivity at degree nine in shape L equals five. -/

import D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeEight

/-!
# Vertex connectivity at degree nine in shape (L)

A hypothetical four-cut yields an atom with four labels and one missing neighbor
of a different label at each vertex. Counting edges with an endpoint that selects
the other endpoint's label contradicts internal edge transitivity.
Three copies of the line graph of `K₆`, attached to five hubs by the cyclic
one-factorization, attain the bound.

[Bašić and Potočnik, §6](https://arxiv.org/html/2612.18646v1#S6.p2.1).
[Issue #44560](https://github.com/the-omega-institute/trureturing/issues/44560).
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.VertexConnectivity

open Finset SimpleGraph
open D5.S3.Combinatorics.Graph.MutualVisibility (vertexConnectivity)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {U A : Finset V} [DecidableRel G.Adj]

private theorem atom_label_obstruction (hL : ShapeL G U) (hA : IsAtom G A)
    (hsub : A ⊆ U) (hsize : A.card = 12)
    (hboundary : ∀ z ∈ boundary G A, z ∉ U)
    (ht : ∀ z ∈ boundary G A, (A.bipartiteBelow G.Adj z).card = 3)
    (hr : ∀ v ∈ A, ((univ \ U).bipartiteAbove G.Adj v).card = 1)
    (hdegree : ∀ v ∈ A, (A.bipartiteAbove G.Adj v).card = 8) : False := by
  classical
  let label (v : V) := if hv : v ∈ A then (card_eq_one.mp (hr v hv)).choose else v
  have hlabel {v : V} (hv : v ∈ A) (z : V) :
      z = label v ↔ z ∉ U ∧ G.Adj v z := by
    have he : (univ \ U).bipartiteAbove G.Adj v = {label v} := by
      simpa only [label, dite_eq_left hv] using (card_eq_one.mp (hr v hv)).choose_spec
    have h := (mem_bipartiteAbove G.Adj (b := z) (t := univ \ U) (a := v))
    simpa only [he, mem_singleton, mem_sdiff, mem_univ, true_and] using h
  have hlabel_boundary {v : V} (hv : v ∈ A) : label v ∈ boundary G A := by
    obtain ⟨hU, hadj⟩ := (hlabel hv _).mp rfl
    exact mem_boundary.mpr ⟨fun h => hU (hsub h), v, hv, hadj⟩
  have hlabel_map (f : G ≃g G) {v : V} (hv : v ∈ A) (hfv : f v ∈ A) :
      label (f v) = f (label v) := by
    obtain ⟨hU, hadj⟩ := (hlabel hv _).mp rfl
    exact ((hlabel hfv _).mpr
      ⟨fun h => hU ((hL.preserves f _).mp h), f.map_adj_iff.mpr hadj⟩).symm
  let fiber (z : V) := A.filter (fun v => label v = z)
  have hfiber {z : V} (hz : z ∈ boundary G A) : (fiber z).card = 3 := by
    have hzU := hboundary z hz
    have he : fiber z = A.bipartiteBelow G.Adj z := by
      ext v
      simp only [fiber, mem_filter, mem_bipartiteBelow]
      exact and_congr_right fun hv => by
        rw [eq_comm, hlabel hv, and_iff_right hzU]
    rw [he, ht z hz]
  obtain ⟨x, hx⟩ := hA.1.1
  have hcross {v : V} (hv : v ∈ A) :
      ∃ w ∈ A, G.Adj v w ∧ label w ≠ label v := by
    by_contra! h
    have hle := card_le_card (show A.bipartiteAbove G.Adj v ⊆ fiber (label v) by
      intro w hw
      obtain ⟨hwA, hvw⟩ := (mem_bipartiteAbove G.Adj).mp hw
      exact mem_filter.mpr ⟨hwA, h w hwA hvw⟩)
    rw [hdegree v hv, hfiber (hlabel_boundary hv)] at hle
    omega
  obtain ⟨y, hy, hxy, hxyLabel⟩ := hcross hx
  have hne {v w : V} (hv : v ∈ A) (hw : w ∈ A) (hvw : G.Adj v w) :
      label w ≠ label v := by
    obtain ⟨f, h | h⟩ := hL.internal_trans (hsub hx) (hsub hy) (hsub hv) (hsub hw) hxy hvw
    · have h₁ := hlabel_map f hx (h.1.symm ▸ hv)
      have h₂ := hlabel_map f hy (h.2.symm ▸ hw)
      rw [h.1] at h₁
      rw [h.2] at h₂
      rw [h₁, h₂]
      exact fun he => hxyLabel (f.injective he)
    · have h₁ := hlabel_map f hx (h.1.symm ▸ hw)
      have h₂ := hlabel_map f hy (h.2.symm ▸ hv)
      rw [h.1] at h₁
      rw [h.2] at h₂
      rw [h₁, h₂]
      exact fun he => hxyLabel (f.injective he.symm)
  let missing (v : V) := (A \ fiber (label v)) \ (A.bipartiteAbove G.Adj v)
  have hmissing (v w : V) : w ∈ missing v ↔
      w ∈ A ∧ label w ≠ label v ∧ ¬ G.Adj v w := by
    simp only [missing, fiber, mem_sdiff, mem_filter, mem_bipartiteAbove]
    tauto
  have hmissing_one {v : V} (hv : v ∈ A) : (missing v).card = 1 := by
    have hNsub : A.bipartiteAbove G.Adj v ⊆ A \ fiber (label v) := by
      intro w hw
      obtain ⟨hwA, hvw⟩ := (mem_bipartiteAbove G.Adj).mp hw
      exact mem_sdiff.mpr ⟨hwA, fun h => hne hv hwA hvw (mem_filter.mp h).2⟩
    change ((A \ fiber (label v)) \ (A.bipartiteAbove G.Adj v)).card = 1
    rw [card_sdiff_of_subset hNsub, hdegree v hv,
      card_sdiff_of_subset (filter_subset _ _), hsize, hfiber (hlabel_boundary hv)]
  let R (v w : V) := G.Adj v w ∧ ∃ z ∈ missing v, label z = label w
  have hRcard {v : V} (hv : v ∈ A) : (A.bipartiteAbove R v).card = 2 := by
    obtain ⟨z, hz⟩ := card_eq_one.mp (hmissing_one hv)
    have hzM : z ∈ missing v := hz.symm ▸ mem_singleton_self z
    obtain ⟨hzA, hzLabel, hzAdj⟩ := (hmissing v z).mp hzM
    have he : A.bipartiteAbove R v = (fiber (label z)).erase z := by
      ext w
      simp only [R, mem_bipartiteAbove, hz, mem_singleton, exists_eq_left, fiber,
        mem_erase, mem_filter]
      constructor
      · rintro ⟨hw, hadj, hl⟩
        exact ⟨fun hwz => hzAdj (hwz ▸ hadj), hw, hl.symm⟩
      · rintro ⟨hwz, hw, hl⟩
        refine ⟨hw, ?_, hl.symm⟩
        by_contra hadj
        have hwM := (hmissing v w).mpr ⟨hw, hl.trans_ne hzLabel, hadj⟩
        rw [hz, mem_singleton] at hwM
        exact hwz hwM
    have hzf : z ∈ fiber (label z) := mem_filter.mpr ⟨hzA, rfl⟩
    rw [he, card_erase_of_mem hzf, hfiber (hlabel_boundary hzA)]
  have hRmap (f : G ≃g G) {v w : V} (hv : v ∈ A) (hw : w ∈ A)
      (hfv : f v ∈ A) (hfw : f w ∈ A) (h : R v w) : R (f v) (f w) := by
    obtain ⟨hadj, z, hz, he⟩ := h
    obtain ⟨hzA, hne, hn⟩ := (hmissing v z).mp hz
    have hfz := (atom_mem_iff_of_maps_vertex hA f hv hfv z).mpr hzA
    refine ⟨f.map_adj_iff.mpr hadj, f z, (hmissing _ _).mpr ⟨hfz, ?_, ?_⟩, ?_⟩
    · rw [hlabel_map f hzA hfz, hlabel_map f hv hfv]
      exact fun h => hne (f.injective h)
    · exact fun h => hn (f.map_adj_iff.mp h)
    · rw [hlabel_map f hzA hfz, hlabel_map f hw hfw, he]
  obtain ⟨w, hw⟩ : (A.bipartiteAbove R x).Nonempty := card_pos.mp (by rw [hRcard hx]; decide)
  obtain ⟨hwA, hxw⟩ := (mem_bipartiteAbove R).mp hw
  have hcover {v w : V} (hv : v ∈ A) (hw : w ∈ A) (hvw : G.Adj v w) :
      R v w ∨ R w v := by
    obtain ⟨f, ⟨hf₁, hf₂⟩ | ⟨hf₁, hf₂⟩⟩ :=
      hL.internal_trans (hsub hx) (hsub hwA) (hsub hv) (hsub hw) hxw.1 hvw
    · have himage := hRmap f hx hwA (hf₁.symm ▸ hv) (hf₂.symm ▸ hw) hxw
      exact Or.inl (by simpa only [hf₁, hf₂] using himage)
    · have himage := hRmap f hx hwA (hf₁.symm ▸ hw) (hf₂.symm ▸ hv) hxw
      exact Or.inr (by simpa only [hf₁, hf₂] using himage)
  have hIncoming {v : V} (hv : v ∈ A) : 6 ≤ (A.bipartiteBelow R v).card := by
    have hle := (card_le_card (show A.bipartiteAbove G.Adj v ⊆
        A.bipartiteAbove R v ∪ A.bipartiteBelow R v by
      intro w hw
      obtain ⟨hwA, hvw⟩ := (mem_bipartiteAbove G.Adj).mp hw
      rcases hcover hv hwA hvw with h | h
      · exact mem_union_left _ (mem_bipartiteAbove R |>.mpr ⟨hwA, h⟩)
      · exact mem_union_right _ (mem_bipartiteBelow R |>.mpr ⟨hwA, h⟩))).trans
        (card_union_le _ _)
    rw [hdegree v hv, hRcard hv] at hle
    omega
  have hsum := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := A) R
  rw [sum_const_nat (fun _ hv => hRcard hv), hsize] at hsum
  have hle : (∑ _v ∈ A, (6 : ℕ)) ≤ ∑ v ∈ A, (A.bipartiteBelow R v).card :=
    sum_le_sum fun _ hv => hIncoming hv
  rw [sum_const_nat (fun _ _ => rfl), hsize, ← hsum] at hle
  omega

/-- Every finite connected nine-regular graph of shape (L) has vertex connectivity at least five. -/
theorem five_le_vertexConnectivity_of_degree_nine
    (hconn : G.Connected) (hreg : ∀ v, G.degree v = 9) (hL : ShapeL G U) :
    5 ≤ vertexConnectivity G := by
  have hmin : 3 ≤ Nat.minFac 9 := by
    have hprime : Nat.Prime (Nat.minFac 9) := Nat.minFac_prime (by decide)
    have hne : Nat.minFac 9 ≠ 2 := fun h => (by decide : ¬ 2 ∣ 9)
      ((Nat.minFac_eq_two_iff 9).mp h)
    have := hprime.two_le
    omega
  have hfour := (Nat.succ_le_succ hmin).trans
    (minFac_add_one_le_vertexConnectivity (d := 9) (by decide) (by decide) hconn hreg hL)
  by_contra! hfail
  have hκ : vertexConnectivity G = 4 := by omega
  have hlt : vertexConnectivity G < 9 := by omega
  obtain ⟨A, hA⟩ := exists_atom_of_vertexConnectivity_lt_degree hreg hconn.nonempty hlt
  obtain ⟨a, ha⟩ := hA.1.1
  have hsize := degree_le_card_erase_add_boundary (G := G) ha
  rw [hreg, hA.1.2.2, hκ] at hsize
  obtain ⟨r, t, k, hr, hk, hd, hcount, hsub, hboundary, ht, hr_const⟩ :=
    atom_crossing_counts hL hconn hreg (by omega) hlt hA (by omega)
  rw [hκ] at hcount
  have ht_le : t ≤ 4 := by have := Nat.mul_le_mul_right t hk; omega
  have hk_le : k ≤ 9 := by
    have ht_pos : 1 ≤ t := by by_contra! h; interval_cases t; simp at hd
    have := Nat.mul_le_mul_left k ht_pos
    omega
  have ht_eq : t = 3 := by
    have hmul := Nat.le_mul_of_pos_right A.card hr
    interval_cases t <;> simp_all only [Nat.mul_zero, Nat.mul_one] <;> omega
  have hr_eq : r = 1 := by
    by_contra! h
    have := Nat.mul_le_mul_left A.card (show 2 ≤ r by omega)
    rw [Nat.mul_comm A.card 2] at this
    have hdegree_size :=
      (card_le_card (neighborFinset_subset_erase_union_crossing hboundary ha)).trans
        (card_union_le _ _)
    rw [card_neighborFinset_eq_degree, hreg, card_erase_of_mem ha, hr_const a ha] at hdegree_size
    have hr_le : r ≤ 2 := by
      by_contra! hn
      have := Nat.mul_le_mul_left A.card hn
      rw [Nat.mul_comm A.card 3] at this
      omega
    omega
  have ha_eq : A.card = 12 := by simpa [hr_eq, ht_eq] using hcount
  exact atom_label_obstruction hL hA hsub ha_eq hboundary (fun z hz => (ht z hz).trans ht_eq)
    (fun v hv => (hr_const v hv).trans hr_eq)
    (fun v hv => by simpa [hr_eq] using
      atom_internal_degree_of_crossing hreg hsub hboundary hr_const v hv)

section Witness

private abbrev Point := Option (Fin 5)
private abbrev Pair := Fin 5 × Fin 3

/-- The label is the first coordinate. The three pairs at that label form a one-factor. -/
private def endpoints (p : Pair) : Finset Point :=
  match p.2 with
  | 0 => {none, some p.1}
  | 1 => {some (p.1 - 1), some (p.1 + 1)}
  | _ => {some (p.1 - 2), some (p.1 + 2)}

private def lineAdj (p q : Pair) : Prop :=
  p ≠ q ∧ (endpoints p ∩ endpoints q).Nonempty

private instance : DecidableRel lineAdj := fun p q => by
  unfold lineAdj
  infer_instance

private abbrev DegreeNineVertex := (Fin 3 × Pair) ⊕ Fin 5

private def witnessAdj : DegreeNineVertex → DegreeNineVertex → Prop
  | .inl (i, p), .inl (j, q) => i = j ∧ lineAdj p q
  | .inl (_, p), .inr a => p.1 = a
  | .inr a, .inl (_, p) => p.1 = a
  | .inr _, .inr _ => False

private def degreeNineGraph : SimpleGraph DegreeNineVertex where
  Adj := witnessAdj
  symm := by
    constructor
    rintro (⟨i, p⟩ | a) (⟨j, q⟩ | b)
    · rintro ⟨hij, hpq, h⟩
      refine ⟨hij.symm, hpq.symm, ?_⟩
      change (endpoints q ∩ endpoints p).Nonempty
      rw [inter_comm]
      exact h
    · exact id
    · exact id
    · exact id
  loopless := by
    constructor
    rintro (⟨i, p⟩ | a)
    · exact fun h => h.2.1 rfl
    · exact id

private instance degreeNineDecidableAdj : DecidableRel degreeNineGraph.Adj := by
  rintro (⟨i, p⟩ | a) (⟨j, q⟩ | b) <;> unfold SimpleGraph.Adj degreeNineGraph witnessAdj <;>
    infer_instance

private def lineVertices : Finset DegreeNineVertex := univ.disjSum ∅
private def hubs : Finset DegreeNineVertex := Finset.disjSum ∅ univ

@[simp] private theorem mem_lineVertices (v : DegreeNineVertex) :
    v ∈ lineVertices ↔ ∃ x : Fin 3 × Pair, v = .inl x := by
  cases v <;> simp [lineVertices]

/-- Every pair of distinct points occurs, and every indexed pair has two distinct points. -/
private theorem endpoints_cover :
    (∀ x y : Point, x ≠ y → ∃ p : Pair, endpoints p = {x, y}) ∧
      (∀ p : Pair, (endpoints p).card = 2) := by
  decide

private theorem endpoints_injective : Function.Injective endpoints := by
  change ∀ p q : Pair, endpoints p = endpoints q → p = q
  decide

/-- The first generator translates the finite points. The second cycles
`some 2`, `some 3`, `some 4`, and `none`, fixing `some 0` and `some 1`. -/
private def pointStep (g : Bool) : Point → Point :=
  if g then
    fun x => match x with
      | none => some 2
      | some 2 => some 3
      | some 3 => some 4
      | some 4 => none
      | some a => some a
  else Option.map (fun a => a + 1)

private def pairStep (g : Bool) (p : Pair) : Pair :=
  if g then
    match p.1 with
    | 0 => (1, if p.2 = 0 then 1 else if p.2 = 1 then 0 else 2)
    | 1 => (4, 2 - p.2)
    | 2 => (0, 2 - p.2)
    | 3 => (3, if p.2 = 0 then 1 else if p.2 = 1 then 0 else 2)
    | _ => (2, if p.2 = 0 then 0 else if p.2 = 1 then 2 else 1)
  else (p.1 + 1, p.2)

private def labelStep (g : Bool) (a : Fin 5) : Fin 5 := (pairStep g (a, 0)).1

private theorem pairStep_endpoints :
    ∀ (g : Bool) (p : Pair), endpoints (pairStep g p) = (endpoints p).image (pointStep g) := by
  decide

private theorem pairStep_label : ∀ (g : Bool) (p : Pair), (pairStep g p).1 = labelStep g p.1 := by
  decide

private theorem pointStep_injective (g : Bool) : Function.Injective (pointStep g) := by
  revert g
  change ∀ (g : Bool) (x y : Point), pointStep g x = pointStep g y → x = y
  decide

private theorem labelStep_injective (g : Bool) : Function.Injective (labelStep g) := by
  revert g
  change ∀ (g : Bool) (a b : Fin 5), labelStep g a = labelStep g b → a = b
  decide

private theorem pairStep_injective (g : Bool) : Function.Injective (pairStep g) := by
  intro p q h
  apply endpoints_injective
  have himage := congrArg endpoints h
  rw [pairStep_endpoints, pairStep_endpoints] at himage
  ext x
  have hm := Finset.ext_iff.mp himage (pointStep g x)
  simpa only [mem_image, (pointStep_injective g).eq_iff, exists_eq_right] using hm

private theorem lineAdj_pairStep (g : Bool) (p q : Pair) :
    lineAdj (pairStep g p) (pairStep g q) ↔ lineAdj p q := by
  simp only [lineAdj, pairStep_endpoints, ne_eq, (pairStep_injective g).eq_iff,
    ← image_inter _ _ (pointStep_injective g), image_nonempty]

private abbrev LabelledPairAction :=
  {e : Equiv.Perm Pair × Equiv.Perm (Fin 5) //
    (∀ p q, lineAdj (e.1 p) (e.1 q) ↔ lineAdj p q) ∧ (∀ p, (e.1 p).1 = e.2 p.1)}

private noncomputable def stepAction (g : Bool) : LabelledPairAction :=
  ⟨(Equiv.ofBijective _ ⟨pairStep_injective g,
      Finite.surjective_of_injective (pairStep_injective g)⟩,
    Equiv.ofBijective _ ⟨labelStep_injective g,
      Finite.surjective_of_injective (labelStep_injective g)⟩),
    lineAdj_pairStep g, pairStep_label g⟩

private def witnessIso (c : Equiv.Perm (Fin 3)) (e : LabelledPairAction) :
    degreeNineGraph ≃g degreeNineGraph where
  toEquiv := (c.prodCongr e.1.1).sumCongr e.1.2
  map_rel_iff' := by
    rintro (⟨i, p⟩ | a) (⟨j, q⟩ | b)
    · change (c i = c j ∧ lineAdj (e.1.1 p) (e.1.1 q)) ↔ i = j ∧ lineAdj p q
      rw [c.injective.eq_iff, e.2.1]
    · change ((e.1.1 p).1 = e.1.2 b) ↔ p.1 = b
      rw [e.2.2, e.1.2.injective.eq_iff]
    · change ((e.1.1 q).1 = e.1.2 a) ↔ q.1 = a
      rw [e.2.2, e.1.2.injective.eq_iff]
    · rfl

private def basePair : Pair := (0, 0)
private def nextPair : Pair := (1, 0)
private def baseVertex : DegreeNineVertex := .inl (0, basePair)
private def nextVertex : DegreeNineVertex := .inl (0, nextPair)

private def arcStep (g : Bool) (edge : Pair × Pair) : Pair × Pair :=
  (pairStep g edge.1, pairStep g edge.2)

private def arcOrbit : ℕ → Finset (Pair × Pair)
  | 0 => {(basePair, nextPair)}
  | n + 1 =>
    let arcs := arcOrbit n
    arcs ∪ (arcs.image (arcStep false) ∪ arcs.image (arcStep true))

set_option maxHeartbeats 4000000 in
-- Kernel reduction computes the orbit on all ordered pairs of indexed edges.
set_option maxRecDepth 4096 in
private theorem checked_arc_orbit :
    (univ.filter (fun edge : Pair × Pair => lineAdj edge.1 edge.2)) ⊆ arcOrbit 10 := by
  decide

private def identityAction : LabelledPairAction :=
  ⟨(Equiv.refl _, Equiv.refl _), by simp⟩

private def composeActions (a b : LabelledPairAction) : LabelledPairAction :=
  ⟨(a.1.1.trans b.1.1, a.1.2.trans b.1.2), by
    constructor
    · intro p q
      change lineAdj (b.1.1 (a.1.1 p)) (b.1.1 (a.1.1 q)) ↔ lineAdj p q
      rw [b.2.1, a.2.1]
    · intro p
      change (b.1.1 (a.1.1 p)).1 = b.1.2 (a.1.2 p.1)
      rw [b.2.2, a.2.2]⟩

private theorem arcOrbit_realizes (n : ℕ) (p q : Pair) (h : (p, q) ∈ arcOrbit n) :
    ∃ e : LabelledPairAction, e.1.1 basePair = p ∧ e.1.1 nextPair = q := by
  induction n generalizing p q with
  | zero =>
    have he : (p, q) = (basePair, nextPair) := mem_singleton.mp h
    cases he
    exact ⟨identityAction, rfl, rfl⟩
  | succ n ih =>
    have move (g : Bool) (hg : (p, q) ∈ (arcOrbit n).image (arcStep g)) :
        ∃ e : LabelledPairAction, e.1.1 basePair = p ∧ e.1.1 nextPair = q := by
      obtain ⟨⟨r, s⟩, hrs, he⟩ := mem_image.mp hg
      change (pairStep g r, pairStep g s) = (p, q) at he
      cases he
      obtain ⟨e, hp, hq⟩ := ih r s hrs
      exact ⟨composeActions e (stepAction g), congrArg (pairStep g) hp, congrArg (pairStep g) hq⟩
    rcases mem_union.mp h with h | h
    · exact ih p q h
    · rcases mem_union.mp h with h | h
      · exact move false h
      · exact move true h

private theorem arc_trans_from_base (i : Fin 3) (p q : Pair) (h : lineAdj p q) :
    ∃ f : degreeNineGraph ≃g degreeNineGraph,
      f baseVertex = .inl (i, p) ∧ f nextVertex = .inl (i, q) ∧ f (.inr 0) = .inr p.1 := by
  obtain ⟨e, hp, hq⟩ := arcOrbit_realizes 10 p q
    (checked_arc_orbit (mem_filter.mpr ⟨mem_univ _, h⟩))
  refine ⟨witnessIso (Equiv.swap 0 i) e, ?_, ?_, ?_⟩
  · change Sum.inl (Equiv.swap 0 i 0, e.1.1 basePair) = _
    rw [Equiv.swap_apply_left, hp]
  · change Sum.inl (Equiv.swap 0 i 0, e.1.1 nextPair) = _
    rw [Equiv.swap_apply_left, hq]
  · change Sum.inr (e.1.2 0) = _
    have he := (e.2.2 basePair).symm
    rw [hp] at he
    exact congrArg Sum.inr he

private theorem lineAdj_nonempty : ∀ p : Pair, ∃ q : Pair, lineAdj p q := by decide

private theorem crossing_trans_from_base (i : Fin 3) (p : Pair) :
    ∃ f : degreeNineGraph ≃g degreeNineGraph,
      f baseVertex = .inl (i, p) ∧ f (.inr 0) = .inr p.1 := by
  obtain ⟨q, hq⟩ := lineAdj_nonempty p
  obtain ⟨f, hf, _, hh⟩ := arc_trans_from_base i p q hq
  exact ⟨f, hf, hh⟩

private abbrev common (v w : DegreeNineVertex) :=
  (degreeNineGraph.neighborFinset v ∩ degreeNineGraph.neighborFinset w).card

private theorem common_map (f : degreeNineGraph ≃g degreeNineGraph) (x y : DegreeNineVertex) :
    common x y = common (f x) (f y) := by
  apply card_equiv f.toEquiv
  intro z
  simp only [mem_inter, mem_neighborFinset]
  change (_ ∧ _) ↔ degreeNineGraph.Adj (f x) (f z) ∧ degreeNineGraph.Adj (f y) (f z)
  rw [f.map_adj_iff, f.map_adj_iff]

private theorem internal_common (i : Fin 3) (p q : Pair) (h : lineAdj p q) :
    common (.inl (i, p)) (.inl (i, q)) = 4 := by
  obtain ⟨f, hp, hq, _⟩ := arc_trans_from_base i p q h
  rw [← hp, ← hq, ← common_map]
  decide

private theorem crossing_common (i : Fin 3) (p : Pair) :
    common (.inl (i, p)) (.inr p.1) = 0 := by
  obtain ⟨f, hp, hh⟩ := crossing_trans_from_base i p
  rw [← hp, ← hh, ← common_map]
  decide

private theorem mem_lineVertices_iff_common (v : DegreeNineVertex) :
    v ∈ lineVertices ↔ ∃ w, degreeNineGraph.Adj v w ∧ common v w = 4 := by
  cases v with
  | inl x =>
    obtain ⟨q, hq⟩ := lineAdj_nonempty x.2
    exact iff_of_true (by simp) ⟨.inl (x.1, q), ⟨rfl, hq⟩, internal_common x.1 _ _ hq⟩
  | inr a =>
    refine iff_of_false (by simp) ?_
    rintro ⟨⟨i, p⟩ | b, hadj, hc⟩
    · change p.1 = a at hadj
      change (degreeNineGraph.neighborFinset (.inr a) ∩
        degreeNineGraph.neighborFinset (.inl (i, p))).card = 4 at hc
      rw [← hadj, inter_comm] at hc
      have hc' : common (.inl (i, p)) (.inr p.1) = 4 := hc
      rw [crossing_common i p] at hc'
      contradiction
    · exact hadj

private theorem witness_preserves (f : degreeNineGraph ≃g degreeNineGraph) (v : DegreeNineVertex) :
    f v ∈ lineVertices ↔ v ∈ lineVertices := by
  have forward (g : degreeNineGraph ≃g degreeNineGraph) (x : DegreeNineVertex)
      (hx : x ∈ lineVertices) : g x ∈ lineVertices := by
    obtain ⟨y, hxy, hcard⟩ := (mem_lineVertices_iff_common x).mp hx
    exact (mem_lineVertices_iff_common _).mpr
      ⟨g y, g.map_adj_iff.mpr hxy, (common_map g x y).symm.trans hcard⟩
  exact ⟨fun h => by simpa using forward f.symm (f v) h, forward f v⟩

private theorem witness_shape : ShapeL degreeNineGraph lineVertices where
  preserves := witness_preserves
  vertex_trans := by
    rintro (⟨i, p⟩ | a) (⟨j, q⟩ | b) h
    · obtain ⟨f, hf, _⟩ := crossing_trans_from_base i p
      obtain ⟨g, hg, _⟩ := crossing_trans_from_base j q
      exact ⟨f.symm.trans g, by rw [← hf]; simpa using hg⟩
    · simp at h
    · simp at h
    · obtain ⟨f, _, hf⟩ := crossing_trans_from_base 0 (a, 0)
      obtain ⟨g, _, hg⟩ := crossing_trans_from_base 0 (b, 0)
      exact ⟨f.symm.trans g, by rw [← hf]; simpa using hg⟩
  no_adj_outside := by
    rintro (x | a) (y | b) hx hy <;> simp_all [degreeNineGraph, witnessAdj]
  internal_nonempty := ⟨baseVertex, by decide, nextVertex, by decide, by decide⟩
  cross_nonempty := ⟨baseVertex, by decide, .inr 0, by decide, by decide⟩
  internal_trans := by
    intro u v x y hu hv hx hy huv hxy
    obtain ⟨⟨i, p⟩, rfl⟩ := (mem_lineVertices u).mp hu
    obtain ⟨⟨j, q⟩, rfl⟩ := (mem_lineVertices v).mp hv
    obtain ⟨⟨k, r⟩, rfl⟩ := (mem_lineVertices x).mp hx
    obtain ⟨⟨l, s⟩, rfl⟩ := (mem_lineVertices y).mp hy
    change i = j ∧ lineAdj p q at huv
    change k = l ∧ lineAdj r s at hxy
    obtain ⟨rfl, hpq⟩ := huv
    obtain ⟨rfl, hrs⟩ := hxy
    obtain ⟨f, hf, hf', _⟩ := arc_trans_from_base i p q hpq
    obtain ⟨g, hg, hg', _⟩ := arc_trans_from_base k r s hrs
    exact ⟨f.symm.trans g, Or.inl ⟨by rw [← hf]; simpa using hg,
      by rw [← hf']; simpa using hg'⟩⟩
  cross_trans := by
    rintro (x | a) (y | b) (z | c) (w | d) hx hy hz hw hxy hzw <;>
      simp at hx hy hz hw
    change x.2.1 = b at hxy
    change z.2.1 = d at hzw
    subst b
    subst d
    obtain ⟨f, hf, hf'⟩ := crossing_trans_from_base x.1 x.2
    obtain ⟨g, hg, hg'⟩ := crossing_trans_from_base z.1 z.2
    exact ⟨f.symm.trans g, by rw [← hf]; simpa using hg, by rw [← hf']; simpa using hg'⟩

private theorem reach_in_copy (p : Pair) :
    p = basePair ∨ lineAdj basePair p ∨ ∃ q : Pair, lineAdj basePair q ∧ lineAdj q p := by
  by_cases heq : p = basePair
  · exact Or.inl heq
  by_cases hmeet : (endpoints basePair ∩ endpoints p).Nonempty
  · exact Or.inr (Or.inl ⟨Ne.symm heq, hmeet⟩)
  have hinfinity : none ∈ endpoints basePair := by decide
  have houtside : none ∉ endpoints p :=
    fun h => hmeet ⟨none, mem_inter.mpr ⟨hinfinity, h⟩⟩
  obtain ⟨x, hx⟩ : (endpoints p).Nonempty :=
    card_pos.mp (by rw [endpoints_cover.2 p]; decide)
  obtain ⟨q, hq⟩ := endpoints_cover.1 none x (fun h => houtside (h.symm ▸ hx))
  have hn : none ∈ endpoints q := by simp [hq]
  have hxq : x ∈ endpoints q := by simp [hq]
  exact Or.inr (Or.inr ⟨q, ⟨fun he => hmeet ⟨x, mem_inter.mpr ⟨he.symm ▸ hxq, hx⟩⟩,
    none, mem_inter.mpr ⟨hinfinity, hn⟩⟩,
    ⟨fun he => houtside (he ▸ hn), x, mem_inter.mpr ⟨hxq, hx⟩⟩⟩)

private theorem witness_connected : degreeNineGraph.Connected := by
  refine (connected_iff_exists_forall_reachable (G := degreeNineGraph)).mpr ⟨.inr 0, ?_⟩
  have reach (i : Fin 3) (p : Pair) :
      degreeNineGraph.Reachable (.inr 0) (.inl (i, p)) := by
    have h : degreeNineGraph.Adj (.inr 0) (.inl (i, basePair)) := rfl
    rcases reach_in_copy p with rfl | hp | ⟨q, hq, hp⟩
    · exact h.reachable
    · exact h.reachable.trans (Adj.reachable ⟨rfl, hp⟩)
    · have h₁ : degreeNineGraph.Adj (.inl (i, basePair)) (.inl (i, q)) := ⟨rfl, hq⟩
      have h₂ : degreeNineGraph.Adj (.inl (i, q)) (.inl (i, p)) := ⟨rfl, hp⟩
      exact (h.reachable.trans h₁.reachable).trans h₂.reachable
  rintro (⟨i, p⟩ | a)
  · exact reach i p
  · exact (reach 0 (a, 0)).trans
      (Adj.reachable (show degreeNineGraph.Adj (.inl (0, (a, 0))) (.inr a) from rfl))

private theorem witness_regular : ∀ v, degreeNineGraph.degree v = 9 := by decide

private def firstCopy : Finset DegreeNineVertex :=
  (univ.filter fun x : Fin 3 × Pair => x.1 = 0).disjSum ∅

private theorem witness_cut :
    hubs.card = 5 ∧ D5.S3.Combinatorics.Graph.MutualVisibility.Separates degreeNineGraph hubs := by
  have hA : firstCopy.Nonempty := ⟨baseVertex, by decide⟩
  have hB : (opposite degreeNineGraph firstCopy).Nonempty := ⟨.inl (1, basePair), by decide⟩
  have hb : boundary degreeNineGraph firstCopy = hubs := by decide
  exact ⟨by decide, hb ▸ boundary_separates hA hB⟩

/-- Three copies of the line graph of `K₆`, joined to hubs by the cyclic one-factorization,
attain vertex connectivity five at degree nine. -/
theorem exists_degree_nine_shapeL :
    ∃ (G : SimpleGraph ((Fin 3 × (Fin 5 × Fin 3)) ⊕ Fin 5))
      (U : Finset ((Fin 3 × (Fin 5 × Fin 3)) ⊕ Fin 5)) (adj : DecidableRel G.Adj),
      letI := adj
      ShapeL G U ∧ G.Connected ∧ (∀ v, G.degree v = 9) ∧ vertexConnectivity G = 5 := by
  obtain ⟨hcard, hsep⟩ := witness_cut
  refine ⟨degreeNineGraph, lineVertices, degreeNineDecidableAdj, witness_shape,
    witness_connected, witness_regular, le_antisymm ?_ ?_⟩
  · exact (D5.S3.Combinatorics.Graph.MutualVisibility.connectivity_le_cut
      degreeNineGraph hsep).trans_eq hcard
  · exact five_le_vertexConnectivity_of_degree_nine witness_connected witness_regular witness_shape

end Witness

end D5.S3.Combinatorics.Graph.VertexConnectivity
