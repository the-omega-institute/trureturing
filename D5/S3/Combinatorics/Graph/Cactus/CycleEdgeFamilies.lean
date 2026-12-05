/- GID: D5/S3/Combinatorics/Graph/Cactus/CycleEdgeFamilies
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Cactus/CycleEdgeFamilies
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected]
   utility: none
   digest: Every simple cycle lies in one piece of a one-vertex separation. -/

import D5.S3.Combinatorics.Graph.Cactus.MarkedAttachments
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Set.Card

/-! # Cycle edge sets at a cut

Every simple cycle lies in one piece of a one-vertex separation. This is part of the maximum direction of arXiv:2612.02504v1, §5.3(3).

admission_basis: escape-witness.
-/

set_option autoImplicit false

open SimpleGraph
open D5.S3.Combinatorics.Graph.Cactus.MarkedAttachments

namespace D5.S3.Combinatorics.Graph.Cactus.CutCycles

variable {V : Type*} {G : SimpleGraph V} {a : V} {L R : Set V}

private theorem cut_symm (h : OneCut G a L R) : OneCut G a R L :=
  ⟨h.right,h.left,fun _ hx hy => h.inter hy hx,
    fun _ _ hx hy hxy => (h.edge hy hx hxy.symm).symm⟩

private theorem walk_support_one_side (cut : OneCut G a L R)
    {x y : V} (w : G.Walk x y) (hU : ∀ z ∈ w.support, z ∈ L ∪ R)
    (ha : a ∉ w.support) (hx : x ∈ L) : ∀ z ∈ w.support, z ∈ L := by
  induction w with
  | nil => simpa using hx
  | @cons x y z h w ih =>
    intro u hu
    rw [Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact hx
    have hmem (v : V) (hv : v ∈ w.support) : v ∈ (Walk.cons h w).support := by
      rw [Walk.support_cons]
      exact List.mem_cons_of_mem _ hv
    have hy : y ∈ L := by
      rcases hU _ (hmem _ w.start_mem_support) with hy | hy
      · exact hy
      · rcases cut.edge hx hy h with he | he
        · exact (ha (he ▸ (Walk.cons h w).start_mem_support)).elim
        · exact (ha (he ▸ hmem _ w.start_mem_support)).elim
    exact ih (fun z hz => hU _ (hmem _ hz)) (fun hn => ha (hmem _ hn)) hy _ hu

/-- Every simple cycle in a one-point union lies entirely on one side.
The support condition is stated on the ambient walk. -/
theorem cycle_support_at_cut (cut : OneCut G a L R) {u : V} (w : G.Walk u u)
    (hw : w.IsCycle) (hU : ∀ z ∈ w.support, z ∈ L ∪ R) :
    (∀ z ∈ w.support, z ∈ L) ∨ (∀ z ∈ w.support, z ∈ R) := by
  classical
  by_cases ha : a ∈ w.support
  · let c := w.rotate a ha
    have hc : c.IsCycle := hw.rotate ha
    have htail : ¬ c.tail.Nil := by
      intro hn
      have hlen := hc.three_le_length
      have hz := Walk.length_eq_zero_iff.mpr hn
      rw [Walk.length_tail] at hz
      omega
    let q := c.tail.dropLast
    have hq : q.support ++ [a] = c.tail.support := Walk.support_dropLast_concat htail
    have hcons : a :: c.tail.support = c.support := Walk.cons_support_tail hc.not_nil
    have c_mem {z : V} (hz : z ∈ c.support) : z ∈ w.support := (w.mem_support_rotate_iff a ha).mp hz
    have hc_mem {z : V} (hz : z ∈ w.support) : z ∈ c.support := (w.mem_support_rotate_iff a ha).mpr hz
    have q_mem {z : V} (hz : z ∈ q.support) : z ∈ w.support := by
      apply c_mem
      rw [← hcons,← hq,List.mem_cons,List.mem_append]
      exact Or.inr (Or.inl hz)
    have hAvoid : a ∉ q.support := by
      have h := hc.isPath_tail.support_nodup
      rw [← hq] at h
      exact fun hn => (List.disjoint_of_nodup_append h) hn (by simp)
    have lift_side {U : Set V} (haU : a ∈ U) (hSide : ∀ z ∈ q.support, z ∈ U) :
        ∀ z ∈ w.support, z ∈ U := by
      intro z hz
      have hz' := hc_mem hz
      rw [← hcons,← hq,List.mem_cons,List.mem_append,List.mem_singleton] at hz'
      rcases hz' with rfl | hz' | rfl
      · exact haU
      · exact hSide _ hz'
      · exact haU
    rcases hU _ (q_mem q.start_mem_support) with hL | hR
    · exact Or.inl (lift_side cut.left (walk_support_one_side cut q (fun _ hz => hU _ (q_mem hz)) hAvoid hL))
    · exact Or.inr (lift_side cut.right (walk_support_one_side (cut_symm cut) q (fun _ hz => (hU _ (q_mem hz)).symm) hAvoid hR))
  · rcases hU _ w.start_mem_support with hL | hR
    · exact Or.inl (walk_support_one_side cut w hU ha hL)
    · exact Or.inr (walk_support_one_side (cut_symm cut) w (fun z hz => (hU z hz).symm) ha hR)

private theorem induced_cycle_of_support {U : Set V} {u : V} (w : G.Walk u u)
    (hw : w.IsCycle) (hU : ∀ z ∈ w.support, z ∈ U) :
    ∃ v : U, ∃ z : (G.induce U).Walk v v, z.IsCycle ∧
      z.edges.map (Sym2.map (Subtype.val : U → V)) = w.edges := by
  let z := w.induce U hU
  have he := Walk.map_induce (s := U) w hU
  refine ⟨_, z, Walk.IsCycle.of_map (f := (Embedding.induce U).toHom) ?_, ?_⟩
  · change ((w.induce U hU).map (Embedding.induce U).toHom).IsCycle
    rw [he]
    exact hw
  · have h := congrArg Walk.edges he
    rw [Walk.edges_map] at h
    exact h

/-- A simple cycle lifts to one induced side with the same list of ambient edges. -/
theorem cycle_edges_at_cut (cut : OneCut G a L R) {u : V} (w : G.Walk u u)
    (hw : w.IsCycle) (hU : ∀ z ∈ w.support, z ∈ L ∪ R) :
    (∃ v : L, ∃ z : (G.induce L).Walk v v, z.IsCycle ∧
      z.edges.map (Sym2.map (Subtype.val : L → V)) = w.edges) ∨
    (∃ v : R, ∃ z : (G.induce R).Walk v v, z.IsCycle ∧
      z.edges.map (Sym2.map (Subtype.val : R → V)) = w.edges) :=
  (cycle_support_at_cut cut w hw hU).imp (induced_cycle_of_support w hw) (induced_cycle_of_support w hw)

end D5.S3.Combinatorics.Graph.Cactus.CutCycles

open SimpleGraph
open D5.S3.Combinatorics.Graph.Cactus
open CutCycles MarkedAttachments

namespace D5.S3.Combinatorics.Graph.Cactus.CycleEdgeFamilies

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private def walkEdges {u v : V} (w : G.Walk u v) : Set (Sym2 V) := {e | e ∈ w.edges}

/-- Distinct simple cycles are identified by their edge sets. -/
def cycles (G : SimpleGraph V) : Set (Set (Sym2 V)) :=
  {E | ∃ (u : V) (w : G.Walk u u), w.IsCycle ∧ E = walkEdges w}

/-- The cycle edge sets of a fixed length. -/
def cyclesOfLength (G : SimpleGraph V) (k : ℕ) : Set (Set (Sym2 V)) :=
  {E | E ∈ cycles G ∧ E.ncard = k}

/-- The cactus condition on edge sets. Connectivity is a separate hypothesis. -/
def EdgeCactus (G : SimpleGraph V) : Prop := (cycles G).PairwiseDisjoint id

private theorem image_walkEdges (f : G →g H) {u v : V} (w : G.Walk u v) :
    Sym2.map f '' walkEdges w = walkEdges (w.map f) := by
  ext e
  simp only [walkEdges, Set.mem_image, Set.mem_ofPred_eq, Walk.edges_map, List.mem_map]

private theorem map_cycle_mem (f : G →g H) (hf : Function.Injective f)
    {E : Set (Sym2 V)} (hE : E ∈ cycles G) : Sym2.map f '' E ∈ cycles H := by
  obtain ⟨u,w,hw,rfl⟩ := hE
  exact ⟨f u,w.map f,hw.map hf,image_walkEdges f w⟩

private theorem image_cycle_mem_iff (f : G ≃g H) (E : Set (Sym2 V)) :
    Sym2.map f '' E ∈ cycles H ↔ E ∈ cycles G := by
  refine ⟨fun h => ?_,fun h => map_cycle_mem f.toHom f.injective h⟩
  have h' := map_cycle_mem f.symm.toHom f.symm.injective h
  have he : Sym2.map f.symm '' (Sym2.map f '' E) = E := by
    rw [Set.image_image]
    have he : (fun x : Sym2 V => Sym2.map f.symm (Sym2.map f x)) = id := by
      funext x
      induction x with
      | h x y => simp
    rw [he,Set.image_id]
  exact he ▸ h'

/-- Cycle length counts are invariant under graph isomorphism. -/
theorem cycle_count_iso (f : G ≃g H) (k : ℕ) :
    (cyclesOfLength G k).ncard = (cyclesOfLength H k).ncard := by
  have hf : Function.Injective (Sym2.map f) := Sym2.map.injective f.injective
  rw [← Set.ncard_image_of_injective _ (Set.image_injective.mpr hf)]
  congr 1
  ext E
  constructor
  · rintro ⟨D,⟨hD,hk⟩,rfl⟩
    exact ⟨(image_cycle_mem_iff f _).mpr hD,(Set.ncard_image_of_injective _ hf).trans hk⟩
  · rintro ⟨hE,hk⟩
    let D := Sym2.map f.symm '' E
    have he : Sym2.map f '' D = E := by
      rw [Set.image_image]
      have he : (fun x : Sym2 W => Sym2.map f (Sym2.map f.symm x)) = id := by
        funext x
        induction x with
        | h x y => simp
      rw [he,Set.image_id]
    refine ⟨D,⟨(image_cycle_mem_iff f D).mp (he.symm ▸ hE),?_⟩,he⟩
    exact (Set.ncard_image_of_injective _ (Sym2.map.injective f.symm.injective)).trans hk

variable {a : V} {L R : Set V}

private def pushCycle (S : Set V) (E : Set (Sym2 S)) : Set (Sym2 V) :=
  Sym2.map (Subtype.val : S → V) '' E

private theorem pushCycle_inj (S : Set V) : Function.Injective (pushCycle S) :=
  Set.image_injective.mpr (Sym2.map.injective Subtype.val_injective)

private theorem pushCycle_ncard (S : Set V) (E : Set (Sym2 S)) :
    (pushCycle S E).ncard = E.ncard :=
  Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)

private theorem pushCycle_mem {S : Set V} {E : Set (Sym2 S)}
    (he : E ∈ cycles (G.induce S)) : pushCycle S E ∈ cycles G :=
  map_cycle_mem (SimpleGraph.Embedding.induce S).toHom Subtype.val_injective he

private theorem cycle_decomp (cut : OneCut G a L R) (hcover : L ∪ R = Set.univ) :
    cycles G = pushCycle L '' cycles (G.induce L) ∪ pushCycle R '' cycles (G.induce R) := by
  ext E
  constructor
  · rintro ⟨u,w,hw,rfl⟩
    have hU : ∀ z ∈ w.support, z ∈ L ∪ R := fun z _ => hcover.symm ▸ Set.mem_univ z
    rcases cycle_edges_at_cut cut w hw hU with ⟨l,p,hp,he⟩ | ⟨r,p,hp,he⟩
    · refine Or.inl ⟨walkEdges p,⟨l,p,hp,rfl⟩,?_⟩
      ext e
      simp only [pushCycle,walkEdges,Set.mem_image,Set.mem_ofPred_eq,← he,List.mem_map]
    · refine Or.inr ⟨walkEdges p,⟨r,p,hp,rfl⟩,?_⟩
      ext e
      simp only [pushCycle,walkEdges,Set.mem_image,Set.mem_ofPred_eq,← he,List.mem_map]
  · rintro (⟨D,hD,rfl⟩ | ⟨D,hD,rfl⟩)
    · exact pushCycle_mem hD
    · exact pushCycle_mem hD

private theorem disjoint_pushed_cycles (cut : OneCut G a L R)
    {E : Set (Sym2 L)} (hE : E ∈ cycles (G.induce L))
    {F : Set (Sym2 R)} : Disjoint (pushCycle L E) (pushCycle R F) := by
  apply Set.disjoint_left.mpr
  intro e he hf
  obtain ⟨u,w,_,rfl⟩ := hE
  obtain ⟨d,hd,rfl⟩ := he
  obtain ⟨f,_,he⟩ := hf
  obtain ⟨x,y⟩ := d
  obtain ⟨p,q⟩ := f
  change s(p.val,q.val) = s(x.val,y.val) at he
  rw [Sym2.eq_iff] at he
  have hx : x.val ∈ R :=
    he.elim (fun h => h.1 ▸ p.property) (fun h => h.2 ▸ q.property)
  have hy : y.val ∈ R :=
    he.elim (fun h => h.2 ▸ q.property) (fun h => h.1 ▸ p.property)
  have hh := w.adj_of_mem_edges hd
  exact G.ne_of_adj hh ((cut.inter x.property hx).trans (cut.inter y.property hy).symm)

private theorem cycle_nonempty {E : Set (Sym2 V)} (hE : E ∈ cycles G) : E.Nonempty := by
  obtain ⟨u,w,hw,rfl⟩ := hE
  cases w with
  | nil => exact (hw.not_nil (by simp)).elim
  | cons h w => exact ⟨_, List.Mem.head _⟩

private theorem cycle_length_decomp (cut : OneCut G a L R) (hcover : L ∪ R = Set.univ) (k : ℕ) :
    cyclesOfLength G k = pushCycle L '' cyclesOfLength (G.induce L) k ∪
      pushCycle R '' cyclesOfLength (G.induce R) k := by
  ext E
  constructor
  · rintro ⟨hE,hk⟩
    rw [cycle_decomp cut hcover] at hE
    rcases hE with ⟨D,hD,rfl⟩ | ⟨D,hD,rfl⟩
    · exact Or.inl ⟨D,⟨hD,(pushCycle_ncard _ _).symm.trans hk⟩,rfl⟩
    · exact Or.inr ⟨D,⟨hD,(pushCycle_ncard _ _).symm.trans hk⟩,rfl⟩
  · rintro (⟨D,⟨hD,hk⟩,rfl⟩ | ⟨D,⟨hD,hk⟩,rfl⟩)
    · exact ⟨pushCycle_mem hD,(pushCycle_ncard _ _).trans hk⟩
    · exact ⟨pushCycle_mem hD,(pushCycle_ncard _ _).trans hk⟩

/-- A one-point union adds the numbers of distinct cycle edge sets at every length. -/
theorem cycle_count_at_cut [Finite V] (cut : OneCut G a L R) (hcover : L ∪ R = Set.univ) (k : ℕ) :
    (cyclesOfLength G k).ncard =
      (cyclesOfLength (G.induce L) k).ncard + (cyclesOfLength (G.induce R) k).ncard := by
  have hd : Disjoint (pushCycle L '' cyclesOfLength (G.induce L) k)
      (pushCycle R '' cyclesOfLength (G.induce R) k) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨E,⟨hE,_⟩,rfl⟩ ⟨F,⟨_,_⟩,he⟩
    obtain ⟨e,h⟩ := cycle_nonempty (pushCycle_mem hE)
    exact (Set.disjoint_left.mp (disjoint_pushed_cycles cut (F := F) hE)) h (he.symm ▸ h)
  rw [cycle_length_decomp cut hcover,Set.ncard_union_eq hd,
    Set.ncard_image_of_injective _ (pushCycle_inj L),Set.ncard_image_of_injective _ (pushCycle_inj R)]

private theorem image_disjoint {T U : Type*} {f : T → U} (hf : Function.Injective f)
    {S R : Set T} (hd : Disjoint S R) : Disjoint (f '' S) (f '' R) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
  exact (Set.disjoint_left.mp hd) hs (hf he ▸ ht)

private theorem disjoint_of_image_disjoint {T U : Type*} {f : T → U}
    {S R : Set T} (hd : Disjoint (f '' S) (f '' R)) : Disjoint S R := by
  exact Set.disjoint_left.mpr fun _ hs hr => Set.disjoint_left.mp hd ⟨_,hs,rfl⟩ ⟨_,hr,rfl⟩

/-- A one-point union is edge-cactus precisely when each of its induced sides is. -/
theorem edgeCactus_at_cut (cut : OneCut G a L R) (hcover : L ∪ R = Set.univ) :
    EdgeCactus G ↔ EdgeCactus (G.induce L) ∧ EdgeCactus (G.induce R) := by
  constructor
  · intro h
    constructor
    · intro E he F hf hne
      exact disjoint_of_image_disjoint (h (pushCycle_mem he) (pushCycle_mem hf)
        (fun heq => hne (pushCycle_inj L heq)))
    · intro E he F hf hne
      exact disjoint_of_image_disjoint (h (pushCycle_mem he) (pushCycle_mem hf)
        (fun heq => hne (pushCycle_inj R heq)))
  · rintro ⟨hL,hR⟩ E he F hf hne
    rw [cycle_decomp cut hcover] at he hf
    rcases he with ⟨EL,hEL,rfl⟩ | ⟨ER,hER,rfl⟩ <;> rcases hf with ⟨FL,hFL,rfl⟩ | ⟨FR,hFR,rfl⟩
    · exact image_disjoint (Sym2.map.injective Subtype.val_injective)
        (hL hEL hFL (fun h => hne (congrArg (pushCycle L) h)))
    · exact disjoint_pushed_cycles cut hEL
    · exact (disjoint_pushed_cycles cut hFL).symm
    · exact image_disjoint (Sym2.map.injective Subtype.val_injective)
        (hR hER hFR (fun h => hne (congrArg (pushCycle R) h)))

private theorem edgeCactus_map {K : SimpleGraph V} {K' : SimpleGraph W}
    (f : K ≃g K') (h : EdgeCactus K') : EdgeCactus K := by
  intro E hE F hF hne
  have hinj := Set.image_injective.mpr (Sym2.map.injective f.injective)
  exact disjoint_of_image_disjoint (h (map_cycle_mem f.toHom f.injective hE)
    (map_cycle_mem f.toHom f.injective hF) (fun he => hne (hinj he)))

/-- The edge-set cactus predicate is invariant under graph isomorphism. -/
theorem edgeCactus_iso (f : G ≃g H) : EdgeCactus G ↔ EdgeCactus H :=
  ⟨edgeCactus_map f.symm, edgeCactus_map f⟩

end D5.S3.Combinatorics.Graph.Cactus.CycleEdgeFamilies
