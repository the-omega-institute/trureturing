/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Subdivision/MostafaCover
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Prove soundness of the finite cover of the exceptional graphs. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Subdivision.MostafaBudgets
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Subdivision.MostafaEndpoints
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Subdivision.MostafaTrace
import D5.S3.Combinatorics.Graph.Betweenness.MostafaSmallGraphs
import Mathlib.Order.Interval.Finset.Fin

open SimpleGraph Finset MostafaPerfectReversal MostafaUnicyclic MostafaSubdivision
open scoped BigOperators Sym2

namespace MostafaLeaf

open MostafaSmallGraphs (iso_score)

/-- The four degree multisets in increasing order on the core labels. -/
def fixedDegree {k : ℕ} (v : Fin k) : ℕ :=
  let leafCount := if k ≤ 4 then 1 else 2
  let fourCount := if k = 3 ∨ k = 5 then 1 else 0
  if v.val < leafCount then 1 else if v.val < k - fourCount then 3 else 4

private theorem below_iff_rank {k : ℕ} (d : Fin k → ℕ)
    (hs : ∀ i j, i < j → d i ≤ d j) (t : ℕ) (i : Fin k) :
    d i < t ↔ i.val < (univ.filter fun j => d j < t).card := by
  constructor
  · intro hi
    have hsub : Iic i ⊆ univ.filter fun j => d j < t := by
      intro j hj
      have hj' := mem_Iic.mp hj
      rcases lt_or_eq_of_le hj' with h | rfl
      · simp [lt_of_le_of_lt (hs j i h) hi]
      · simp [hi]
    have hh := card_le_card hsub
    rw [Fin.card_Iic] at hh
    omega
  · by_contra! h
    obtain ⟨hcard, hi⟩ := h
    have hsub : (univ.filter fun j => d j < t) ⊆ Iio i := by
      intro j hj
      have hj' := (mem_filter.mp hj).2
      apply mem_Iio.mpr
      by_contra! hij
      rcases lt_or_eq_of_le hij with h | rfl
      · exact (not_lt_of_ge (hi.trans (hs i j h))) hj'
      · omega
    have hh := card_le_card hsub
    rw [Fin.card_Iio] at hh
    omega

set_option maxHeartbeats 1000000 in
theorem candidate_fixedDegree {k : ℕ} {c : Code k (k+1)} (hc : Candidate c)
    (hs : ∀ i j : Fin k, i < j → c.graph.degree (Sum.inl i) ≤ c.graph.degree (Sum.inl j))
    (i : Fin k) : c.graph.degree (Sum.inl i) = fixedDegree i := by
  let d (j : Fin k) := c.graph.degree (Sum.inl j)
  let leaves := (univ.filter fun j => d j = 1).card
  let fours := (univ.filter fun j => 4 ≤ d j).card
  have hp := candidate_sizeProfile hc
  change sizeProfile k _ leaves _ fours at hp
  have hd := hc.2.2.2.2.1
  have hleaves : (univ.filter fun j => d j < 3).card = leaves := by
    congr 1
    ext j
    have hj := hd j
    change d j = 1 ∨ d j = 3 ∨ d j = 4 at hj
    simp only [mem_filter, mem_univ, true_and]
    omega
  have hfours : (univ.filter fun j => d j < 4).card = k - fours := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) (fun j => d j < 4)
    simp only [not_lt, card_univ, Fintype.card_fin] at h
    change _ + fours = k at h
    omega
  have hl := below_iff_rank d hs 3 i
  have hf := below_iff_rank d hs 4 i
  rw [hleaves] at hl
  rw [hfours] at hf
  have hi := hd i
  change d i = 1 ∨ d i = 3 ∨ d i = 4 at hi
  change d i = _
  have hL : leaves = (if k ≤ 4 then 1 else 2) := by
    unfold sizeProfile at hp
    rcases hp with ⟨hk,h,_,_,_⟩ | ⟨hk,h,_,_,_⟩ | ⟨hk,h,_,_,_⟩ | ⟨hk,h,_,_,_⟩
    all_goals rw [hk]; exact h
  have hK : fours = (if k = 3 ∨ k = 5 then 1 else 0) := by
    unfold sizeProfile at hp
    rcases hp with ⟨hk,_,_,h,_⟩ | ⟨hk,_,_,h,_⟩ | ⟨hk,_,_,h,_⟩ | ⟨hk,_,_,h,_⟩
    all_goals rw [hk]; exact h
  unfold fixedDegree
  rw [← hL, ← hK]
  change d i = (if i.val < leaves then 1 else if i.val < k - fours then 3 else 4)
  split_ifs <;> omega

private theorem card_filter_iso {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (P : V → Prop) (Q : W → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ v, P v ↔ Q (e v)) :
    (univ.filter P).card = (univ.filter Q).card := by
  apply card_bij' (fun v _ => e v) (fun w _ => e.symm w)
  · intro v hv
    exact mem_filter.mpr ⟨mem_univ _, (h v).mp (mem_filter.mp hv).2⟩
  · intro w hw
    apply mem_filter.mpr
    refine ⟨mem_univ _, (h (e.symm w)).mpr ?_⟩
    rw [e.apply_symm_apply]
    exact (mem_filter.mp hw).2
  · exact fun v _ => e.symm_apply_apply v
  · exact fun w _ => e.apply_symm_apply w

set_option maxHeartbeats 1200000 in
theorem candidate_recode {k : ℕ} {c : Code k (k+1)} (hc : Candidate c)
    (q : Equiv.Perm (Fin k)) (p : Equiv.Perm (Fin (k+1))) (flip : Fin (k+1) → Bool) :
    Candidate (recode c q p flip) := by
  let c' := recode c q p flip
  let e : c'.graph ≃g c.graph := recodeIso c q p flip
  obtain ⟨hconn,hn,hn',hk,hcore,hint,hnd,hdis,hlen,hr⟩ := hc
  have hconn' : c'.graph.Connected := hconn.map e.symm.toHom e.symm.surjective
  have hcard : Fintype.card c'.Vertex = Fintype.card c.Vertex := Fintype.card_congr e.toEquiv
  obtain ⟨hnd',hdis'⟩ := recode_nodup_disjoint c q p flip hnd hdis
  have hcore' (v : Fin k) : c'.graph.degree (Sum.inl v) = c.graph.degree (Sum.inl (q v)) :=
    (e.degree_eq (Sum.inl v)).symm
  have hint' (i) (j : Fin (c'.extra i)) : c'.graph.degree (Sum.inr ⟨i,j⟩) = 2 := by
    rw [← e.degree_eq]
    exact hint (p i) ((if flip i then Fin.revPerm else Equiv.refl _) j)
  have hL : (leaves (fun v => c'.graph.degree v)).card =
      (leaves (fun v => c.graph.degree v)).card := by
    unfold leaves
    apply card_filter_iso e.toEquiv
    intro v
    change c'.graph.degree v = 1 ↔ c.graph.degree (e v) = 1
    rw [e.degree_eq]
  have hH : (hubs (fun v => c'.graph.degree v)).card =
      (hubs (fun v => c.graph.degree v)).card := by
    unfold hubs
    apply card_filter_iso e.toEquiv
    intro v
    change 3 ≤ c'.graph.degree v ↔ 3 ≤ c.graph.degree (e v)
    rw [e.degree_eq]
  have hK : (exceptionalHubs (fun v => c'.graph.degree v)).card =
      (exceptionalHubs (fun v => c.graph.degree v)).card := by
    unfold exceptionalHubs
    apply card_filter_iso e.toEquiv
    intro v
    change 4 ≤ c'.graph.degree v ↔ 4 ≤ c.graph.degree (e v)
    rw [e.degree_eq]
  have hZ : (zeroTwos (fun v => c'.graph.degree v)
      (MostafaSpearmanGraph.betweenness c'.graph)).card =
      (zeroTwos (fun v => c.graph.degree v)
        (MostafaSpearmanGraph.betweenness c.graph)).card := by
    let := codeOrder c
    unfold zeroTwos
    apply card_filter_iso e.toEquiv
    intro v
    change (c'.graph.degree v = 2 ∧ MostafaSpearmanGraph.betweenness c'.graph v = 0) ↔
      (c.graph.degree (e v) = 2 ∧ MostafaSpearmanGraph.betweenness c.graph (e v) = 0)
    rw [e.degree_eq, iso_score e hconn']
  refine ⟨hconn',hcard ▸ hn,hcard ▸ hn',hk,?_,hint',hnd',hdis',fun i => hlen (p i),?_⟩
  · intro i
    change c'.graph.degree (Sum.inl i) = 1 ∨ c'.graph.degree (Sum.inl i) = 3 ∨
      c'.graph.degree (Sum.inl i) = 4
    rw [hcore']
    exact hcore (q i)
  · rw [hcard,hL,hH,hK,hZ]
    exact hr

def lengthCompatible {k m : ℕ} (a : Fin m → Endpoints k) (extra : Fin m → ℕ) : Prop :=
  (∀ i, (a i).1 = (a i).2 → 2 ≤ extra i) ∧
  (∀ i j, i < j → a i = a j → extra i ≤ extra j ∧ 0 < extra j)

instance {k m : ℕ} (a : Fin m → Endpoints k) (extra : Fin m → ℕ) :
    Decidable (lengthCompatible a extra) := by
  unfold lengthCompatible
  infer_instance

def endpointTuple {k m : ℕ} (c : Code k m) (i : Fin m) : Endpoints k :=
  (c.left i, c.right i)

def cover (k : ℕ) : List (Code k (k+1)) :=
  (endpointArrays (k+1) fixedDegree 0).flatMap fun a =>
    ((residualBudgets k).filter fun extra => decide (lengthCompatible a extra)).map fun extra =>
      ⟨fun i => (a i).1, fun i => (a i).2, extra⟩

theorem mem_cover {k : ℕ} {c : Code k (k+1)} :
    c ∈ cover k ↔
      endpointTuple c ∈ endpointArrays (k+1) fixedDegree 0 ∧
      c.extra ∈ residualBudgets k ∧ lengthCompatible (endpointTuple c) c.extra := by
  unfold cover
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨a,ha,extra,⟨hb,hl⟩,rfl⟩
    exact ⟨ha,hb,hl⟩
  · rintro ⟨ha,hb,hl⟩
    exact ⟨endpointTuple c,ha,c.extra,⟨hb,hl⟩,by cases c; rfl⟩


set_option maxHeartbeats 1800000 in
theorem candidate_has_cover {k : ℕ} {c : Code k (k+1)} (hc : Candidate c) :
    ∃ c' ∈ cover k, Candidate c' ∧ Nonempty (c'.graph ≃g c.graph) := by
  obtain ⟨q,hq⟩ := exists_sortPerm (fun v : Fin k => c.graph.degree (Sum.inl v))
  let left (i : Fin (k+1)) := q.symm (c.left i)
  let right (i : Fin (k+1)) := q.symm (c.right i)
  let oriented (i : Fin (k+1)) : Endpoints k :=
    if right i < left i then (right i, left i) else (left i, right i)
  obtain ⟨p,hp⟩ := exists_sortPerm (fun i => 16 * endpointKey (oriented i) + c.extra i)
  let flip (i : Fin (k+1)) : Bool := decide (right (p i) < left (p i))
  let c' := recode c q p flip
  let e := recodeIso c q p flip
  have hc' : Candidate c' := candidate_recode hc q p flip
  have hstruct := hc'
  obtain ⟨_,_,_,_,_,_,hnd,hdis,hlen,_⟩ := hstruct
  have hpair (i : Fin (k+1)) : endpointTuple c' i = oriented (p i) := by
    by_cases h : right (p i) < left (p i)
    all_goals
      simp only [oriented, endpointTuple, c', recode, flip, decide_eq_true_eq, h,
        ite_true, ite_false, left, right]
  have horder (i : Fin (k+1)) : (endpointTuple c' i).1 ≤ (endpointTuple c' i).2 := by
    rw [hpair]
    unfold oriented
    split
    · exact le_of_lt (by assumption)
    · exact le_of_not_gt (by assumption)
  have hsorted (i j : Fin (k+1)) (hij : i < j) :
      16 * endpointKey (endpointTuple c' i) + c'.extra i ≤
        16 * endpointKey (endpointTuple c' j) + c'.extra j := by
    rw [hpair,hpair]
    exact hp i j hij
  have hdegree (v : Fin k) : c'.graph.degree (Sum.inl v) = fixedDegree v := by
    apply candidate_fixedDegree hc' _ v
    intro i j hij
    have hi : c'.graph.degree (Sum.inl i) = c.graph.degree (Sum.inl (q i)) :=
      (e.degree_eq (Sum.inl i)).symm
    have hj : c'.graph.degree (Sum.inl j) = c.graph.degree (Sum.inl (q j)) :=
      (e.degree_eq (Sum.inl j)).symm
    rw [hi,hj]
    exact hq i j hij
  refine ⟨c',mem_cover.mpr ⟨mem_endpointArrays.mpr ⟨?_,?_,?_⟩,
    candidate_mem_residualBudgets hc',⟨?_,?_⟩⟩,hc',⟨e⟩⟩
  · intro i
    exact ⟨horder i, Nat.zero_le _⟩
  · intro i j hij
    have hs := hsorted i j hij
    have hi := hlen i
    have hj := hlen j
    omega
  · intro v
    rw [← hdegree v, core_degree_eq_ports c' v hnd hdis]
    rfl
  · intro i h
    exact loop_extra c' i h (hnd i).1 (hnd i).2
  · intro i j hij he
    have hs := hsorted i j hij
    rw [he] at hs
    have hle : c'.extra i ≤ c'.extra j := by omega
    refine ⟨hle, ?_⟩
    by_contra! h
    have hi : c'.extra i = 0 := by omega
    have hj : c'.extra j = 0 := by omega
    have hh := bare_unique c' i j hi hj
      (congrArg (fun pair : Endpoints k => s(pair.1,pair.2)) he) hdis
    exact (ne_of_lt hij) hh

/-- The exact remaining Boolean obligation for this cover. -/
def coverCheck : Bool :=
  (List.finRange 7).all fun k => (cover k.val).all checkCode

set_option maxHeartbeats 1000000 in
theorem strict_candidates_of_coverCheck (hcheck : coverCheck = true)
    (k : ℕ) (c : Code k (k+1)) (hc : Candidate c) :
    4 * codeD c < (Fintype.card c.Vertex - 6) * codeC c := by
  obtain ⟨c',hmem,hc',⟨e⟩⟩ := candidate_has_cover hc
  have hk : k ≤ 6 := hc.2.2.2.1
  let ki : Fin 7 := ⟨k,by omega⟩
  have hall : (cover k).all checkCode = true :=
    List.all_eq_true.mp hcheck ki (List.mem_finRange ki)
  have hpass := checkCode_sound (List.all_eq_true.mp hall c' hmem) hc'
  have hcard := Fintype.card_congr e.toEquiv
  let := codeOrder c
  let := codeOrder c'
  have he := counts_iso e hc'.1
  rw [codeC_native,codeD_native, hcard, he.1, he.2] at hpass
  simpa only [codeC_native,codeD_native] using hpass

set_option maxHeartbeats 1000000 in
theorem strict_small_leaves_of_cover
    {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcheck : coverCheck = true)
    (hG : G.Connected) (hm : G.edgeFinset.card = Fintype.card V + 1)
    (hn : 10 ≤ Fintype.card V) (hn' : Fintype.card V ≤ 16)
    (hleaf : ∃ v, G.degree v = 1) :
    4 * discordant (fun v => G.degree v) (MostafaSpearmanGraph.betweenness G) <
      (Fintype.card V - 6) * concordant (fun v => G.degree v)
        (MostafaSpearmanGraph.betweenness G) := by
  exact strict_small_leaves_of_candidates G (strict_candidates_of_coverCheck hcheck)
    hG hm hn hn' hleaf

end MostafaLeaf
