/- GID: D5/S3/Combinatorics/Compositions/PrellbergRankPackets
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Compositions/PrellbergRankPackets
   mirror-E: none(waiver:explicit-endpoint-transport)
   anchors: []
   utility: none
   digest: Ordered endpoint matching and rank-preserving packet transport for labeled intervals. -/

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.ModEq
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Prod.Lex.Basic

/-! A half-open run has one vertex at each rank between its start and its
exclusive end. Pair endpoints within each residue by rank and then by label.
At a given rank, send the active source runs to the active re-paired runs in
label order. Equal active counts follow from conservation of starts and ends. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Compositions.PrellbergRankPackets

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

private def endpointKey (f : ι → ℕ) : ι ↪ (ℕ ×ₗ ι) :=
  ⟨fun i => toLex (f i, i), fun _ _ h => congrArg (fun x => (ofLex x).2) h⟩

private def endpoints (m : ℕ) (f : ι → ℕ) (r : ℕ) : Finset (ℕ ×ₗ ι) :=
  (Finset.univ.filter fun i => f i % m = r).map (endpointKey f)

private def keyRank (x : ℕ ×ₗ ι) : ℕ := (ofLex x).1

omit [Fintype ι] in
private theorem keyRank_mono : Monotone (keyRank : ℕ ×ₗ ι → ℕ) := by
  intro a b h
  rcases Prod.Lex.le_iff.mp h with h | h
  · exact h.le
  · exact h.1.le

/-- Equal endpoint totals and start-prefix dominance within each residue. -/
structure EndpointBalance (m : ℕ) (start stop : ι → ℕ) : Prop where
  total : ∀ r, (Finset.univ.filter fun i => start i % m = r).card =
    (Finset.univ.filter fun i => stop i % m = r).card
  prefix_le : ∀ r t,
    (Finset.univ.filter fun i => stop i % m = r ∧ stop i ≤ t).card ≤
      (Finset.univ.filter fun i => start i % m = r ∧ start i ≤ t).card

omit [LinearOrder ι] in
private theorem endpoint_card {m : ℕ} {start stop : ι → ℕ}
    (h : EndpointBalance m start stop) (r : ℕ) :
    (endpoints m start r).card = (endpoints m stop r).card := by
  simpa only [endpoints, Finset.card_map] using h.total r

omit [LinearOrder ι] in
private theorem endpoint_prefix_card (m : ℕ) (f : ι → ℕ) (r t : ℕ) :
    ((endpoints m f r).filter fun x => keyRank x ≤ t).card =
      (Finset.univ.filter fun i => f i % m = r ∧ f i ≤ t).card := by
  rw [endpoints, Finset.filter_map, Finset.card_map, Finset.filter_filter]
  rfl

private def labelEndpointEquiv (m : ℕ) (f : ι → ℕ) :
    ι ≃ Σ r : ℕ, ↥(endpoints m f r) where
  toFun i := ⟨f i % m, ⟨endpointKey f i, by simp [endpoints]⟩⟩
  invFun x := (ofLex x.2.val).2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨r, x, hx⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    have hr : f i % m = r := (Finset.mem_filter.mp hi).2
    subst r
    rfl

private def sortedEndpointEquiv {m : ℕ} {start stop : ι → ℕ}
    (h : EndpointBalance m start stop) (r : ℕ) :
    ↥(endpoints m start r) ≃ ↥(endpoints m stop r) :=
  ((endpoints m start r).orderIsoOfFin rfl).toEquiv.symm.trans
    ((endpoints m stop r).orderIsoOfFin (endpoint_card h r).symm).toEquiv

/-- Match the endpoint at the same sorted position in its residue class. -/
def matchEndpoints {m : ℕ} {start stop : ι → ℕ} (h : EndpointBalance m start stop) : ι ≃ ι :=
  (labelEndpointEquiv m start).trans
    ((Equiv.sigmaCongrRight (sortedEndpointEquiv h)).trans (labelEndpointEquiv m stop).symm)

private theorem matched_residue {m : ℕ} {start stop : ι → ℕ}
    (h : EndpointBalance m start stop) (i : ι) :
    stop (matchEndpoints h i) % m = start i % m := by
  have he := (labelEndpointEquiv m stop).apply_symm_apply
    (Equiv.sigmaCongrRight (sortedEndpointEquiv h) (labelEndpointEquiv m start i))
  exact congrArg Sigma.fst he

omit [Fintype ι] in
private theorem card_sorted_prefix (s : Finset (ℕ ×ₗ ι)) {k : ℕ} (hk : s.card = k)
    (t : ℕ) :
    ((Finset.univ : Finset (Fin k)).filter
      (fun j => keyRank (s.orderEmbOfFin hk j) ≤ t)).card =
      (s.filter fun x => keyRank x ≤ t).card := by
  let e := s.orderIsoOfFin hk
  calc
    _ = ((Finset.univ : Finset ↥s).filter (fun x => keyRank x.val ≤ t)).card := by
      apply Finset.card_equiv e.toEquiv
      intro j
      simp [e]
    _ = _ := by
      apply Finset.card_bij' (fun x _ => x.val)
        (fun x hx => ⟨x, (Finset.mem_filter.mp hx).1⟩)
      · simp
      · simp
      · simp
      · simp

private theorem sortedEndpoint_order {m : ℕ} {start stop : ι → ℕ}
    (h : EndpointBalance m start stop) (r : ℕ) (x : ↥(endpoints m start r)) :
    keyRank x.val ≤ keyRank (sortedEndpointEquiv h r x).val := by
  let S := endpoints m start r
  let E := endpoints m stop r
  let hE : E.card = S.card := (endpoint_card h r).symm
  let j := (S.orderIsoOfFin rfl).symm x
  let t := keyRank (E.orderEmbOfFin hE j)
  change keyRank x.val ≤ t
  have hx : keyRank (S.orderEmbOfFin rfl j) = keyRank x.val := by
    change keyRank (((S.orderIsoOfFin rfl) j).val) = _
    simp [j]
  by_contra! hbad
  have hs : (S.filter fun a => keyRank a ≤ t).card ≤ j.val := by
    rw [← card_sorted_prefix S rfl]
    rw [← Fin.card_Iio (b := j)]
    apply Finset.card_le_card
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    simp only [Finset.mem_Iio]
    by_contra! hij
    have hmono := keyRank_mono ((S.orderEmbOfFin rfl).monotone hij)
    omega
  have he : j.val + 1 ≤ (E.filter fun a => keyRank a ≤ t).card := by
    rw [← card_sorted_prefix E hE]
    rw [← Fin.card_Iic (b := j)]
    apply Finset.card_le_card
    intro i hi
    have hij := Finset.mem_Iic.mp hi
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, keyRank_mono ((E.orderEmbOfFin hE).monotone hij)⟩
  have hp : (E.filter fun a => keyRank a ≤ t).card ≤
      (S.filter fun a => keyRank a ≤ t).card := by
    simpa only [E, S, endpoint_prefix_card] using h.prefix_le r t
  omega

private theorem matched_order {m : ℕ} {start stop : ι → ℕ}
    (h : EndpointBalance m start stop) (i : ι) :
    start i ≤ stop (matchEndpoints h i) := by
  let x := labelEndpointEquiv m start i
  let y := Equiv.sigmaCongrRight (sortedEndpointEquiv h) x
  have he := (labelEndpointEquiv m stop).apply_symm_apply y
  have hr := congrArg (fun z : Σ r : ℕ, ↥(endpoints m stop r) => keyRank z.2.val) he
  change stop (matchEndpoints h i) = keyRank (sortedEndpointEquiv h x.1 x.2).val at hr
  rw [hr]
  exact sortedEndpoint_order h x.1 x.2

/-- Labels of runs that contain the given rank. -/
def active (start stop : ι → ℕ) (t : ℕ) : Finset ι :=
  Finset.univ.filter fun i => start i ≤ t ∧ t < stop i

omit [LinearOrder ι] in
private theorem card_active_add_ended {start stop : ι → ℕ} (h : ∀ i, start i ≤ stop i)
    (t : ℕ) :
    (active start stop t).card + (Finset.univ.filter fun i => stop i ≤ t).card =
      (Finset.univ.filter fun i => start i ≤ t).card := by
  let s := Finset.univ.filter fun i => start i ≤ t
  have hactive : s.filter (fun i => ¬ stop i ≤ t) = active start stop t := by
    ext i
    simp [s, active]
  have hended : s.filter (fun i => stop i ≤ t) = Finset.univ.filter (fun i => stop i ≤ t) := by
    ext i
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    exact (h i).trans
  rw [← hactive, ← hended, Nat.add_comm]
  exact Finset.card_filter_add_card_filter_not _

omit [LinearOrder ι] in
private theorem card_active_eq {start stop : ι → ℕ} (h : ∀ i, start i ≤ stop i)
    (e : ι ≃ ι) (he : ∀ i, start i ≤ stop (e i)) (t : ℕ) :
    (active start stop t).card = (active start (stop ∘ e) t).card := by
  have hend : (Finset.univ.filter fun i => stop (e i) ≤ t).card =
      (Finset.univ.filter fun i => stop i ≤ t).card := by
    apply Finset.card_equiv e
    intro i
    simp
  have hs := card_active_add_ended h t
  have ht := card_active_add_ended (stop := stop ∘ e) he t
  change (active start (stop ∘ e) t).card + _ = _ at ht
  simp only [Function.comp_apply, hend] at ht
  omega

/-- Rank-labelled vertices of the half-open runs, indexed first by rank. -/
abbrev Vertices (start stop : ι → ℕ) := Σ t : ℕ, ↥(active start stop t)

private def transport {start stop : ι → ℕ} (h : ∀ i, start i ≤ stop i)
    (e : ι ≃ ι) (he : ∀ i, start i ≤ stop (e i)) :
    Vertices start stop ≃ Vertices start (stop ∘ e) :=
  Equiv.sigmaCongrRight fun t =>
    ((active start stop t).orderIsoOfFin rfl).toEquiv.symm.trans
      ((active start (stop ∘ e) t).orderIsoOfFin (card_active_eq h e he t).symm).toEquiv

/-- Index every ranked vertex by its run label and its offset from the start. -/
def offsetsEquiv (start stop : ι → ℕ) :
    Vertices start stop ≃ Σ i : ι, Fin (stop i - start i) where
  toFun x := ⟨x.2.val, ⟨x.1 - start x.2.val, by
    have hx := (Finset.mem_filter.mp x.2.property).2
    omega⟩⟩
  invFun x := ⟨start x.1 + x.2.val, ⟨x.1, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by have hx := x.2.isLt; omega⟩⟩⟩
  left_inv x := by
    have hx := (Finset.mem_filter.mp x.2.property).2
    have ht : start x.2.val + (x.1 - start x.2.val) = x.1 := by omega
    apply Sigma.ext ht
    dsimp only
    refine (Subtype.heq_iff_coe_eq ?_).mpr ?_
    · intro i
      rw [ht]
    · rfl
  right_inv x := by
    refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    dsimp
    omega

/-- Number of packets on the run carrying the matched endpoint. -/
def packetCount {m : ℕ} {start stop : ι → ℕ}
    (h : EndpointBalance m start stop) (i : ι) : ℕ :=
  (stop (matchEndpoints h i) - start i) / m

private theorem packet_length {m : ℕ} {start stop : ι → ℕ}
    (h : EndpointBalance m start stop) (i : ι) :
    packetCount h i * m = stop (matchEndpoints h i) - start i := by
  have hi := matched_order h i
  have hd := (Nat.modEq_iff_dvd' hi).mp (matched_residue h i).symm
  exact Nat.div_mul_cancel hd

/-- Re-pair the endpoints, match active labels in order at each rank, and
split the resulting runs into packets of size `m`. An empty run gives no packets. -/
def packetEquiv {m : ℕ} {start stop : ι → ℕ} (hstart : ∀ i, start i ≤ stop i)
    (h : EndpointBalance m start stop) :
    Vertices start stop ≃ Σ i : ι, Fin (packetCount h i) × Fin m :=
  (transport hstart (matchEndpoints h) (matched_order h)).trans
    ((offsetsEquiv start (stop ∘ matchEndpoints h)).trans (Equiv.sigmaCongrRight fun i =>
      (finCongr (packet_length h i).symm).trans finProdFinEquiv.symm))

/-- The input rank equals the packet base rank plus the offset in its packet. -/
theorem packetEquiv_rank {m : ℕ} {start stop : ι → ℕ} (hstart : ∀ i, start i ≤ stop i)
    (h : EndpointBalance m start stop) (x : Vertices start stop) :
    let y := packetEquiv hstart h x
    x.1 = start y.1 + m * y.2.1.val + y.2.2.val := by
  let z := transport hstart (matchEndpoints h) (matched_order h) x
  let w := offsetsEquiv start (stop ∘ matchEndpoints h) z
  let p := (finCongr (packet_length h w.1).symm) w.2
  let pair := finProdFinEquiv.symm p
  have hp := congrArg Fin.val (finProdFinEquiv.apply_symm_apply p)
  change pair.2.val + m * pair.1.val = x.1 - start w.1 at hp
  have hx : start w.1 ≤ x.1 := (Finset.mem_filter.mp z.2.property).2.1
  change x.1 = start w.1 + m * pair.1.val + pair.2.val
  omega

end D5.S3.Combinatorics.Compositions.PrellbergRankPackets
