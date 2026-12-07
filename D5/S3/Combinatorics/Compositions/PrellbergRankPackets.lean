/- GID: D5/S3/Combinatorics/Compositions/PrellbergRankPackets
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Compositions/PrellbergRankPackets
   mirror-E: none(waiver:explicit-weight-partition)
   anchors: [lake/module/D5.S3.Combinatorics.Compositions.PrellbergSevenPart]
   utility: none
   digest: Ordered endpoint matching and rank-preserving packet transport for labeled intervals. -/

import D5.S3.Combinatorics.Compositions.PrellbergSevenPart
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

section SixPart

open Polynomial
open PrellbergFourPart (series series_mul_step)
open PrellbergSevenPart (Composition Point compositionEquiv gauss_lattice)
open CylindricPartition.LiUncuDefs (gauss)

variable {n : ℕ} {start stop : ι → ℕ}

/-- The cut partition needed for the six-part statistic. The first summand
indexes the correction by its anchor and offset. The second summand records
the rank and label of a residual vertex. For maximal runs along the fifth
cut, the intended labels are their first cut tuples in lexicographic order. -/
structure CutPartition (n : ℕ) (start stop : ι → ℕ) where
  classify : Point 5 (n - 6) ≃
    ((Fin ((n - 6) / 3 + 1) × Fin (n + 1)) ⊕ Vertices start stop)
  rank_eq : ∀ p, (∑ i, p.val i) =
    match classify p with
    | .inl (anchor, offset) => 3 * anchor.val + offset.val
    | .inr v => v.1

private abbrev PacketLabels {n : ℕ} (h : EndpointBalance 6 start stop) :=
  (Fin ((n - 6) / 3 + 1) × Fin (n + 1)) ⊕ (Σ i : ι, Fin (packetCount h i) × Fin 6)

private def packetize (cuts : CutPartition n start stop)
    (hstart : ∀ i, start i ≤ stop i) (h : EndpointBalance 6 start stop) :
    Point 5 (n - 6) ≃ PacketLabels (n := n) h :=
  cuts.classify.trans (Equiv.sumCongr (Equiv.refl _) (packetEquiv hstart h))

private def exponent {h : EndpointBalance 6 start stop} (a b : ℕ) :
    PacketLabels (n := n) h → ℕ
  | .inl (anchor, offset) => 3 * anchor.val + offset.val * a
  | .inr ⟨label, packet, offset⟩ => start label + 6 * packet.val + offset.val * b

/-- The statistic obtained from the correction offsets and re-paired residual
packets. It acts on the ordered positive parts via their weak cuts. -/
def sixPartStatistic (hn : 6 ≤ n) (cuts : CutPartition n start stop)
    (hstart : ∀ i, start i ≤ stop i) (h : EndpointBalance 6 start stop) :
    Composition 5 n → ℕ :=
  fun p => exponent 6 (n + 1) (packetize cuts hstart h (compositionEquiv hn p))

private theorem rank_packetize (cuts : CutPartition n start stop)
    (hstart : ∀ i, start i ≤ stop i) (h : EndpointBalance 6 start stop)
    (p : Point 5 (n - 6)) :
    (∑ i, p.val i) = exponent 1 1 (packetize cuts hstart h p) := by
  rw [cuts.rank_eq p]
  cases hp : cuts.classify p with
  | inl v => simp [packetize, hp, exponent]
  | inr v =>
    simpa [packetize, hp, exponent] using packetEquiv_rank hstart h v

/-- The rank census of the first vertices of the residual packets. -/
noncomputable def packetStarts (h : EndpointBalance 6 start stop) : ℤ[X] :=
  ∑ i : ι, ∑ j : Fin (packetCount h i), X ^ (start i + 6 * j.val)

private theorem sum_exponents (n : ℕ) (h : EndpointBalance 6 start stop) (a b : ℕ) :
    (∑ v : PacketLabels (n := n) h, (X : ℤ[X]) ^ exponent a b v) =
      series ((n - 6) / 3 + 1) 3 * series (n + 1) a +
        packetStarts h * series 6 b := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sigma]
  congr 1
  · simp only [series, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [exponent, Finset.mul_sum, pow_add, Nat.mul_comm 3]
  · simp only [packetStarts, Finset.sum_mul, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [exponent, series, Finset.mul_sum, pow_add]

private theorem transport_series (C : ℕ) :
    series 6 1 * series C 6 = series C 1 * series 6 C := by
  have hX : (X : ℤ[X]) ≠ 1 := by simpa only [C_1] using X_ne_C (1 : ℤ)
  apply mul_right_cancel₀ (sub_ne_zero.mpr hX)
  calc
    _ = series C 6 * (series 6 1 * (X ^ 1 - 1)) := by rw [pow_one]; ac_rfl
    _ = X ^ (C * 6) - 1 := by rw [series_mul_step, Nat.mul_one, series_mul_step]
    _ = series 6 C * (series C 1 * (X ^ 1 - 1)) := by
      rw [series_mul_step, Nat.mul_one, series_mul_step, Nat.mul_comm C]
    _ = _ := by rw [pow_one]; ac_rfl

private theorem gauss_one_series (j : ℕ) : gauss j 1 = series j 1 := by
  induction j with
  | zero => simp [gauss, series]
  | succ j ih =>
    rw [gauss, ih]
    simp [gauss, series, Fin.sum_univ_castSucc]

private theorem correction_series (hn : 6 ≤ n) :
    (gauss (n / 3 - 1) 1).comp (X ^ 3) = series ((n - 6) / 3 + 1) 3 := by
  rw [gauss_one_series, show n / 3 - 1 = (n - 6) / 3 + 1 by omega]
  simp only [series, Nat.mul_one]
  change (compRingHom ((X : ℤ[X]) ^ 3)) (∑ i : Fin ((n - 6) / 3 + 1), X ^ i.val) = _
  simp only [map_sum, map_pow]
  apply Finset.sum_congr rfl
  intro i _
  change ((X : ℤ[X]).comp (X ^ 3)) ^ i.val = X ^ (i.val * 3)
  rw [X_comp, ← pow_mul, Nat.mul_comm]

/-- Conditional on the cut partition and endpoint balance, the correction
contributes `[C]_(q^6) A` and the residual packets contribute `[6]_(q^C) H`,
with `C = n + 1`. When `Nat.gcd n 6 = 3`, the divisor-three Gaussian
polynomial `A` is the Möbius correction in Prellberg's equation (2).
The last equality gives the defining quotient for `R_(n,6)`. -/
theorem sixPart_identity (hn : 6 ≤ n) (cuts : CutPartition n start stop)
    (hstart : ∀ i, start i ≤ stop i) (h : EndpointBalance 6 start stop) :
    let A := (gauss (n / 3 - 1) 1).comp (X ^ 3)
    let H := packetStarts h
    gauss (n - 1) 5 = A * series (n + 1) 1 + H * series 6 1 ∧
    (∑ p : Composition 5 n, (X : ℤ[X]) ^ sixPartStatistic hn cuts hstart h p) =
      A * series (n + 1) 6 + H * series 6 (n + 1) ∧
    series 6 1 * (∑ p : Composition 5 n, (X : ℤ[X]) ^ sixPartStatistic hn cuts hstart h p) =
      gauss (n - 1) 5 * series 6 (n + 1) := by
  have hraw : gauss (n - 1) 5 =
      series ((n - 6) / 3 + 1) 3 * series (n + 1) 1 + packetStarts h * series 6 1 := by
    calc
      _ = ∑ p : Point 5 (n - 6), (X : ℤ[X]) ^ (∑ i, p.val i) := by
        rw [show n - 1 = (n - 6) + 5 by omega]
        exact gauss_lattice 5 (n - 6)
      _ = ∑ v : PacketLabels (n := n) h, (X : ℤ[X]) ^ exponent 1 1 v := by
        simp_rw [rank_packetize cuts hstart h]
        exact (packetize cuts hstart h).sum_comp (fun v => (X : ℤ[X]) ^ exponent 1 1 v)
      _ = _ := sum_exponents n h 1 1
  have hstat : (∑ p : Composition 5 n, (X : ℤ[X]) ^ sixPartStatistic hn cuts hstart h p) =
      series ((n - 6) / 3 + 1) 3 * series (n + 1) 6 + packetStarts h * series 6 (n + 1) := by
    exact (((compositionEquiv hn).trans (packetize cuts hstart h)).sum_comp
      (fun v => (X : ℤ[X]) ^ exponent 6 (n + 1) v)).trans (sum_exponents n h 6 (n + 1))
  have hcorrection := correction_series hn
  dsimp only
  rw [hcorrection]
  refine ⟨hraw, hstat, ?_⟩
  rw [hraw, hstat]
  calc
    _ = series ((n - 6) / 3 + 1) 3 * (series 6 1 * series (n + 1) 6) +
        packetStarts h * series 6 1 * series 6 (n + 1) := by ring
    _ = _ := by rw [transport_series]; ring

end SixPart

end D5.S3.Combinatorics.Compositions.PrellbergRankPackets
