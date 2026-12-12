/- GID: D5/S3/Combinatorics/Graph/DegreeSpread/CliqueSchedule
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/DegreeSpread/CliqueSchedule
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cyclic duration orderings and their sequential clique graphs. -/

import D5.S3.FiniteGroups.Hall.PrescribedDifferences
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite
import D5.S3.Combinatorics.Graph.DeletionResilientCliques.ColorableInducedSubgraph
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Order.Interval.Finset.Nat

/-! # Cyclic duration orderings and clique schedules

Hall's prescribed differences order the arrival durations. Each arrival joins the
active clique, then an arrival or a seed retires to preserve its size.
-/

set_option autoImplicit false

namespace CaroZarb.CliqueSchedule

section CyclicOrdering

open scoped BigOperators

/-- The final position in a nonempty cycle. -/
def lastPosition (L : ℕ) (hL : 0 < L) : Fin L :=
  ⟨L - 1, by omega⟩

/-- The remainder of the endpoint of an arrival. -/
def endpointRemainder {L : ℕ} (hL : 0 < L)
    (duration : Fin L → ℕ) (i : Fin L) : Fin L :=
  ⟨(i.val + duration i) % L, Nat.mod_lt _ hL⟩

/-- The number of whole cycles in the endpoint of an arrival. -/
def endpointQuotient {L : ℕ} (duration : Fin L → ℕ) (i : Fin L) : ℕ :=
  (i.val + duration i) / L

private theorem finEquiv_eq_natCast {L : ℕ} [NeZero L] (i : Fin L) :
    ZMod.finEquiv L i = (i.val : ZMod L) := by
  have hval : (ZMod.finEquiv L i).val = i.val := by
    cases L with
    | zero => exact i.elim0
    | succ n => rfl
  rw [← hval, ZMod.natCast_zmod_val]

/-- Hall provides a cyclic ordering of the labelled durations, with a specified label last. -/
private theorem exists_label_order {L d : ℕ} (hL : 0 < L)
    (duration : Fin L → ℕ) (distinguished : Fin L)
    (htotal : (∑ i, duration i) = d * L) :
    ∃ order : Fin L ≃ Fin L,
      order (lastPosition L hL) = distinguished ∧
      Function.Bijective (endpointRemainder hL (duration ∘ order)) := by
  classical
  let : NeZero L := ⟨Nat.ne_of_gt hL⟩
  let labels := finCongr (Nat.card_zmod L)
  let r : Fin (Nat.card (ZMod L)) → ZMod L := fun i => (duration (labels i) : ZMod L)
  have hr : (∑ i, r i) = 0 := by
    calc
      (∑ i, r i) = ∑ i : Fin L, (duration i : ZMod L) :=
        labels.sum_comp (fun i => (duration i : ZMod L))
      _ = 0 := by
        rw [← Nat.cast_sum, htotal, Nat.cast_mul, ZMod.natCast_self, mul_zero]
  obtain ⟨numbering, hnumbering⟩ :=
    (D5.S3.FiniteGroups.Hall.PrescribedDifferences.numbering_iff_sum_eq_zero
      (ZMod L) r).2 hr
  let x := labels.symm.trans numbering
  have hx : Function.Bijective (fun i : Fin L => x i + (duration i : ZMod L)) := by
    simpa [x, r, Function.comp_def] using hnumbering.comp labels.symm.bijective
  let residue := (ZMod.finEquiv L).toEquiv
  let shift := residue (lastPosition L hL) - x distinguished
  let translate := Equiv.addRight shift
  let position := x.trans translate
  have hposition : position distinguished = residue (lastPosition L hL) := by
    change x distinguished + (residue (lastPosition L hL) - x distinguished) = _
    abel
  have hy : Function.Bijective (fun i : Fin L => position i + (duration i : ZMod L)) := by
    convert translate.bijective.comp hx using 1
    funext i
    change (x i + shift) + (duration i : ZMod L) =
      (x i + (duration i : ZMod L)) + shift
    abel
  let order := residue.trans position.symm
  have horder (i : Fin L) : position (order i) = residue i :=
    position.apply_symm_apply (residue i)
  refine ⟨order, position.injective ((horder _).trans hposition.symm), ?_⟩
  have hremainder (i : Fin L) :
      endpointRemainder hL (duration ∘ order) i =
        residue.symm (position (order i) + (duration (order i) : ZMod L)) := by
    apply residue.injective
    rw [Equiv.apply_symm_apply, horder]
    change ZMod.finEquiv L (endpointRemainder hL (duration ∘ order) i) =
      ZMod.finEquiv L i + (duration (order i) : ZMod L)
    rw [finEquiv_eq_natCast, finEquiv_eq_natCast]
    change (((i.val + duration (order i)) % L : ℕ) : ZMod L) = _
    rw [ZMod.natCast_mod, Nat.cast_add]
  rw [show endpointRemainder hL (duration ∘ order) =
    residue.symm ∘ (fun i => position i + (duration i : ZMod L)) ∘ order from
    funext hremainder]
  exact residue.symm.bijective.comp (hy.comp order.bijective)

/-- The total quotient is the total duration divided by the cycle length. -/
private theorem sum_endpointQuotient {L d : ℕ} (hL : 0 < L) (duration : Fin L → ℕ)
    (htotal : (∑ i, duration i) = d * L)
    (hperm : Function.Bijective (endpointRemainder hL duration)) :
    (∑ i, endpointQuotient duration i) = d := by
  have hremainder :
      (∑ i, (endpointRemainder hL duration i).val) = ∑ i : Fin L, i.val :=
    hperm.sum_comp Fin.val
  have hsplit :
      (∑ i : Fin L, i.val) + d * L =
        (∑ i : Fin L, i.val) + L * (∑ i, endpointQuotient duration i) := by
    calc
      (∑ i : Fin L, i.val) + d * L = ∑ i : Fin L, (i.val + duration i) := by
        rw [Finset.sum_add_distrib, htotal]
      _ = ∑ i : Fin L, ((endpointRemainder hL duration i).val +
          L * endpointQuotient duration i) :=
        Finset.sum_congr rfl (fun i _ => (Nat.mod_add_div (i.val + duration i) L).symm)
      _ = (∑ i : Fin L, i.val) + L * (∑ i, endpointQuotient duration i) := by
        rw [Finset.sum_add_distrib, hremainder, Finset.mul_sum]
  have hmul := Nat.add_left_cancel hsplit
  rw [Nat.mul_comm d L] at hmul
  exact mul_left_cancel₀ (Nat.ne_of_gt hL) hmul.symm

/-- A positive quotient contributes at least one unit to the quotient sum. -/
private theorem card_positive_endpointQuotient_le_sum {L : ℕ} (duration : Fin L → ℕ) :
    (Finset.univ.filter fun i => 0 < endpointQuotient duration i).card ≤
      ∑ i, endpointQuotient duration i := by
  let wrapped := Finset.univ.filter fun i => 0 < endpointQuotient duration i
  change wrapped.card ≤ _
  calc
    wrapped.card = ∑ _i ∈ wrapped, (1 : ℕ) := Finset.card_eq_sum_ones wrapped
    _ ≤ ∑ i ∈ wrapped, endpointQuotient duration i :=
      Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)
    _ ≤ ∑ i, endpointQuotient duration i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

/-- One labelled ordering satisfies all the cyclic arithmetic and wrapper bounds. -/
theorem exists_label_order_with_wrapper_bound {L d : ℕ} (hL : 0 < L)
    (duration : Fin L → ℕ) (distinguished : Fin L)
    (htotal : (∑ i, duration i) = d * L) :
    ∃ order : Fin L ≃ Fin L,
      order (lastPosition L hL) = distinguished ∧
      Function.Bijective (endpointRemainder hL (duration ∘ order)) ∧
      (∑ i, endpointQuotient (duration ∘ order) i) = d ∧
      (Finset.univ.filter fun i => 0 < endpointQuotient (duration ∘ order) i).card ≤ d := by
  obtain ⟨order, hlast, hperm⟩ := exists_label_order hL duration distinguished htotal
  have htotal' : (∑ i, (duration ∘ order) i) = d * L :=
    (order.sum_comp duration).trans htotal
  have hsum := sum_endpointQuotient hL (duration ∘ order) htotal' hperm
  exact ⟨order, hlast, hperm, hsum,
    (card_positive_endpointQuotient_le_sum (duration ∘ order)).trans_eq hsum⟩

/-- A positive duration at the final position accounts for one of the wrapped positions. -/
theorem card_other_wrapped_le {L d : ℕ} (hL : 0 < L) (duration : Fin L → ℕ)
    (hlast : 0 < duration (lastPosition L hL))
    (hwrapped : (Finset.univ.filter fun i => 0 < endpointQuotient duration i).card ≤ d) :
    ((Finset.univ.filter fun i => 0 < endpointQuotient duration i).erase
      (lastPosition L hL)).card ≤ d - 1 := by
  have hendpoint : L ≤ (lastPosition L hL).val + duration (lastPosition L hL) := by
    change L ≤ L - 1 + duration (lastPosition L hL)
    omega
  have hmem : lastPosition L hL ∈
      Finset.univ.filter (fun i => 0 < endpointQuotient duration i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.div_pos hendpoint hL⟩
  rw [Finset.card_erase_of_mem hmem]
  exact Nat.sub_le_sub_right hwrapped _

/-- The steps strictly before a cut in the schedule. -/
private def stepsBefore (L cut : ℕ) : Finset (Fin L) :=
  Finset.univ.filter (fun i : Fin L => i.val < cut)

/-- The vertices present before a cut, less the vertices already retired. -/
def activeBefore {L d : ℕ} (retire : Fin L → Fin d ⊕ Fin L)
    (cut : ℕ) : Finset (Fin d ⊕ Fin L) :=
  (Finset.univ.disjSum (stepsBefore L cut)) \ (stepsBefore L cut).image retire

/-- One distinct, already present retirement per arrival preserves the width. -/
theorem card_activeBefore {L d : ℕ} (retire : Fin L → Fin d ⊕ Fin L)
    (hinj : Function.Injective retire)
    (hpresent : ∀ (step i : Fin L), retire step = .inr i → i.val ≤ step.val)
    (cut : ℕ) : (activeBefore retire cut).card = d := by
  have hsubset : (stepsBefore L cut).image retire ⊆
      (Finset.univ : Finset (Fin d)).disjSum (stepsBefore L cut) := by
    intro v hv
    obtain ⟨step, hstep, rfl⟩ := Finset.mem_image.mp hv
    cases hretire : retire step with
    | inl seed => simp
    | inr i =>
      apply Finset.inr_mem_disjSum.mpr
      have hcut : step.val < cut := (Finset.mem_filter.mp hstep).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpresent step i hretire).trans_lt hcut⟩
  rw [activeBefore, Finset.card_sdiff_of_subset hsubset, Finset.card_disjSum,
    Finset.card_image_of_injective _ hinj, Finset.card_fin]
  omega

/-- The distinct initial vertices that impersonate wrapped retirements are assigned
    by an embedding of the wrapped positions into the seed clique. -/
private def retireByPosition {L d : ℕ} (duration : Fin L → ℕ)
    (seed : {i : Fin L // 0 < endpointQuotient duration i} ↪ Fin d)
    (i : Fin L) : Fin d ⊕ Fin L :=
  if wrapped : 0 < endpointQuotient duration i then .inl (seed ⟨i, wrapped⟩) else .inr i

private theorem retireByPosition_injective {L d : ℕ} (duration : Fin L → ℕ)
    (seed : {i : Fin L // 0 < endpointQuotient duration i} ↪ Fin d) :
    Function.Injective (retireByPosition duration seed) := by
  intro i j hij
  unfold retireByPosition at hij
  split at hij <;> split at hij
  · exact congrArg Subtype.val (seed.injective (Sum.inl.inj hij))
  · cases hij
  · cases hij
  · exact Sum.inr.inj hij

/-- The arrival at position `i` retires at its actual endpoint if it falls within
    the schedule. When its endpoint wraps around, a seed retires in its place. -/
private theorem exists_expiry_schedule {L d : ℕ} (hL : 0 < L) (duration : Fin L → ℕ)
    (hperm : Function.Bijective (endpointRemainder hL duration))
    (hwrapped : (Finset.univ.filter fun i => 0 < endpointQuotient duration i).card ≤ d) :
    ∃ retire : Fin L → Fin d ⊕ Fin L,
      Function.Injective retire ∧
      (∀ (step i : Fin L), retire step = .inr i ↔ step.val = i.val + duration i) ∧
      (∀ cut : ℕ, (activeBefore retire cut).card = d) := by
  classical
  let Wrapped := {i : Fin L // 0 < endpointQuotient duration i}
  have hcard : Fintype.card Wrapped ≤ d := by
    simpa only [Wrapped, Fintype.card_subtype] using hwrapped
  let seed : Wrapped ↪ Fin d :=
    (Fintype.equivFin Wrapped).toEmbedding.trans (Fin.castLEEmb hcard)
  let ends := Equiv.ofBijective (endpointRemainder hL duration) hperm
  let retire : Fin L → Fin d ⊕ Fin L := retireByPosition duration seed ∘ ends.symm
  have hinj := (retireByPosition_injective duration seed).comp ends.symm.injective
  have hend (step i : Fin L) : retire step = .inr i ↔ step.val = i.val + duration i := by
    have hr (j : Fin L) : (ends j).val = (j.val + duration j) % L := rfl
    constructor
    · intro h
      change retireByPosition duration seed (ends.symm step) = .inr i at h
      unfold retireByPosition at h
      split at h
      · cases h
      · rename_i hwrap
        have hi : ends.symm step = i := Sum.inr.inj h
        have hstep : ends i = step := by rw [← hi, ends.apply_symm_apply]
        rw [hi, Nat.not_lt] at hwrap
        have hlt : i.val + duration i < L :=
          (Nat.div_eq_zero_iff_lt hL).mp (Nat.eq_zero_of_le_zero hwrap)
        rw [← hstep, hr, Nat.mod_eq_of_lt hlt]
    · intro h
      have hlt : i.val + duration i < L := h ▸ step.isLt
      have hstep : ends i = step :=
        Fin.ext ((hr i).trans ((Nat.mod_eq_of_lt hlt).trans h.symm))
      have hi : ends.symm step = i := by rw [← hstep, ends.symm_apply_apply]
      have hq : endpointQuotient duration i = 0 := (Nat.div_eq_zero_iff_lt hL).mpr hlt
      change retireByPosition duration seed (ends.symm step) = .inr i
      rw [hi]
      simp [retireByPosition, hq]
  exact ⟨retire, hinj, hend, card_activeBefore retire hinj (fun step i h => by
    rw [(hend step i).mp h]
    exact Nat.le_add_right _ _)⟩

/-- An arrival is active precisely after its birth and up to and including its
    endpoint, at every cut within the finite schedule. -/
private theorem arrival_mem_activeBefore_iff {L d : ℕ} (duration : Fin L → ℕ)
    (retire : Fin L → Fin d ⊕ Fin L)
    (hexpiry : ∀ (step i : Fin L), retire step = .inr i ↔ step.val = i.val + duration i)
    (i : Fin L) {cut : ℕ} (hcut : cut ≤ L) :
    Sum.inr i ∈ activeBefore retire cut ↔ i.val < cut ∧ cut ≤ i.val + duration i := by
  have hretired :
      Sum.inr i ∈ (stepsBefore L cut).image retire ↔ i.val + duration i < cut := by
    constructor
    · intro h
      obtain ⟨step, hstep, hi⟩ := Finset.mem_image.mp h
      rw [← (hexpiry step i).mp hi]
      exact (Finset.mem_filter.mp hstep).2
    · intro h
      let step : Fin L := ⟨i.val + duration i, h.trans_le hcut⟩
      exact Finset.mem_image.mpr
        ⟨step, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, (hexpiry step i).mpr rfl⟩
  rw [activeBefore, Finset.mem_sdiff, Finset.inr_mem_disjSum, hretired]
  simp [stepsBefore]

end CyclicOrdering

open ColorableInducedSubgraph (earlierNeighbors)

variable {L d : ℕ}

private theorem arrival_lt_of_mem_activeBefore (retire : Fin L → Fin d ⊕ Fin L)
    {i : Fin L} {cut : ℕ} (hi : Sum.inr i ∈ activeBefore retire cut) :
    i.val < cut := by
  rw [activeBefore, Finset.mem_sdiff, Finset.inr_mem_disjSum,
    stepsBefore, Finset.mem_filter] at hi
  exact hi.1.2

/-- The seeds precede the arrivals, whose positions follow the schedule. -/
def schedulePosition : Fin d ⊕ Fin L → ℕ
  | .inl seed => seed.val
  | .inr i => d + i.val

/-- The seeds form a clique. Each arrival adds an edge to every vertex active at its birth. -/
def scheduleGraph (retire : Fin L → Fin d ⊕ Fin L) : SimpleGraph (Fin d ⊕ Fin L) where
  Adj
    | .inl a, .inl b => a ≠ b
    | .inl a, .inr j => Sum.inl a ∈ activeBefore retire j.val
    | .inr i, .inl b => Sum.inl b ∈ activeBefore retire i.val
    | .inr i, .inr j =>
      Sum.inr i ∈ activeBefore retire j.val ∨ Sum.inr j ∈ activeBefore retire i.val
  symm := ⟨by
    intro v w h
    cases v <;> cases w
    · exact fun heq => h heq.symm
    · exact h
    · exact h
    · exact Or.symm h⟩
  loopless := ⟨by
    intro v
    cases v with
    | inl seed => exact fun h => h rfl
    | inr i =>
      intro h
      have hn : Sum.inr i ∉ activeBefore retire i.val :=
        fun hi => (Nat.lt_irrefl i.val) (arrival_lt_of_mem_activeBefore retire hi)
      exact Or.elim h hn hn⟩

instance (retire : Fin L → Fin d ⊕ Fin L) : DecidableRel (scheduleGraph retire).Adj
  | .inl a, .inl b => inferInstanceAs (Decidable (a ≠ b))
  | .inl a, .inr j => inferInstanceAs (Decidable (Sum.inl a ∈ activeBefore retire j.val))
  | .inr i, .inl b => inferInstanceAs (Decidable (Sum.inl b ∈ activeBefore retire i.val))
  | .inr i, .inr j => inferInstanceAs (Decidable
      (Sum.inr i ∈ activeBefore retire j.val ∨ Sum.inr j ∈ activeBefore retire i.val))

theorem scheduleGraph_adj_seed_seed_iff (retire : Fin L → Fin d ⊕ Fin L)
    (a b : Fin d) : (scheduleGraph retire).Adj (.inl a) (.inl b) ↔ a ≠ b :=
  Iff.rfl

private theorem scheduleGraph_adj_arrival_iff_of_lt (retire : Fin L → Fin d ⊕ Fin L)
    {i j : Fin L} (hij : i.val < j.val) :
    (scheduleGraph retire).Adj (.inr i) (.inr j) ↔
      Sum.inr i ∈ activeBefore retire j.val := by
  change (Sum.inr i ∈ activeBefore retire j.val ∨ Sum.inr j ∈ activeBefore retire i.val) ↔ _
  exact or_iff_left (fun hj =>
    (Nat.lt_asymm hij) (arrival_lt_of_mem_activeBefore retire hj))

/-- An arrival's neighbors among the vertices preceding it are exactly the active finset. -/
theorem scheduleGraph_earlierNeighbors (retire : Fin L → Fin d ⊕ Fin L) (i : Fin L) :
    earlierNeighbors (scheduleGraph retire) schedulePosition (.inr i) =
      activeBefore retire i.val := by
  ext v
  rw [earlierNeighbors, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  cases v with
  | inl seed =>
    change (Sum.inl seed ∈ activeBefore retire i.val ∧ seed.val < d + i.val) ↔ _
    exact and_iff_left (seed.isLt.trans_le (Nat.le_add_right _ _))
  | inr j =>
    change ((scheduleGraph retire).Adj (.inr i) (.inr j) ∧ d + j.val < d + i.val) ↔ _
    constructor
    · rintro ⟨hadj, hbefore⟩
      have hji : j.val < i.val := by omega
      exact (scheduleGraph_adj_arrival_iff_of_lt retire hji).mp hadj.symm
    · intro hj
      have hji := arrival_lt_of_mem_activeBefore retire hj
      exact ⟨Or.inr hj, by omega⟩

private theorem mem_activeBefore_of_mem_of_le (retire : Fin L → Fin d ⊕ Fin L)
    {v : Fin d ⊕ Fin L} {first cut : ℕ} (hfirst : first ≤ cut)
    (hborn : v ∈ (Finset.univ : Finset (Fin d)).disjSum (stepsBefore L first))
    (hv : v ∈ activeBefore retire cut) : v ∈ activeBefore retire first := by
  have hsteps : stepsBefore L first ⊆ stepsBefore L cut := by
    intro step hstep
    simp only [stepsBefore, Finset.mem_filter, Finset.mem_univ, true_and] at hstep ⊢
    exact hstep.trans_le hfirst
  rw [activeBefore, Finset.mem_sdiff] at hv ⊢
  exact ⟨hborn, fun h => hv.2 (Finset.image_subset_image hsteps h)⟩

/-- Each active finset is a clique. An older vertex still active at the cut
was already active immediately before the newer vertex arrived. -/
theorem scheduleGraph_activeBefore_isClique (retire : Fin L → Fin d ⊕ Fin L) (cut : ℕ) :
    (scheduleGraph retire).IsClique (activeBefore retire cut : Set (Fin d ⊕ Fin L)) := by
  intro v hv w hw hne
  change v ∈ activeBefore retire cut at hv
  change w ∈ activeBefore retire cut at hw
  cases v with
  | inl a =>
    cases w with
    | inl b =>
      exact (scheduleGraph_adj_seed_seed_iff retire a b).mpr
        (fun h => hne (congrArg Sum.inl h))
    | inr j =>
      change Sum.inl a ∈ activeBefore retire j.val
      exact mem_activeBefore_of_mem_of_le retire (arrival_lt_of_mem_activeBefore retire hw).le
        (Finset.inl_mem_disjSum.mpr (Finset.mem_univ a)) hv
  | inr i =>
    cases w with
    | inl b =>
      change Sum.inl b ∈ activeBefore retire i.val
      exact mem_activeBefore_of_mem_of_le retire (arrival_lt_of_mem_activeBefore retire hv).le
        (Finset.inl_mem_disjSum.mpr (Finset.mem_univ b)) hw
    | inr j =>
      have hij : i ≠ j := fun h => hne (congrArg Sum.inr h)
      rcases lt_or_gt_of_ne hij with hbefore | hbefore
      · exact (scheduleGraph_adj_arrival_iff_of_lt retire hbefore).mpr
          (mem_activeBefore_of_mem_of_le retire (arrival_lt_of_mem_activeBefore retire hw).le
            (Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbefore⟩)) hv)
      · exact ((scheduleGraph_adj_arrival_iff_of_lt retire hbefore).mpr
          (mem_activeBefore_of_mem_of_le retire (arrival_lt_of_mem_activeBefore retire hv).le
            (Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hbefore⟩))
            hw)).symm

/-- The last arrival has exactly its earlier neighbors. -/
theorem scheduleGraph_degree_last (retire : Fin L → Fin d ⊕ Fin L) (hL : 0 < L)
    (hwidth : (activeBefore retire (lastPosition L hL).val).card = d) :
    (scheduleGraph retire).degree (.inr (lastPosition L hL)) = d := by
  let i := lastPosition L hL
  have hneighbors :
      earlierNeighbors (scheduleGraph retire) schedulePosition (.inr i) =
        (scheduleGraph retire).neighborFinset (.inr i) := by
    ext v
    simp only [earlierNeighbors, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    refine ⟨And.left, fun hadj => ⟨hadj, ?_⟩⟩
    cases v with
    | inl seed =>
      exact seed.isLt.trans_le (Nat.le_add_right d i.val)
    | inr j =>
      have hjLt := j.isLt
      have hjNe : j.val ≠ i.val := fun heq =>
        hadj.ne (congrArg Sum.inr (Fin.ext heq.symm))
      have hiVal : i.val = L - 1 := rfl
      change d + j.val < d + i.val
      omega
  change (scheduleGraph retire).degree (.inr i) = d
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hneighbors, scheduleGraph_earlierNeighbors]
  exact hwidth

section Degree

variable (duration : Fin L → ℕ) (retire : Fin L → Fin d ⊕ Fin L)
  (hexpiry : ∀ (step i : Fin L), retire step = .inr i ↔ step.val = i.val + duration i)

include hexpiry

/-- The later neighbors of an arrival run through its expiry step, truncated at the last step. -/
private theorem scheduleGraph_degree_arrival (i : Fin L)
    (hwidth : (activeBefore retire i.val).card = d) :
    (scheduleGraph retire).degree (.inr i) = d + min (duration i) (L - 1 - i.val) := by
  let later : Finset (Fin L) :=
    Finset.univ.filter fun j => i.val < j.val ∧ j.val ≤ i.val + duration i
  let laterVertices : Finset (Fin d ⊕ Fin L) := (∅ : Finset (Fin d)).disjSum later
  have mem_later (j : Fin L) : j ∈ later ↔ i.val < j.val ∧ j.val ≤ i.val + duration i := by
    simp [later]
  have hdisjoint : Disjoint (activeBefore retire i.val) laterVertices := by
    apply Finset.disjoint_left.mpr
    intro v hv hlater
    cases v with
    | inl seed =>
      have hempty : seed ∈ (∅ : Finset (Fin d)) := Finset.inl_mem_disjSum.mp hlater
      exact Finset.notMem_empty seed hempty
    | inr j =>
      have hj : j ∈ later := Finset.inr_mem_disjSum.mp hlater
      exact (Nat.lt_asymm ((mem_later j).mp hj).1) (arrival_lt_of_mem_activeBefore retire hv)
  have hneighbors :
      (scheduleGraph retire).neighborFinset (.inr i) =
        (activeBefore retire i.val).disjUnion laterVertices hdisjoint := by
    ext v
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_disjUnion]
    cases v with
    | inl seed =>
      change Sum.inl seed ∈ activeBefore retire i.val ↔
        Sum.inl seed ∈ activeBefore retire i.val ∨
          Sum.inl seed ∈ (∅ : Finset (Fin d)).disjSum later
      simp only [Finset.inl_mem_disjSum, Finset.notMem_empty, or_false]
    | inr j =>
      change (Sum.inr i ∈ activeBefore retire j.val ∨ Sum.inr j ∈ activeBefore retire i.val) ↔
        Sum.inr j ∈ activeBefore retire i.val ∨
          Sum.inr j ∈ (∅ : Finset (Fin d)).disjSum later
      rw [Finset.inr_mem_disjSum, mem_later,
        ← arrival_mem_activeBefore_iff duration retire hexpiry i j.isLt.le]
      exact or_comm
  have hinterval :
      later.card = (Finset.Ioc i.val (min (i.val + duration i) (L - 1))).card := by
    refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
    · intro j hj
      obtain ⟨hbefore, hend⟩ := (mem_later j).mp hj
      have hjL := j.isLt
      exact Finset.mem_Ioc.mpr ⟨hbefore, le_min hend (by omega)⟩
    · intro j _ k _ heq
      exact Fin.ext heq
    · intro j hj
      obtain ⟨hbefore, hbound⟩ := Finset.mem_Ioc.mp hj
      obtain ⟨hend, hlast⟩ := le_min_iff.mp hbound
      have hiL := i.isLt
      let k : Fin L := ⟨j, by omega⟩
      exact ⟨k, (mem_later k).mpr ⟨hbefore, hend⟩, rfl⟩
  have hcount : later.card = min (duration i) (L - 1 - i.val) := by
    rw [hinterval, Nat.card_Ioc]
    by_cases hend : i.val + duration i ≤ L - 1
    · rw [min_eq_left hend, min_eq_left (show duration i ≤ L - 1 - i.val by omega)]
      omega
    · rw [min_eq_right (show L - 1 ≤ i.val + duration i by omega),
        min_eq_right (show L - 1 - i.val ≤ duration i by omega)]
  change ((scheduleGraph retire).neighborFinset (.inr i)).card = _
  rw [hneighbors, Finset.card_disjUnion, hwidth]
  change d + ((∅ : Finset (Fin d)).disjSum later).card = _
  rw [Finset.card_disjSum, Finset.card_empty, zero_add, hcount]

/-- An unwrapped arrival realizes its entire scheduled duration. -/
theorem scheduleGraph_degree_unwrapped (i : Fin L)
    (hwidth : (activeBefore retire i.val).card = d)
    (hunwrapped : endpointQuotient duration i = 0) :
    (scheduleGraph retire).degree (.inr i) = d + duration i := by
  have hL : 0 < L := (Nat.zero_le i.val).trans_lt i.isLt
  have hend : i.val + duration i < L := (Nat.div_eq_zero_iff_lt hL).mp hunwrapped
  rw [scheduleGraph_degree_arrival duration retire hexpiry i hwidth,
    min_eq_left (show duration i ≤ L - 1 - i.val by omega)]

end Degree

/-- Realize any ordered duration schedule with a permutation of endpoint remainders
and enough seeds for its wrapped retirements. -/
theorem exists_schedule_graph (hL : 0 < L) (duration : Fin L → ℕ)
    (hperm : Function.Bijective (endpointRemainder hL duration))
    (hwrapped : (Finset.univ.filter fun i => 0 < endpointQuotient duration i).card ≤ d) :
    ∃ retire : Fin L → Fin d ⊕ Fin L,
      Function.Injective retire ∧
      (∀ (step i : Fin L), retire step = .inr i ↔ step.val = i.val + duration i) ∧
      (∀ cut, (activeBefore retire cut).card = d ∧
        (scheduleGraph retire).IsClique (activeBefore retire cut : Set (Fin d ⊕ Fin L))) ∧
      (∀ i, earlierNeighbors (scheduleGraph retire) schedulePosition (.inr i) =
        activeBefore retire i.val) ∧
      (∀ i, (scheduleGraph retire).degree (.inr i) =
        d + min (duration i) (L - 1 - i.val)) := by
  obtain ⟨retire, hinj, hexpiry, hwidth⟩ := exists_expiry_schedule hL duration hperm hwrapped
  exact ⟨retire, hinj, hexpiry,
    fun cut => ⟨hwidth cut, scheduleGraph_activeBefore_isClique retire cut⟩,
    scheduleGraph_earlierNeighbors retire,
    fun i => scheduleGraph_degree_arrival duration retire hexpiry i (hwidth i.val)⟩

end CaroZarb.CliqueSchedule
