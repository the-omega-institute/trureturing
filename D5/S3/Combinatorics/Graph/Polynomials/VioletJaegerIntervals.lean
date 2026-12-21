/- GID: D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Nearest points and ordered activity intervals for reciprocal unit exchanges. -/

module

import D5.S3.Combinatorics.Graph.Polynomials.VioletJaegerActivities
import Mathlib.Tactic

/-! # Nearest points and activity intervals for violet Jaeger trees -/

namespace D5.S3.Combinatorics.Graph.Polynomials.VioletJaegerIntervals

open D5.S3.Combinatorics.Matroids.Polymatroids.PartitionCountExchange (transfer)

variable {L : Type*} [Fintype L] [DecidableEq L]

private def SymmetricExchange (H : Set (L → ℤ)) : Prop :=
  ∀ ⦃x y⦄, x ∈ H → y ∈ H → ∀ ⦃i⦄, y i < x i →
    ∃ j, x j < y j ∧ transfer x i j ∈ H ∧ transfer y j i ∈ H

private def distance (c x : L → ℤ) : ℤ :=
  ∑ i, |x i - c i|

private def IsNearest (H : Set (L → ℤ)) (c x : L → ℤ) : Prop :=
  x ∈ H ∧ ∀ y ∈ H, distance c x ≤ distance c y

omit [DecidableEq L] in
private theorem distance_nonneg (c x : L → ℤ) : 0 ≤ distance c x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem distance_transfer {i j : L} (hij : i ≠ j) (c x : L → ℤ) :
    distance c (transfer x i j) - distance c x =
      (|x i - 1 - c i| - |x i - c i|) + (|x j + 1 - c j| - |x j - c j|) := by
  have hi := Finset.mem_univ i
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  unfold distance
  rw [← Finset.sum_erase_add _ _ hi, ← Finset.sum_erase_add _ _ hi,
    ← Finset.sum_erase_add _ _ hj, ← Finset.sum_erase_add _ _ hj]
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, |transfer x i j k - c k| =
      ∑ k ∈ (Finset.univ.erase i).erase j, |x k - c k| := by
    apply Finset.sum_congr rfl
    intro k hk
    simp [transfer, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1,
      (Finset.mem_erase.mp hk).1]
  rw [hrest]
  simp [transfer, hij, hij.symm]
  ring

private theorem abs_step_le {c u v : ℤ} (h : v < u) :
    |v + 1 - c| - |v - c| ≤ |u - c| - |u - 1 - c| := by
  simp only [abs_eq_max_neg]
  omega

private theorem reciprocal_distance_le (c : L → ℤ) {x y : L → ℤ} {i j : L}
    (hi : y i < x i) (hj : x j < y j) :
    (distance c (transfer x i j) - distance c x) +
      (distance c (transfer y j i) - distance c y) ≤ 0 := by
  have hij : i ≠ j := by rintro rfl; omega
  rw [distance_transfer hij, distance_transfer hij.symm]
  have h₁ := abs_step_le (c := c i) hi
  have h₂ := abs_step_le (c := c j) hj
  omega

private theorem distance_transfer_toward {x y : L → ℤ} {i j : L}
    (hi : y i < x i) (hj : x j < y j) :
    distance x (transfer y j i) = distance x y - 2 := by
  have hij : i ≠ j := by rintro rfl; omega
  have h := distance_transfer hij.symm x y
  rw [abs_of_nonneg (by omega : 0 ≤ y j - 1 - x j),
    abs_of_nonneg (by omega : 0 ≤ y j - x j),
    abs_of_nonpos (by omega : y i + 1 - x i ≤ 0),
    abs_of_nonpos (by omega : y i - x i ≤ 0)] at h
  omega

omit [Fintype L] in
private theorem exists_surplus {H : Set (L → ℤ)} (hex : SymmetricExchange H)
    {x y : L → ℤ} (hx : x ∈ H) (hy : y ∈ H) (hne : x ≠ y) :
    ∃ i, y i < x i := by
  by_contra! h
  apply hne
  funext i
  refine le_antisymm (h i) (le_of_not_gt fun hi => ?_)
  obtain ⟨j, hj, _, _⟩ := hex hy hx hi
  exact (not_lt_of_ge (h j)) hj

private theorem isNearest_iff_no_improving_transfer {H : Set (L → ℤ)}
    (hex : SymmetricExchange H) {c x : L → ℤ} (hx : x ∈ H) :
    IsNearest H c x ↔
      ∀ i j, transfer x i j ∈ H → distance c x ≤ distance c (transfer x i j) := by
  refine ⟨fun h i j hij => h.2 _ hij, fun hlocal => ⟨hx, ?_⟩⟩
  suffices h : ∀ n : ℕ, ∀ y ∈ H, (distance x y).toNat = n →
      distance c x ≤ distance c y by
    exact fun y hy => h _ y hy rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y hy hn
    by_cases heq : x = y
    · subst y
      exact le_rfl
    obtain ⟨i, hi⟩ := exists_surplus hex hx hy heq
    obtain ⟨j, hj, hx', hy'⟩ := hex hx hy hi
    have hcost := reciprocal_distance_le c hi hj
    have hlocal' := hlocal i j hx'
    have htoward := distance_transfer_toward hi hj
    have hnonneg := distance_nonneg x (transfer y j i)
    have hlt : (distance x (transfer y j i)).toNat < n := by omega
    have hrec := ih _ hlt _ hy' rfl
    omega

private theorem transfer_improves_iff {c x : L → ℤ} {i j : L} (hij : i ≠ j) :
    distance c (transfer x i j) < distance c x ↔ c i < x i ∧ x j < c j := by
  have h := distance_transfer hij c x
  simp only [abs_eq_max_neg] at h
  omega

/-- An activity interval allows a downward (upward) deviation only when no earlier
label can receive from (transfer to) that coordinate. -/
private def InInterval (H : Set (L → ℤ)) (order : L ↪ ℕ) (c x : L → ℤ) : Prop :=
  ∀ i, (c i < x i → ∀ j, order j < order i → transfer x i j ∉ H) ∧
    (x i < c i → ∀ j, order j < order i → transfer x j i ∉ H)

private theorem isNearest_of_mem_interval {H : Set (L → ℤ)} (hex : SymmetricExchange H)
    {order : L ↪ ℕ} {c x : L → ℤ} (hx : x ∈ H) (hc : InInterval H order c x) :
    IsNearest H c x := by
  apply (isNearest_iff_no_improving_transfer hex hx).2
  intro i j hmove
  by_cases heq : i = j
  · subst j
    have he : transfer x i i = x := by
      funext k
      by_cases hk : k = i <;> simp [transfer, hk]
    rw [he]
  · by_contra! himprove
    obtain ⟨hi, hj⟩ := (transfer_improves_iff heq).1 himprove
    rcases lt_or_gt_of_ne (fun h => heq (order.injective h)) with hlt | hgt
    · exact (hc j).2 hj i hlt hmove
    · exact (hc i).1 hi j hgt hmove

private def slice (H : Set (L → ℤ)) (fixed : Set L) (x : L → ℤ) : Set (L → ℤ) :=
  {y ∈ H | ∀ i ∈ fixed, y i = x i}

omit [Fintype L] in
private theorem symmetricExchange_slice {H : Set (L → ℤ)} (hex : SymmetricExchange H)
    (fixed : Set L) (x : L → ℤ) : SymmetricExchange (slice H fixed x) := by
  intro y z hy hz i hi
  obtain ⟨j, hj, hy', hz'⟩ := hex hy.1 hz.1 hi
  have unchanged (a : L) (ha : a ∈ fixed) : a ≠ i ∧ a ≠ j := by
    have he := (hy.2 a ha).trans (hz.2 a ha).symm
    exact ⟨by rintro rfl; omega, by rintro rfl; omega⟩
  refine ⟨j, hj, ⟨hy', ?_⟩, ⟨hz', ?_⟩⟩
  · intro a ha
    obtain ⟨hai, haj⟩ := unchanged a ha
    simpa [transfer, hai, haj] using hy.2 a ha
  · intro a ha
    obtain ⟨hai, haj⟩ := unchanged a ha
    simpa [transfer, hai, haj] using hz.2 a ha

omit [Fintype L] in
private theorem mem_interval_slice_update {H : Set (L → ℤ)} {order : L ↪ ℕ}
    {c x z : L → ℤ} {fixed : Set L} {i : L} (t : ℤ)
    (hx : x ∈ slice H fixed z) (hc : InInterval H order c x)
    (hfixed : ∀ j, order j < order i → j ∈ fixed) :
    InInterval (slice H fixed z) order (Function.update c i t) x := by
  intro a
  by_cases ha : a = i
  · subst a
    constructor
    · intro _ j hj hmove
      have hne : j ≠ i := fun he => by subst j; exact (lt_irrefl _) hj
      have he := (hmove.2 j (hfixed j hj)).trans (hx.2 j (hfixed j hj)).symm
      simp [transfer, hne] at he
    · intro _ j hj hmove
      have hne : j ≠ i := fun he => by subst j; exact (lt_irrefl _) hj
      have he := (hmove.2 j (hfixed j hj)).trans (hx.2 j (hfixed j hj)).symm
      simp [transfer, hne] at he
  · constructor
    · intro hlt j hj hmove
      exact (hc a).1 (by simpa [Function.update_of_ne ha] using hlt) j hj hmove.1
    · intro hlt j hj hmove
      exact (hc a).2 (by simpa [Function.update_of_ne ha] using hlt) j hj hmove.1

private theorem eq_coordinate_of_distance_eq {c x y : L → ℤ} {i : L}
    (heq : ∀ t : ℤ, distance (Function.update c i t) x =
      distance (Function.update c i t) y) :
    x i = y i := by
  have split (z : L → ℤ) (t : ℤ) :
      distance (Function.update c i t) z =
        (∑ j ∈ Finset.univ.erase i, |z j - c j|) + |z i - t| := by
    unfold distance
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hlo := heq (min (x i) (y i))
  have hhi := heq (max (x i) (y i))
  rw [split, split, abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _)),
    abs_of_nonneg (sub_nonneg.mpr (min_le_right _ _))] at hlo
  rw [split, split, abs_of_nonpos (sub_nonpos.mpr (le_max_left _ _)),
    abs_of_nonpos (sub_nonpos.mpr (le_max_right _ _))] at hhi
  omega

/-- Every predecessor of a prefix label belongs to the prefix, and its predecessors
are the same in both orders. -/
private structure CommonPrefix (orderX orderY : L ↪ ℕ) (labels : Set L) : Prop where
  closed : ∀ ⦃i j⦄, i ∈ labels → orderX j < orderX i → j ∈ labels
  agrees : ∀ ⦃i⦄, i ∈ labels → ∀ j, orderX j < orderX i ↔ orderY j < orderY i

private theorem eq_on_common_prefix {H : Set (L → ℤ)} (hex : SymmetricExchange H)
    {orderX orderY : L ↪ ℕ} {labels : Set L} (hp : CommonPrefix orderX orderY labels)
    {c x y : L → ℤ} (hx : x ∈ H) (hy : y ∈ H)
    (hcx : InInterval H orderX c x) (hcy : InInterval H orderY c y) :
    ∀ i ∈ labels, x i = y i := by
  suffices h : ∀ n : ℕ, ∀ i ∈ labels, orderX i = n → x i = y i by
    exact fun i hi => h _ i hi rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i hi hn
    let fixed : Set L := {j | orderX j < orderX i}
    have hx' : x ∈ slice H fixed x := ⟨hx, fun _ _ => rfl⟩
    have hy' : y ∈ slice H fixed x := ⟨hy, fun j hj =>
      (ih _ (hn ▸ hj) j (hp.closed hi hj) rfl).symm⟩
    apply eq_coordinate_of_distance_eq (c := c)
    intro t
    have hex' := symmetricExchange_slice hex fixed x
    have hminX := isNearest_of_mem_interval hex' hx'
      (mem_interval_slice_update t hx' hcx fun _ hj => hj)
    have hminY := isNearest_of_mem_interval hex' hy'
      (mem_interval_slice_update t hy' hcy fun j hj => (hp.agrees hi j).2 hj)
    exact le_antisymm (hminX.2 _ hy') (hminY.2 _ hx')

/-- Nearest points never lie on strictly opposite sides of the target in one coordinate. -/
private theorem nearest_no_opposite_sides {H : Set (L → ℤ)} (hex : SymmetricExchange H)
    {c x y : L → ℤ} (hx : IsNearest H c x) (hy : IsNearest H c y) {i : L}
    (hxi : x i < c i) (hyi : c i < y i) : False := by
  have hi := hxi.trans hyi
  obtain ⟨j, hj, hy', hx'⟩ := hex hy.1 hx.1 hi
  have hij : i ≠ j := by rintro rfl; omega
  have hcostY := hy.2 _ hy'
  have hcostX := hx.2 _ hx'
  have hstepY := distance_transfer hij c y
  have hstepX := distance_transfer hij.symm c x
  rw [abs_of_nonneg (by omega : 0 ≤ y i - 1 - c i),
    abs_of_nonneg (by omega : 0 ≤ y i - c i)] at hstepY
  rw [abs_of_nonpos (by omega : x i + 1 - c i ≤ 0),
    abs_of_nonpos (by omega : x i - c i ≤ 0)] at hstepX
  have hstepJ := abs_step_le (c := c j) hj
  omega

private theorem intervals_disjoint_of_prefix_transfer {H : Set (L → ℤ)}
    (hex : SymmetricExchange H) {orderX orderY : L ↪ ℕ}
    {labels : Set L} (hp : CommonPrefix orderX orderY labels)
    {x y : L → ℤ} (hx : x ∈ H) (hy : y ∈ H) {g j : L}
    (hg : g ∈ labels) (hgt : y j < x j)
    (hx' : transfer x j g ∈ H) (hy' : transfer y g j ∈ H) :
    Disjoint {c | InInterval H orderX c x} {c | InInterval H orderY c y} := by
  refine Set.disjoint_left.mpr fun c hcx hcy => ?_
  have hj : j ∉ labels := fun hm =>
    (ne_of_gt hgt) (eq_on_common_prefix hex hp hx hy hcx hcy j hm)
  have earlier (order : L ↪ ℕ) (hpred : order j < order g → j ∈ labels) :
      order g < order j := by
    by_contra! h
    rcases h.lt_or_eq with hlt | heq
    · exact hj (hpred hlt)
    · exact hj (order.injective heq ▸ hg)
  have hox := earlier orderX (hp.closed hg)
  have hoy := earlier orderY (fun h => hp.closed hg ((hp.agrees hg j).2 h))
  have hl : x j ≤ c j := le_of_not_gt fun hc => (hcx j).1 hc g hox hx'
  have hr : c j ≤ y j := le_of_not_gt fun hc => (hcy j).2 hc g hoy hy'
  omega

section Incidence

open SimpleGraph
open D5.S3.Combinatorics.Graph.Polynomials.VioletJaegerActivities
open D5.S3.Combinatorics.Matroids.Polymatroids.PartitionCountExchange

variable {E W : Type*}

private abbrev SpanningTree (I : Set (E × W)) (B : Finset (Sym2 (E ⊕ W))) : Prop :=
  (B : Set (Sym2 (E ⊕ W))) ⊆ (incidenceGraph I).edgeSet ∧
    (fromEdgeSet (B : Set (Sym2 (E ⊕ W)))).IsTree

private noncomputable def hypertreeVector (B : Finset (Sym2 (E ⊕ W))) (e : E) : ℤ :=
  emeraldDegree B e - 1

private def hypertrees (I : Set (E × W)) : Set (E → ℤ) :=
  {x | ∃ B, SpanningTree I B ∧ hypertreeVector B = x}

private theorem hypertreeVector_transfer [DecidableEq E]
    {B C : Finset (Sym2 (E ⊕ W))} {i j : E}
    (h : emeraldDegree C = transfer (emeraldDegree B) i j) :
    hypertreeVector C = transfer (hypertreeVector B) i j := by
  funext e
  simp only [hypertreeVector, h, transfer]
  omega

private theorem hypertrees_symmetricExchange [Fintype E] [Finite W] [DecidableEq E]
    {I : Set (E × W)} (hc : (incidenceGraph I).Connected) (fallback : E) :
    SymmetricExchange (hypertrees I) := by
  let M := graphicMatroid (incidenceGraph I) hc
  let p := emeraldLabel (W := W) fallback
  have hbase {B} (hB : SpanningTree I B) :
      IsIntegralBase (partitionRank M p) (emeraldDegree B) := by
    rw [← groupedCount_eq_emeraldDegree fallback hB.1]
    exact groupedCount_isIntegralBase M p B ((graphicMatroid_isBase hc B).2 hB)
  have realize {z} (hz : IsIntegralBase (partitionRank M p) z) :
      ∃ B, SpanningTree I B ∧ emeraldDegree B = z := by
    obtain ⟨B, hB, hcount⟩ := exists_base_groupedCount M p hz
    have hs := (graphicMatroid_isBase hc B).1 hB
    rw [groupedCount_eq_emeraldDegree fallback hs.1] at hcount
    exact ⟨B, hs, hcount⟩
  rintro x y ⟨B, hB, rfl⟩ ⟨C, hC, rfl⟩ i hi
  have hi' : emeraldDegree C i < emeraldDegree B i := by
    simpa [hypertreeVector] using hi
  obtain ⟨j, hj, hB', hC'⟩ := symmetric_exchange (partitionRank_isRank M p)
    (hbase hB) (hbase hC) hi'
  obtain ⟨B', hB't, hB'd⟩ := realize hB'
  obtain ⟨C', hC't, hC'd⟩ := realize hC'
  exact ⟨j, by simpa [hypertreeVector] using hj,
    ⟨B', hB't, hypertreeVector_transfer hB'd⟩,
    ⟨C', hC't, hypertreeVector_transfer hC'd⟩⟩

/-- Two spanning realizations in the remaining incidence graph have disjoint ambient
activity intervals if their common prefix contains the label of a skipped/forced incidence. -/
private theorem hypertree_intervals_disjoint_of_forced_incidence
    [Fintype E] [Finite W] [DecidableEq E] {I R : Set (E × W)} (hRI : R ⊆ I)
    (hR : (incidenceGraph R).Connected) {B C : Finset (Sym2 (E ⊕ W))}
    (hB : SpanningTree R B) (hC : SpanningTree R C)
    {g : E} {v : W} (hsB : s(Sum.inl g, Sum.inr v) ∉ B)
    (hsC : s(Sum.inl g, Sum.inr v) ∈ C)
    (hforced : ∀ D, SpanningTree R D → emeraldDegree D = emeraldDegree C →
      s(Sum.inl g, Sum.inr v) ∈ D)
    {orderB orderC : E ↪ ℕ} {labels : Set E}
    (hp : CommonPrefix orderB orderC labels) (hg : g ∈ labels) :
    Disjoint {c | InInterval (hypertrees I) orderB c (hypertreeVector B)}
      {c | InInterval (hypertrees I) orderC c (hypertreeVector C)} := by
  have hle : incidenceGraph R ≤ incidenceGraph I := by
    intro a b hab
    cases a <;> cases b
    · exact hab
    · exact hRI hab
    · exact hRI hab
    · exact hab
  have liftTree {D} (hD : SpanningTree R D) : SpanningTree I D :=
    ⟨hD.1.trans (edgeSet_mono hle), hD.2⟩
  obtain ⟨j, _, hj, B', C', hB'sub, hB't, hC'sub, hC't, _, _, hB'd, hC'd⟩ :=
    reciprocal_transfer_of_forced_incidence hR hB hC hsB hsC
      (fun D hsub ht => hforced D ⟨hsub, ht⟩)
  apply intervals_disjoint_of_prefix_transfer (hypertrees_symmetricExchange (hR.mono hle) g)
    hp ⟨B, liftTree hB, rfl⟩ ⟨C, liftTree hC, rfl⟩ hg
    (show hypertreeVector C j < hypertreeVector B j by simpa [hypertreeVector] using hj)
  · exact ⟨B', liftTree ⟨hB'sub, hB't⟩, hypertreeVector_transfer hB'd⟩
  · exact ⟨C', liftTree ⟨hC'sub, hC't⟩, hypertreeVector_transfer hC'd⟩

end Incidence

end D5.S3.Combinatorics.Graph.Polynomials.VioletJaegerIntervals
