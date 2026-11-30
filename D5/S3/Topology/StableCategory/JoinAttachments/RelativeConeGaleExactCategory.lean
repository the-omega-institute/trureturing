/- GID: D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeGaleExactCategory
   generality: I
   mirror-B: D5/B/S3/Topology/StableCategory/JoinAttachments/RelativeConeGaleExactCategory
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Gale facet separation forces stable category two for the original relative cones. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeCyclicBoundaryUniform

/-! Omega original. Cutting the cycle at an excluded vertex yields a facet
containing any other prescribed vertex. This separation gives the all-depth
lower bound for both Gale families. -/

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeGaleExactCategory

open D5.S3.Geometry.FiniteRelativeSimplicialCollapse (Fresh)
open BarycentricGraphDistance (Face Vertex)
open RelativeConeCyclicBoundary (CyclicEdge)
open RelativeConeDominatedBase (ConeCoverAt)
open RelativeConeCyclicBoundaryUniform
  (LinearEdge EvenFacet OddFacet evenBoundary oddBoundary evenBoundary_two_cover
    oddBoundary_two_cover)
open private Matching facetComplex LinearEdge.cyclic edgeUnion_old from
  D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeCyclicBoundaryUniform

variable {n k : ℕ}
open RelativeConeDominatedBase (cover_lower_of_nontrivial_undominated_base)

/-- Pair an injectively labeled interval of even length in its given order.
The union has exactly the labels of the interval. -/
private theorem exists_intervalMatching (label : Fin (2 * k) → Fin (n + 1))
    (hinj : Function.Injective label) (valid : Finset (Fin (n + 1)) → Prop)
    (hvalid : ∀ i j : Fin (2 * k), i.val % 2 = 0 → j.val = i.val + 1 →
      valid {label i, label j}) :
    ∃ edges, Matching k valid edges ∧
      ∀ x, x ∈ edges.biUnion id ↔ ∃ j, label j = x := by
  let lo (i : Fin k) : Fin (2 * k) := ⟨2 * i.val, by have := i.isLt; omega⟩
  let hi (i : Fin k) : Fin (2 * k) := ⟨2 * i.val + 1, by have := i.isLt; omega⟩
  let edge (i : Fin k) : Finset (Fin (n + 1)) := {label (lo i), label (hi i)}
  let edges := Finset.univ.image edge
  have disjoint {i j : Fin k} (hne : i ≠ j) : Disjoint (edge i) (edge j) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    simp only [edge, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rw [ne_eq, Fin.ext_iff] at hne
    rcases hx with hx | hx <;> rcases hy with hy | hy <;>
      have h := congrArg Fin.val (hinj (hx.symm.trans hy)) <;>
      dsimp only [lo, hi] at h <;> omega
  have edge_injective : Function.Injective edge := by
    intro i j he
    by_contra hne
    have hmem : label (lo i) ∈ edge i := by simp [edge]
    exact Finset.disjoint_left.mp (disjoint hne) hmem (he ▸ hmem)
  have edge_index {E : Finset (Fin (n + 1))} (hE : E ∈ edges) : ∃ i, edge i = E := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hE
    exact ⟨i, hi⟩
  refine ⟨edges, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [show edges = Finset.univ.image edge from rfl,
      Finset.card_image_of_injective _ edge_injective, Finset.card_univ, Fintype.card_fin]
  · intro E hE H hH hne
    obtain ⟨i, rfl⟩ := edge_index hE
    obtain ⟨j, rfl⟩ := edge_index hH
    exact disjoint (fun h => hne (congrArg edge h))
  · intro E hE
    obtain ⟨i, rfl⟩ := edge_index hE
    exact hvalid (lo i) (hi i) (by change (2 * i.val) % 2 = 0; omega) rfl
  · intro x
    constructor
    · intro hx
      obtain ⟨E, hE, hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨i, rfl⟩ := edge_index hE
      simp only [id_eq, edge, Finset.mem_insert, Finset.mem_singleton] at hx
      exact hx.elim (fun h => ⟨lo i, h.symm⟩) (fun h => ⟨hi i, h.symm⟩)
    · rintro ⟨j, rfl⟩
      let i : Fin k := ⟨j.val / 2, by have := j.isLt; omega⟩
      have he : j = lo i ∨ j = hi i := by
        simp only [Fin.ext_iff, lo, hi, i]
        omega
      refine Finset.mem_biUnion.mpr ⟨edge i, Finset.mem_image_of_mem edge (Finset.mem_univ i), ?_⟩
      change label j ∈ edge i
      simp only [edge, Finset.mem_insert, Finset.mem_singleton]
      exact he.elim (fun h => Or.inl (congrArg label h)) (fun h => Or.inr (congrArg label h))

/-- The old cycle cut just after the excluded old label. -/
private def deletedCycleLabel (w : Fin (n + 1)) (hw : w.val < n)
    (i : Fin (n - 1)) : Fin (n + 1) :=
  ⟨if i.val < n - (w.val + 1) then w.val + 1 + i.val else w.val + 1 + i.val - n,
    by have := i.isLt; split <;> omega⟩

private theorem deletedCycleLabel_old (w : Fin (n + 1)) (hw : w.val < n)
    (i : Fin (n - 1)) : (deletedCycleLabel w hw i).val < n := by
  have := i.isLt
  dsimp only [deletedCycleLabel]
  split <;> omega

private theorem deletedCycleLabel_avoids (w : Fin (n + 1)) (hw : w.val < n)
    (i : Fin (n - 1)) : deletedCycleLabel w hw i ≠ w := by
  have := i.isLt
  rw [ne_eq, Fin.ext_iff]
  dsimp only [deletedCycleLabel]
  split <;> omega

private theorem deletedCycleLabel_injective (w : Fin (n + 1)) (hw : w.val < n) :
    Function.Injective (deletedCycleLabel w hw) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  rw [Fin.ext_iff] at h ⊢
  dsimp only [deletedCycleLabel] at h
  split at h <;> split at h <;> omega

private theorem exists_deletedCycleLabel {u w : Fin (n + 1)}
    (hu : u.val < n) (hw : w.val < n) (hne : u ≠ w) :
    ∃ i : Fin (n - 1), deletedCycleLabel w hw i = u := by
  rw [ne_eq, Fin.ext_iff] at hne
  by_cases h : w.val < u.val
  · let i : Fin (n - 1) := ⟨u.val - (w.val + 1), by omega⟩
    refine ⟨i, Fin.ext ?_⟩
    dsimp only [deletedCycleLabel, i]
    split <;> omega
  · let i : Fin (n - 1) := ⟨n + u.val - (w.val + 1), by omega⟩
    refine ⟨i, Fin.ext ?_⟩
    dsimp only [deletedCycleLabel, i]
    split <;> omega

private theorem deletedCycleLabel_step (w : Fin (n + 1)) (hw : w.val < n)
    {i j : Fin (n - 1)} (hij : j.val = i.val + 1) :
    (deletedCycleLabel w hw j).val = (deletedCycleLabel w hw i).val + 1 ∨
      (deletedCycleLabel w hw j).val = 0 ∧ (deletedCycleLabel w hw i).val + 1 = n := by
  dsimp only [deletedCycleLabel]
  split <;> split <;> omega

private theorem deletedCycleLabel_cyclicEdge (w : Fin (n + 1)) (hw : w.val < n)
    {i j : Fin (n - 1)} (hij : j.val = i.val + 1) :
    CyclicEdge n {deletedCycleLabel w hw i, deletedCycleLabel w hw j} := by
  rcases deletedCycleLabel_step w hw hij with h | ⟨hj, hi⟩
  · exact ⟨_, _, by rw [Fin.lt_def, h]; omega, deletedCycleLabel_old w hw j, Or.inl h, rfl⟩
  · exact ⟨_, _, by rw [Fin.lt_def, hj]; omega, deletedCycleLabel_old w hw i,
      Or.inr ⟨hj, hi⟩, Finset.pair_comm _ _⟩

private theorem exists_interval_start {total t len : ℕ}
    (ht : t < total) (hfit : len ≤ total) (hlen : 0 < len) :
    ∃ start, start + len ≤ total ∧ start ≤ t ∧ t < start + len := by
  refine ⟨min t (total - len), ?_⟩
  rw [min_def]
  split <;> omega

/-- Every pair of distinct old labels is separated by an even Gale facet. -/
theorem exists_evenFacet_avoiding (hk : 0 < k) (hn : 2 * k < n)
    {u w : Fin (n + 1)} (hu : u.val < n) (hw : w.val < n) (hne : u ≠ w) :
    ∃ F, EvenFacet n k F ∧ u ∈ F ∧ w ∉ F := by
  obtain ⟨t, ht⟩ := exists_deletedCycleLabel hu hw hne
  obtain ⟨start, hfit, hleft, hright⟩ :=
    exists_interval_start t.isLt (len := 2 * k) (by omega) (by omega)
  let pos (i : Fin (2 * k)) : Fin (n - 1) :=
    ⟨start + i.val, by have := i.isLt; omega⟩
  let label (i : Fin (2 * k)) := deletedCycleLabel w hw (pos i)
  have hinj : Function.Injective label := by
    intro i j h
    have he : pos i = pos j := deletedCycleLabel_injective w hw h
    have hp := congrArg Fin.val he
    change start + i.val = start + j.val at hp
    exact Fin.ext (by omega)
  obtain ⟨edges, matching, mem⟩ := exists_intervalMatching label hinj (CyclicEdge n) (by
    intro i j _ hj
    exact deletedCycleLabel_cyclicEdge w hw (i := pos i) (j := pos j) (by
      change start + j.val = start + i.val + 1
      omega))
  refine ⟨edges.biUnion id, ⟨edges, matching, rfl⟩, (mem u).mpr ?_, ?_⟩
  · let i : Fin (2 * k) := ⟨t.val - start, by omega⟩
    have he : pos i = t := Fin.ext (by change start + (t.val - start) = t.val; omega)
    exact ⟨i, by change deletedCycleLabel w hw (pos i) = u; rw [he, ht]⟩
  · intro h
    obtain ⟨i, hi⟩ := (mem w).mp h
    exact deletedCycleLabel_avoids w hw (pos i) hi

private theorem deletedCycleLabel_linearEdge (w : Fin (n + 1)) (hw : w.val < n)
    {i j : Fin (n - 1)} (hij : j.val = i.val + 1)
    (hside : j.val < n - (w.val + 1) ↔ i.val < n - (w.val + 1)) :
    LinearEdge n {deletedCycleLabel w hw i, deletedCycleLabel w hw j} := by
  refine ⟨_, _, deletedCycleLabel_old w hw j, ?_, rfl⟩
  dsimp only [deletedCycleLabel]
  by_cases hi : i.val < n - (w.val + 1)
  · rw [ite_eq_left hi, ite_eq_left (hside.mpr hi)]
    omega
  · have hj : ¬ j.val < n - (w.val + 1) := fun h => hi (hside.mp h)
    rw [ite_eq_right hi, ite_eq_right hj]
    omega

/-- Choose an even position to omit from an odd interval. If the interval
reaches the wrap or either endpoint of the wrap, use the endpoint at the
omitted position as the root. Otherwise omit an end of the interval away
from the designated vertex and use an extremal vertex outside the interval. -/
private theorem exists_oddInterval_root (hk : 0 < k)
    (w : Fin (n + 1)) (hw : w.val < n) (start : ℕ)
    (hfit : start + (2 * k + 1) ≤ n - 1) (t : Fin (n - 1))
    (htr : t.val < start + (2 * k + 1)) :
    let cut := n - (w.val + 1)
    ∃ q : ℕ, q ≤ 2 * k ∧ q % 2 = 0 ∧
      (cut < start ∨ start + (2 * k + 1) < cut ∨
        cut = start + q ∨ cut = start + q + 1) ∧
      ∃ r : Fin (n + 1), (r = 0 ∨ r.val + 1 = n) ∧ r ≠ w ∧
        (∀ p : Fin (n - 1), start ≤ p.val → p.val < start + (2 * k + 1) →
          deletedCycleLabel w hw p = r → p.val = start + q) ∧
        (t.val = start + q → deletedCycleLabel w hw t = r) := by
  dsimp only
  let cut := n - (w.val + 1)
  by_cases hc : start ≤ cut ∧ cut ≤ start + (2 * k + 1)
  · let d := cut - start
    let q := if d % 2 = 0 then d else d - 1
    have hq : q ≤ 2 * k ∧ q % 2 = 0 ∧ (cut = start + q ∨ cut = start + q + 1) := by
      dsimp only [q, d]
      split <;> omega
    obtain ⟨hqbound, hqeven, hcut⟩ := hq
    let p : Fin (n - 1) := ⟨start + q, by omega⟩
    let r := deletedCycleLabel w hw p
    have endpoint : r = 0 ∨ r.val + 1 = n := by
      rcases hcut with h | h
      · left
        apply Fin.ext
        change (if start + q < cut then w.val + 1 + (start + q)
          else w.val + 1 + (start + q) - n) = 0
        rw [ite_eq_right (by omega : ¬ start + q < cut)]
        omega
      · right
        change (if start + q < cut then w.val + 1 + (start + q)
          else w.val + 1 + (start + q) - n) + 1 = n
        rw [ite_eq_left (by omega : start + q < cut)]
        omega
    refine ⟨q, hqbound, hqeven, Or.inr (Or.inr hcut), r, endpoint,
      deletedCycleLabel_avoids w hw p, ?_, ?_⟩
    · intro j _ _ hj
      exact congrArg Fin.val (deletedCycleLabel_injective w hw hj)
    · intro ht
      exact congrArg (deletedCycleLabel w hw) (Fin.ext ht)
  · have houtside : cut < start ∨ start + (2 * k + 1) < cut := by omega
    let q := if t.val = start then 2 * k else 0
    have hq : q ≤ 2 * k ∧ q % 2 = 0 ∧ t.val ≠ start + q := by
      dsimp only [q]
      split <;> omega
    obtain ⟨hqbound, hqeven, htne⟩ := hq
    refine ⟨q, hqbound, hqeven, houtside.elim Or.inl (fun h => Or.inr (Or.inl h)), ?_⟩
    by_cases hw0 : w = 0
    · let r : Fin (n + 1) := ⟨n - 1, by omega⟩
      have hr : r.val + 1 = n := by change n - 1 + 1 = n; omega
      have hrne : r ≠ w := by
        rw [ne_eq, Fin.ext_iff, hw0, Fin.val_zero]
        change n - 1 ≠ 0
        omega
      refine ⟨r, Or.inr hr, hrne, ?_, fun h => (htne h).elim⟩
      intro p hp hpend he
      have hpl := p.isLt
      have hv := congrArg Fin.val he
      change (if p.val < cut then w.val + 1 + p.val else w.val + 1 + p.val - n) =
        n - 1 at hv
      rcases houtside with h | h <;> split at hv <;> omega
    · refine ⟨0, Or.inl rfl, Ne.symm hw0, ?_, fun h => (htne h).elim⟩
      intro p hp hpend he
      have hv := congrArg Fin.val he
      change (if p.val < cut then w.val + 1 + p.val else w.val + 1 + p.val - n) = 0 at hv
      rcases houtside with h | h <;> split at hv <;> omega

/-- Every pair of distinct old labels is separated by an odd Gale facet. -/
theorem exists_oddFacet_avoiding (hk : 0 < k) (hn : 2 * k + 1 < n)
    {u w : Fin (n + 1)} (hu : u.val < n) (hw : w.val < n) (hne : u ≠ w) :
    ∃ F, OddFacet n k F ∧ u ∈ F ∧ w ∉ F := by
  obtain ⟨t, ht⟩ := exists_deletedCycleLabel hu hw hne
  obtain ⟨start, hfit, hleft, hright⟩ :=
    exists_interval_start t.isLt (len := 2 * k + 1) (by omega) (by omega)
  obtain ⟨q, hq, hqeven, hcut, r, hr, hrne, root_only, t_root⟩ :=
    exists_oddInterval_root hk w hw start hfit t hright
  let pos (i : Fin (2 * k)) : Fin (n - 1) :=
    ⟨start + (if i.val < q then i.val else i.val + 1), by
      have := i.isLt
      split <;> omega⟩
  let label (i : Fin (2 * k)) := deletedCycleLabel w hw (pos i)
  have pos_bounds (i : Fin (2 * k)) :
      start ≤ (pos i).val ∧ (pos i).val < start + (2 * k + 1) ∧
        (pos i).val ≠ start + q := by
    have := i.isLt
    dsimp only [pos]
    split <;> omega
  have hinj : Function.Injective label := by
    intro i j h
    have he : pos i = pos j := deletedCycleLabel_injective w hw h
    have hp := congrArg Fin.val he
    change start + (if i.val < q then i.val else i.val + 1) =
      start + (if j.val < q then j.val else j.val + 1) at hp
    apply Fin.ext
    split at hp <;> split at hp <;> omega
  have linear (i j : Fin (2 * k)) (hi : i.val % 2 = 0) (hj : j.val = i.val + 1) :
      LinearEdge n {label i, label j} := by
    have hstep : (pos j).val = (pos i).val + 1 := by
      dsimp only [pos]
      split <;> split <;> omega
    have hside : (pos j).val < n - (w.val + 1) ↔ (pos i).val < n - (w.val + 1) := by
      obtain ⟨hiL, hiR, hiQ⟩ := pos_bounds i
      obtain ⟨hjL, hjR, hjQ⟩ := pos_bounds j
      rcases hcut with h | h | h | h <;> omega
    exact deletedCycleLabel_linearEdge w hw hstep hside
  obtain ⟨edges, matching, mem⟩ := exists_intervalMatching label hinj (LinearEdge n) linear
  have rootOutside : r ∉ edges.biUnion id := by
    intro h
    obtain ⟨i, hi⟩ := (mem r).mp h
    obtain ⟨hl, hu, hne⟩ := pos_bounds i
    exact hne (root_only (pos i) hl hu hi)
  refine ⟨insert r (edges.biUnion id), ⟨edges, r, matching, hr, rootOutside, rfl⟩, ?_, ?_⟩
  · by_cases he : t.val = start + q
    · exact Finset.mem_insert.mpr (Or.inl (ht.symm.trans (t_root he)))
    · let i : Fin (2 * k) :=
        ⟨if t.val < start + q then t.val - start else t.val - start - 1,
          by split <;> omega⟩
      have hpos : pos i = t := by
        apply Fin.ext
        dsimp only [pos, i]
        by_cases h : t.val < start + q
        · simp only [ite_eq_left h, ite_eq_left (by omega : t.val - start < q)]
          omega
        · simp only [ite_eq_right h, ite_eq_right (by omega : ¬ t.val - start - 1 < q)]
          omega
      have hi : label i = u := by
        change deletedCycleLabel w hw (pos i) = u
        rw [hpos, ht]
      exact Finset.mem_insert_of_mem ((mem u).mpr ⟨i, hi⟩)
  · intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hrne h.symm
    · obtain ⟨i, hi⟩ := (mem w).mp h
      exact deletedCycleLabel_avoids w hw (pos i) hi

private theorem cyclicEdge_card {E : Finset (Fin (n + 1))} (hE : CyclicEdge n E) :
    E.card = 2 := by
  obtain ⟨a, b, hab, _, _, rfl⟩ := hE
  exact Finset.card_pair hab.ne

private theorem matching_edgeUnion_card {valid : Finset (Fin (n + 1)) → Prop}
    {edges : Finset (Finset (Fin (n + 1)))} (matching : Matching k valid edges)
    (edgeCard : ∀ E, valid E → E.card = 2) : (edges.biUnion id).card = 2 * k := by
  have hc (E : Finset (Fin (n + 1))) (hE : E ∈ edges) : (id E).card = 2 :=
    edgeCard E (matching.2.2 E hE)
  rw [Finset.card_biUnion matching.2.1, Finset.sum_const_nat hc, matching.1]
  exact Nat.mul_comm k 2

private theorem evenFacet_card {F : Finset (Fin (n + 1))} (hF : EvenFacet n k F) :
    F.card = 2 * k := by
  obtain ⟨edges, matching, rfl⟩ := hF
  exact matching_edgeUnion_card matching (fun _ hE => cyclicEdge_card hE)

private theorem oddFacet_card {F : Finset (Fin (n + 1))} (hF : OddFacet n k F) :
    F.card = 2 * k + 1 := by
  obtain ⟨edges, r, matching, _, hr, rfl⟩ := hF
  rw [Finset.card_insert_of_notMem hr,
    matching_edgeUnion_card matching (fun _ hE => cyclicEdge_card (LinearEdge.cyclic hE))]

/-- Uniform facet size and separation of the old vertices give the rigidity
hypotheses for the lower bound at every ordinary subdivision depth. -/
private theorem stable_category_two_of_separating_facets
    {facet : Finset (Fin (n + 1)) → Prop} {size : ℕ} (hsize : 2 ≤ size) (hn : 1 < n)
    (card : ∀ F, facet F → F.card = size)
    (old : ∀ F, facet F → ∀ x ∈ F, x.val < n)
    (separate : ∀ {u w : Fin (n + 1)}, u.val < n → w.val < n → u ≠ w →
      ∃ F, facet F ∧ u ∈ F ∧ w ∉ F)
    (upper : ∃ depth : ℕ, ConeCoverAt (Fin.last n) (facetComplex facet) (depth + 2) 2) :
    IsLeast {c : ℕ | ∃ depth, ConeCoverAt (Fin.last n) (facetComplex facet) depth c} 2 := by
  let _ : DecidableEq (Fin (n + 1)) := Classical.decEq _
  let J := facetComplex facet
  have oldFace {F : Finset (Fin (n + 1))} (hF : F ∈ J) {x : Fin (n + 1)}
      (hx : x ∈ F) : x.val < n := by
    obtain ⟨_, G, hG, hsub⟩ := hF
    exact old G hG x (hsub hx)
  have fresh : Fresh (Fin.last n) J := by
    intro F hF hx
    exact (Nat.lt_irrefl n) (oldFace hF hx)
  have mem_complex {F : Finset (Fin (n + 1))} (hF : facet F) : F ∈ J :=
    ⟨Finset.card_pos.mp (by rw [card F hF]; omega), F, hF, Finset.Subset.rfl⟩
  have undominated (a : Vertex J) (w : Fin (n + 1))
      (h : ∀ F ∈ J, a.val ∈ F → insert w F ∈ J) : w = a.val := by
    by_contra hne
    have hmem : a.val ∈ ({a.val} : Finset (Fin (n + 1))) := Finset.mem_singleton_self _
    have hOld := oldFace a.property hmem
    have hwOld := oldFace (h _ a.property hmem) (Finset.mem_insert_self w _)
    obtain ⟨F, hF, ha, hw⟩ := separate hOld hwOld (Ne.symm hne)
    obtain ⟨_, G, hG, hsub⟩ := h F (mem_complex hF) ha
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hw, card F hF, card G hG] at hle
    omega
  have nonisolated (a : Vertex J) :
      ∃ F : Face J, a.val ∈ F.val ∧ ∃ w ∈ F.val, w ≠ a.val := by
    obtain ⟨_, F, hF, hsub⟩ := a.property
    refine ⟨⟨F, mem_complex hF⟩, hsub (Finset.mem_singleton_self _), ?_⟩
    by_contra! h
    have hs : F ⊆ {a.val} := fun w hw => Finset.mem_singleton.mpr (h w hw)
    have hle := Finset.card_le_card hs
    rw [card F hF, Finset.card_singleton] at hle
    omega
  have root : ({0} : Finset (Fin (n + 1))) ∈ J := by
    let w : Fin (n + 1) := ⟨1, by omega⟩
    have h0 : (0 : Fin (n + 1)).val < n := by change 0 < n; omega
    have hw : w.val < n := hn
    have hne : (0 : Fin (n + 1)) ≠ w := by
      rw [ne_eq, Fin.ext_iff]
      change 0 ≠ 1
      decide
    obtain ⟨F, hF, hmem, _⟩ := separate h0 hw hne
    exact ⟨Finset.singleton_nonempty _, F, hF, Finset.singleton_subset_iff.mpr hmem⟩
  obtain ⟨depth, upperCover⟩ := upper
  refine ⟨⟨depth + 2, upperCover⟩, ?_⟩
  rintro c ⟨d, cover⟩
  exact cover_lower_of_nontrivial_undominated_base fresh undominated nonisolated ⟨0, root⟩ d c cover

/-- The stable category of the original-base relative cone on the even
abstract Gale boundary is exactly two. -/
theorem evenBoundary_stable_category_two (hk : 2 ≤ k) (hn : 2 * k < n) :
    IsLeast {c : ℕ | ∃ depth, ConeCoverAt (Fin.last n) (evenBoundary n k) depth c} 2 := by
  refine stable_category_two_of_separating_facets (facet := EvenFacet n k) (size := 2 * k)
    (by omega) (by omega) (fun _ hF => evenFacet_card hF) ?_ ?_
    (evenBoundary_two_cover hk hn)
  · rintro F ⟨edges, matching, rfl⟩ x hx
    exact edgeUnion_old matching.2.2 hx
  · intro u w hu hw hne
    exact exists_evenFacet_avoiding (by omega) hn hu hw hne

/-- The stable category of the original-base relative cone on the odd
abstract Gale boundary is exactly two. -/
theorem oddBoundary_stable_category_two (hk : 1 ≤ k) (hn : 2 * k + 1 < n) :
    IsLeast {c : ℕ | ∃ depth, ConeCoverAt (Fin.last n) (oddBoundary n k) depth c} 2 := by
  refine stable_category_two_of_separating_facets (facet := OddFacet n k) (size := 2 * k + 1)
    (by omega) (by omega) (fun _ hF => oddFacet_card hF) ?_ ?_
    (oddBoundary_two_cover hk hn)
  · rintro F ⟨edges, r, matching, hr, _, rfl⟩ x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rcases hr with rfl | hr
      · change 0 < n
        omega
      · omega
    · exact edgeUnion_old (fun E hE => LinearEdge.cyclic (matching.2.2 E hE)) hx
  · intro u w hu hw hne
    exact exists_oddFacet_avoiding (by omega) hn hu hw hne

run_cmd do
  for decl in [``exists_evenFacet_avoiding, ``exists_oddFacet_avoiding,
      ``evenBoundary_stable_category_two, ``oddBoundary_stable_category_two] do
    let axioms ← Lean.collectAxioms decl
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axioms for {decl}: {axioms}"
    Lean.logInfo m!"{decl} depends on axioms: {axioms}"

end D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeGaleExactCategory
