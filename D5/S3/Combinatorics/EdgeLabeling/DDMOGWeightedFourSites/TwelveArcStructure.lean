/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/TwelveArcStructure
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/TwelveArcStructure
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: none
   digest: Four-site unshifted weighted ornaments at the twelve-arc bound have a successor permutation on twelve active vertices with four separated signed triples. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.Scaled

/-! The equality case of the four-site arc lower bound for the original unshifted join
in Question 1.11 of arXiv:2611.10196v1. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites

open Finset AceskaLortRippergerSparsest14
open DDMOGThreeNodeOrnaments (Balanced group group_card_ge_three magnitudes sum_groups)
open DDMOGThreeNodeOrnaments.WeightedSum (UnshiftedAttachment unshiftedAttachment_iff)
open DDMOGWeightedTwoSites.AttachmentBalance (balances)
open DDMOGWeightedThreeSites
open OrderBounds (active active_card_sum card_magnitudes highLabelEquiv inNeighbors mem_active
  outNeighbors sum_inDegrees sum_outDegrees weight_eq_neighbor_sums)
open Threshold.ActiveVertices (active_has_arcs signed_triple)

variable {W : Type} [Fintype W]

/-- The active subtype of the original ornament. Its labels are inherited from the full
ornament, so gaps caused by zero-weight vertices are retained. -/
abbrev Active (H : Digraph W) (h : W → ℤ) := ↥(active (weight H h))

/-- At an occupied magnitude, two vertices have the same sign and the third has the
opposite sign. The minority label exceeds either majority label by more than the cutoff. -/
structure SiteTriple {H : Digraph W} {h : W → ℤ} (n a : ℕ) where
  first : Active H h
  second : Active H h
  minority : Active H h
  majorityWeight : ℤ
  magnitude : majorityWeight.natAbs = a
  first_weight : weight H h first = majorityWeight
  second_weight : weight H h second = majorityWeight
  minority_weight : weight H h minority = -majorityWeight
  ordered : h first < h second
  balance : h first + h second = h minority
  first_separated : h first + n < h minority
  second_separated : h second + n < h minority
  covers : ∀ v : Active H h, (weight H h v).natAbs = a ↔
    v = first ∨ v = second ∨ v = minority

/-- The saturated equality case, on the actual subtype of nonzero-weight vertices. -/
structure TwelveArcStructure (n : ℕ) (H : Digraph W) (h : W → ℤ) where
  active_card : Fintype.card (Active H h) = 12
  sites_card : ((magnitudes (weight H h)).erase 0).card = 4
  successor : Equiv.Perm (Active H h)
  arc_ends : ∀ {x y}, H.Adj x y → x ∈ active (weight H h) ∧ y ∈ active (weight H h)
  arc_iff : ∀ x y : Active H h, H.Adj x y ↔ successor x = y
  label_injective : Function.Injective (fun v : Active H h => h v)
  labels_high : ∀ v : Active H h, (n : ℤ) < h v
  weights_bounded : ∀ v : Active H h, |weight H h v| ≤ (n : ℤ)
  weight_eq : ∀ v : Active H h, weight H h v = h (successor.symm v) - h (successor v)
  no_fixed_point : ∀ v, successor v ≠ v
  no_two_cycle : ∀ v, successor (successor v) ≠ v
  site : ∀ a ∈ (magnitudes (weight H h)).erase 0, SiteTriple (H := H) (h := h) n a

private theorem site_sizes {w : W → ℤ} {n k s : ℕ} (e : W ≃ Fin k)
    (bal : Balanced n e w) (sites : ((magnitudes w).erase 0).card = s) :
    3 * s ≤ (active w).card ∧
      ((active w).card ≤ 3 * s → ∀ a ∈ (magnitudes w).erase 0, (group w a).card = 3) := by
  classical
  have lower (a : ℕ) (ha : a ∈ (magnitudes w).erase 0) : 3 ≤ (group w a).card :=
    group_card_ge_three e w bal (mem_erase.mp ha).2 (Nat.pos_of_ne_zero (mem_erase.mp ha).1)
  have total : (∑ _a ∈ (magnitudes w).erase 0, (3 : ℕ)) = 3 * s := by
    simp [sites, Nat.mul_comm]
  have le := sum_le_sum lower
  rw [total, ← active_card_sum] at le
  refine ⟨le, fun h a ha => ((sum_eq_sum_iff_of_le lower).mp ?_ a ha).symm⟩
  rw [total, ← active_card_sum]
  exact le_antisymm le h

private theorem degree_saturation {H : Digraph W} {h : W → ℤ} {n : ℕ}
    (high : ∀ v, (n : ℤ) < h v) (bounded : ∀ v, |weight H h v| ≤ (n : ℤ))
    (budget : edgeCount H ≤ (active (weight H h)).card) :
    (active (weight H h)).card = edgeCount H ∧
      (∀ x ∈ active (weight H h), (∃! y, H.Adj x y) ∧ (∃! y, H.Adj y x)) ∧
      ∀ {x y}, H.Adj x y → x ∈ active (weight H h) ∧ y ∈ active (weight H h) := by
  classical
  let S := active (weight H h)
  let indicator (v : W) : ℕ := if v ∈ S then 1 else 0
  have total : ∑ v, indicator v = S.card := by
    simp only [indicator, ← sum_filter, ← card_eq_sum_ones, filter_mem_eq_inter, univ_inter]
  have degree (neighbors : W → Finset W)
      (hasNeighbor : ∀ v ∈ S, (neighbors v).Nonempty)
      (sumDegrees : ∑ v, (neighbors v).card = edgeCount H) :
      S.card = edgeCount H ∧ ∀ v, (neighbors v).card = indicator v := by
    have le (v : W) (_ : v ∈ (univ : Finset W)) : indicator v ≤ (neighbors v).card := by
      unfold indicator
      split_ifs with hv
      · exact card_pos.mpr (hasNeighbor v hv)
      · exact Nat.zero_le _
    have eq : (∑ v, indicator v) = ∑ v, (neighbors v).card := by
      apply le_antisymm (sum_le_sum le)
      rwa [total, sumDegrees]
    exact ⟨by simpa only [total, sumDegrees] using eq,
      fun v => ((sum_eq_sum_iff_of_le le).mp eq v (mem_univ v)).symm⟩
  obtain ⟨hc, out⟩ := degree (outNeighbors H) (fun v hv => by
    obtain ⟨y, hy⟩ := (active_has_arcs high bounded hv).2
    exact ⟨y, by simp [outNeighbors, hy]⟩) (sum_outDegrees H)
  have inc := (degree (inNeighbors H) (fun v hv => by
    obtain ⟨y, hy⟩ := (active_has_arcs high bounded hv).1
    exact ⟨y, by simp [inNeighbors, hy]⟩) (sum_inDegrees H)).2
  refine ⟨hc, ?_, ?_⟩
  · intro x hx
    have ho : (outNeighbors H x).card = 1 := by simpa [indicator, S, hx] using out x
    have hi : (inNeighbors H x).card = 1 := by simpa [indicator, S, hx] using inc x
    exact ⟨by simpa [outNeighbors] using card_eq_one_iff_existsUnique.mp ho,
      by simpa [inNeighbors] using card_eq_one_iff_existsUnique.mp hi⟩
  · intro x y hxy
    have ho := card_pos.mpr (show (outNeighbors H x).Nonempty from
      ⟨y, by simp [outNeighbors, hxy]⟩)
    have hi := card_pos.mpr (show (inNeighbors H y).Nonempty from
      ⟨x, by simp [inNeighbors, hxy]⟩)
    rw [out x] at ho
    rw [inc y] at hi
    exact ⟨by simpa [indicator, S] using ho, by simpa [indicator, S] using hi⟩

/-- A four-site attachment within the twelve-arc budget has exactly twelve arcs, all on
the active subtype, and every occupied magnitude has a separated signed triple. -/
theorem twelve_arc_structure {V : Type} [Fintype V] {G : Digraph V} {g : V → ℤ}
    {H : Digraph W} {h : W → ℤ} (hg : IsDDMLabeling G g)
    (ha : UnshiftedAttachment 4 G g H h) (budget : edgeCount H ≤ 12) :
    edgeCount H = 12 ∧ Nonempty (TwelveArcStructure (Fintype.card V) H h) := by
  classical
  let n := Fintype.card V
  let w := weight H h
  obtain ⟨labels, _, oriented, admissible, balance, sites⟩ := (unshiftedAttachment_iff hg).mp ha
  obtain ⟨e, he⟩ := highLabelEquiv rfl labels
  obtain ⟨bal, fit⟩ := balances hg admissible balance e he
  have high (x : W) : (n : ℤ) < h x := by
    have := (labels.mapsTo (Set.mem_univ x)).1
    omega
  have bounded (x : W) : |w x| ≤ (n : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast fit x
  have hsites : ((magnitudes w).erase 0).card = 4 := (card_magnitudes w).trans sites
  obtain ⟨many, exactSize⟩ := site_sizes e bal hsites
  have edges : edgeCount H = 12 := le_antisymm budget
    (Scaled.scaled_site_counts.1 hg ha)
  obtain ⟨activeCount, unique, ends⟩ := degree_saturation high bounded (by omega)
  have exactCard : (active w).card = 12 := activeCount.trans edges
  have nextExists (x : Active H h) : ∃ y : Active H h, H.Adj x y := by
    obtain ⟨y, hy, _⟩ := (unique x x.property).1
    exact ⟨⟨y, (ends hy).2⟩, hy⟩
  choose next edgeNext using nextExists
  have nextInj : Function.Injective next := by
    intro x y eq
    have ey := edgeNext y
    rw [← eq] at ey
    exact Subtype.ext ((unique (next x) (next x).property).2.unique (edgeNext x) ey)
  let σ : Equiv.Perm (Active H h) :=
    Equiv.ofBijective next (Finite.injective_iff_bijective.mp nextInj)
  have arc_iff (x y : Active H h) : H.Adj x y ↔ σ x = y := by
    refine ⟨fun hxy => Subtype.ext ((unique x x.property).1.unique (edgeNext x) hxy), ?_⟩
    rintro rfl
    exact edgeNext x
  have recurrence (x : Active H h) : w x = h (σ.symm x) - h (σ x) := by
    have predEdge := (arc_iff (σ.symm x) x).mpr (σ.apply_symm_apply x)
    have succEdge := edgeNext x
    have hin (y : W) : H.Adj y x ↔ y = (σ.symm x).val :=
      ⟨fun hy => (unique x x.property).2.unique hy predEdge, fun hy => hy.symm ▸ predEdge⟩
    have hout (y : W) : H.Adj x y ↔ y = (σ x).val :=
      ⟨fun hy => (unique x x.property).1.unique hy succEdge, fun hy => hy.symm ▸ succEdge⟩
    simp only [w, weight, Set.mem_ofPred_eq, hin, hout, sum_ite_eq', mem_univ, ite_true]
  refine ⟨edges, ⟨{
    active_card := by simpa [Active, w] using exactCard
    sites_card := hsites
    successor := σ
    arc_ends := ends
    arc_iff := arc_iff
    label_injective := fun _ _ eq => Subtype.ext (labels.injOn (Set.mem_univ _) (Set.mem_univ _) eq)
    labels_high := fun x => high x
    weights_bounded := fun x => bounded x
    weight_eq := recurrence
    no_fixed_point := fun x eq => oriented.asymm _ _ ((arc_iff x x).mpr eq) ((arc_iff x x).mpr eq)
    no_two_cycle := fun x eq => oriented.asymm _ _ (edgeNext x) ((arc_iff (σ x) x).mpr eq)
    site := ?_ }⟩⟩
  intro a ha'
  have aPos := Nat.pos_of_ne_zero (mem_erase.mp ha').1
  obtain ⟨x, y, z, s, hs, hx, hy, hz, hxy, hsum, hcover⟩ :=
    signed_triple e w bal ha' (exactSize (by omega) a ha')
  have hs0 : s ≠ 0 := by
    intro eq
    simp [eq] at hs
    omega
  have activeX : x ∈ active w := (mem_active w x).mpr (hx ▸ hs0)
  have activeY : y ∈ active w := (mem_active w y).mpr (hy ▸ hs0)
  have activeZ : z ∈ active w := (mem_active w z).mpr (hz ▸ neg_ne_zero.mpr hs0)
  have horder : h x < h y := by rw [he x, he y]; exact_mod_cast hxy
  have hadd : h x + h y = h z := by rw [he x, he y, he z]; exact_mod_cast hsum
  exact {
    first := ⟨x, activeX⟩
    second := ⟨y, activeY⟩
    minority := ⟨z, activeZ⟩
    majorityWeight := s
    magnitude := hs
    first_weight := hx
    second_weight := hy
    minority_weight := hz
    ordered := horder
    balance := hadd
    first_separated := by have := high y; change h x + n < h z; omega
    second_separated := by have := high x; change h y + n < h z; omega
    covers := fun v => by
      simpa only [group, mem_filter, mem_univ, true_and, Subtype.ext_iff] using hcover v.val }

#print axioms twelve_arc_structure

end D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites
