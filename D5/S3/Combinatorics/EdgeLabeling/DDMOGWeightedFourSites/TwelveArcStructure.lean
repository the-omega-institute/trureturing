/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/TwelveArcStructure
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/TwelveArcStructure
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.GroupTheory.Perm.Cycle.Type]
   utility: none
   digest: Four-site ornaments at the arc bound have separated triples and restricted cycles. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.Scaled
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! The equality case of the four-site arc lower bound for the original unshifted join
in Question 1.11 of arXiv:2611.10196v1. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites

open Finset AceskaLortRippergerSparsest14
open DDMOGThreeNodeOrnaments (Balanced group group_card_ge_three magnitudes)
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
    constructor
    · by_contra hx
      simp [indicator, S, hx] at ho
    · by_contra hy
      simp [indicator, S, hy] at hi

/-- A four-site attachment within the twelve-arc budget has exactly twelve arcs, all on
the active subtype, and every occupied magnitude has a separated signed triple. -/
private theorem equality_structure {V : Type} [Fintype V] {G : Digraph V} {g : V → ℤ}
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
    have incoming : inNeighbors H x = { (σ.symm x).val } := by
      ext y
      simp [inNeighbors, hin]
    have outgoing : outNeighbors H x = { (σ x).val } := by
      ext y
      simp [outNeighbors, hout]
    change weight H h x = _
    rw [weight_eq_neighbor_sums H h, incoming, outgoing, sum_singleton, sum_singleton]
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
  apply Classical.choice
  obtain ⟨x, y, z, s, hs, hx, hy, hz, hxy, hsum, hcover⟩ :=
    signed_triple e w bal ha' (exactSize (by omega) a ha')
  have hs0 : s ≠ 0 := by
    intro eq
    exact (mem_erase.mp ha').1 (by simpa [eq] using hs.symm)
  have activeX : x ∈ active w := (mem_active w x).mpr (hx ▸ hs0)
  have activeY : y ∈ active w := (mem_active w y).mpr (hy ▸ hs0)
  have activeZ : z ∈ active w := (mem_active w z).mpr (hz ▸ neg_ne_zero.mpr hs0)
  have horder : h x < h y := by rw [he x, he y]; exact_mod_cast hxy
  have hadd : h x + h y = h z := by rw [he x, he y, he z]; exact_mod_cast hsum
  refine ⟨{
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
      simpa only [group, mem_filter, mem_univ, true_and, Subtype.ext_iff] using hcover v.val }⟩

section Orbits

variable {H : Digraph W} {h : W → ℤ} {n : ℕ}

private abbrev Sites (H : Digraph W) (h : W → ℤ) := ↥((magnitudes (weight H h)).erase 0)

private noncomputable def occupied (v : Active H h) : Sites H h :=
  ⟨(weight H h v).natAbs, mem_erase.mpr
    ⟨by simpa using (mem_active _ _).mp v.property, mem_image.mpr ⟨v.val, mem_univ _, rfl⟩⟩⟩

private theorem opposite_separated (C : TwelveArcStructure n H h) (x y : Active H h)
    (opp : weight H h y = -weight H h x) : (n : ℤ) < |h y - h x| := by
  let a := occupied x
  let t := C.site a.val a.property
  have xIn := (t.covers x).mp rfl
  have yIn := (t.covers y).mp (by simp [a, occupied, opp])
  have nonzero : t.majorityWeight ≠ 0 := by
    rw [← t.first_weight]
    exact (mem_active _ _).mp t.first.property
  by_contra! noGap
  have bounds := abs_le.mp noGap
  have classify (v : Active H h) (hv : v = t.first ∨ v = t.second ∨ v = t.minority) :
      (weight H h v = t.majorityWeight ∧ h v + n < h t.minority) ∨
      (weight H h v = -t.majorityWeight ∧ h v = h t.minority) := by
    rcases hv with e | e | e
    · exact Or.inl ⟨e ▸ t.first_weight, e ▸ t.first_separated⟩
    · exact Or.inl ⟨e ▸ t.second_weight, e ▸ t.second_separated⟩
    · exact Or.inr ⟨e ▸ t.minority_weight, congrArg (fun u : Active H h => h u) e⟩
  rcases classify x xIn with ⟨hx, xGap⟩ | ⟨hx, xMinority⟩ <;>
    rcases classify y yIn with ⟨hy, yGap⟩ | ⟨hy, yMinority⟩ <;> omega

private theorem no_square (C : TwelveArcStructure n H h) (v : Active H h) :
    C.successor (C.successor (C.successor (C.successor v))) ≠ v := by
  let σ := C.successor
  intro eq
  have hσ : σ (σ (σ v)) = σ.symm v := by
    apply σ.injective
    rw [σ.apply_symm_apply]
    exact eq
  have hw := C.weight_eq (σ (σ v))
  change weight H h (σ (σ v)) = h (σ.symm (σ (σ v))) - h (σ (σ (σ v))) at hw
  rw [σ.symm_apply_apply, hσ] at hw
  have opp : weight H h (σ (σ v)) = -weight H h v := by
    rw [hw, C.weight_eq v]
    change h (σ v) - h (σ.symm v) = -(h (σ.symm v) - h (σ v))
    exact (neg_sub _ _).symm
  have separated := opposite_separated C v (σ (σ v)) opp
  have adj := C.weight_eq (σ v)
  change weight H h (σ v) = h (σ.symm (σ v)) - h (σ (σ v)) at adj
  rw [σ.symm_apply_apply] at adj
  have upper := C.weights_bounded (σ v)
  rw [adj, abs_sub_comm] at upper
  exact (not_lt_of_ge upper) separated

open Classical in
private theorem minority_sum (C : TwelveArcStructure n H h) :
    let minority (a : Sites H h) := (C.site a.val a.property).minority
    Function.Injective minority ∧
      (∑ a : Sites H h, weight H h (minority a)) = 0 := by
  let t (a : Sites H h) := C.site a.val a.property
  let w (v : Active H h) := weight H h v
  have siteOfMinority (a : Sites H h) : occupied (t a).minority = a := by
    apply Subtype.ext
    change (w (t a).minority).natAbs = a.val
    simp only [w, (t a).minority_weight, Int.natAbs_neg, (t a).magnitude]
  refine ⟨fun a b eq => (siteOfMinority a).symm.trans ((congrArg occupied eq).trans
    (siteOfMinority b)), ?_⟩
  have total : (∑ v : Active H h, w v) = 0 := by
    simp only [w, C.weight_eq, sum_sub_distrib]
    rw [Equiv.sum_comp C.successor.symm (fun v : Active H h => h v),
      Equiv.sum_comp C.successor (fun v : Active H h => h v), sub_self]
  have groupSum (a : Sites H h) :
      (∑ v ∈ univ.filter (fun v : Active H h => occupied v = a), w v) =
        (t a).majorityWeight := by
    have fiber : univ.filter (fun v : Active H h => occupied v = a) =
        {(t a).first, (t a).second, (t a).minority} := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      exact (show occupied v = a ↔ (w v).natAbs = a.val from Subtype.ext_iff).trans
        ((t a).covers v)
    have firstNe : (t a).first ≠ (t a).second := by
      intro eq
      exact (t a).ordered.ne (congrArg (fun v : Active H h => h v) eq)
    have firstMinority : (t a).first ≠ (t a).minority := by
      intro eq
      have sep := (t a).first_separated
      have he := congrArg (fun v : Active H h => h v) eq
      omega
    have secondMinority : (t a).second ≠ (t a).minority := by
      intro eq
      have sep := (t a).second_separated
      have he := congrArg (fun v : Active H h => h v) eq
      omega
    rw [fiber, sum_insert (by simp [firstNe, firstMinority]),
      sum_insert (by simp [secondMinority]), sum_singleton]
    simp only [w, (t a).first_weight, (t a).second_weight, (t a).minority_weight]
    omega
  have regroup := sum_fiberwise_of_maps_to (s := (univ : Finset (Active H h)))
    (t := (univ : Finset (Sites H h))) (g := occupied) (fun _ _ => mem_univ _) w
  simp_rw [groupSum] at regroup
  change ∑ a : Sites H h, w (t a).minority = 0
  simp only [w, (t _).minority_weight, sum_neg_distrib]
  rw [regroup, total, neg_zero]

open Classical in
private theorem not_all_step_orbits_three (C : TwelveArcStructure n H h) :
    ∃ v, C.successor (C.successor (C.successor
      (C.successor (C.successor (C.successor v))))) ≠ v := by
  by_contra! period
  let A := Active H h
  let σ := C.successor
  let τ (v : A) := σ (σ v)
  let L (v : A) := h v
  let w (v : A) := weight H h v
  have period (v : A) : τ (τ (τ v)) = v := period v
  have notFixed (v : A) : τ v ≠ v := C.no_two_cycle v
  have nextWeight (v : A) : w (τ v) = L (σ v) - L (σ (τ v)) := by
    simpa [w, τ, L, σ] using C.weight_eq (τ v)
  have stepBound (v : A) : |L (τ v) - L v| ≤ (n : ℤ) := by
    have eq : w (σ v) = L v - L (τ v) := by
      simpa [w, τ, L, σ] using C.weight_eq (σ v)
    rw [abs_sub_comm, ← eq]
    exact C.weights_bounded (σ v)
  let minority (a : Sites H h) := (C.site a.val a.property).minority
  let minorities : Finset A := univ.image minority
  obtain ⟨minorityInj, total⟩ := minority_sum C
  have four : minorities.card = 4 := by
    dsimp only [minorities]
    rw [card_image_of_injective _ minorityInj, card_univ]
    simpa [Sites] using C.sites_card
  have totalMinority : ∑ v ∈ minorities, w v = 0 := by
    dsimp only [minorities]
    rw [sum_image (fun _ _ _ _ eq => minorityInj eq)]
    exact total
  have hasMajority (v : A) : v ∉ minorities ∨ τ v ∉ minorities ∨ τ (τ v) ∉ minorities := by
    by_contra! allMinority
    let orbit : Finset A := {v, τ v, τ (τ v)}
    have ex : orbit ⊆ minorities := by
      intro x hx
      simp only [orbit, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact allMinority.1
      · exact allMinority.2.1
      · exact allMinority.2.2
    have firstNe : v ≠ τ v := (notFixed v).symm
    have twoNe : τ v ≠ τ (τ v) := (notFixed (τ v)).symm
    have lastNe : v ≠ τ (τ v) := by
      intro e
      apply notFixed v
      calc
        τ v = τ (τ (τ v)) := congrArg τ e
        _ = v := period v
    have three : orbit.card = 3 := by simp [orbit, firstNe, twoNe, lastNe]
    have zeroSum : ∑ x ∈ orbit, w x = 0 := by
      have first := nextWeight v
      have second := nextWeight (τ v)
      have third := nextWeight (τ (τ v))
      rw [period] at third
      dsimp only [orbit]
      rw [sum_insert (by simp [firstNe, lastNe]),
        sum_insert (by simp [twoNe]), sum_singleton]
      omega
    have one : (minorities \ orbit).card = 1 := by rw [card_sdiff_of_subset ex, four, three]
    obtain ⟨z, rest⟩ := card_eq_one.mp one
    have nonzero : w z ≠ 0 := (mem_active (weight H h) z.val).mp z.property
    have split := sum_sdiff (f := w) ex
    rw [rest, sum_singleton, zeroSum, totalMinority] at split
    omega
  let minLabel (v : A) := min (L v) (min (L (τ v)) (L (τ (τ v))))
  have inhabited : (univ : Finset A).Nonempty := by
    apply card_pos.mp
    rw [card_univ, C.active_card]
    decide
  obtain ⟨v, _, maximal⟩ := exists_max_image (univ : Finset A) minLabel inhabited
  have lower (u : A) : minLabel u ≤ L u ∧ minLabel u ≤ L (τ u) ∧
      minLabel u ≤ L (τ (τ u)) :=
    ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have upper (u : A) : L u ≤ minLabel u + n := by
    have b := abs_le.mp (stepBound u)
    have b' := abs_le.mp (stepBound (τ (τ u)))
    rw [period] at b'
    apply sub_le_iff_le_add.mp
    exact le_min (by omega) (le_min (by omega) (by omega))
  have chooseMajority {x : A} (hx : x ∉ minorities) :
      ∃ z : A, L x + n < L z := by
    let a := occupied x
    let t := C.site a.val a.property
    rcases (t.covers x).mp rfl with hfirst | hsecond | hminority
    · exact ⟨t.minority, hfirst ▸ t.first_separated⟩
    · exact ⟨t.minority, hsecond ▸ t.second_separated⟩
    · exact (hx (mem_image.mpr ⟨a, mem_univ _, hminority.symm⟩)).elim
  have impossible (x : A) (hx : x ∉ minorities) (lo : minLabel v ≤ L x) : False := by
    obtain ⟨z, hz⟩ := chooseMajority hx
    have mz := maximal z (mem_univ z)
    have uz := upper z
    omega
  rcases hasMajority v with hv | hv | hv
  · exact impossible v hv (lower v).1
  · exact impossible (τ v) hv (lower v).2.1
  · exact impossible (τ (τ v)) hv (lower v).2.2

private theorem remaining_partitions (parts : Multiset ℕ) (sum : parts.sum = 12)
    (allowed : ∀ a ∈ parts, 3 ≤ a ∧ a ≠ 4) (witness : ∃ a ∈ parts, ¬ a ∣ 6) :
    parts = {12} ∨ parts = {3, 9} ∨ parts = {5, 7} := by
  obtain ⟨a, ha, hdiv⟩ := witness
  have aAllowed := allowed a ha
  have aFive : 5 ≤ a := by
    by_contra! lt
    have eq : a = 3 := by omega
    exact hdiv (by rw [eq]; decide)
  have aSix : a ≠ 6 := fun eq => hdiv (by rw [eq])
  obtain ⟨rest, rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.sum_cons] at sum
  cases rest using Multiset.induction_on with
  | empty =>
    simp only [Multiset.sum_zero, add_zero] at sum
    exact Or.inl (by rw [sum]; rfl)
  | cons b tail =>
    have bAllowed := allowed b (by simp)
    rw [Multiset.sum_cons] at sum
    cases tail using Multiset.induction_on with
    | empty =>
      simp only [Multiset.sum_zero, add_zero] at sum
      have options : (a = 9 ∧ b = 3) ∨ (a = 7 ∧ b = 5) ∨ (a = 5 ∧ b = 7) := by
        omega
      rcases options with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr (by decide))
      · exact Or.inr (Or.inr (by decide))
    | cons c left =>
      have cAllowed := allowed c (by simp)
      rw [Multiset.sum_cons] at sum
      cases left using Multiset.induction_on with
      | empty =>
        simp only [Multiset.sum_zero, add_zero] at sum
        omega
      | cons d more =>
        have dAllowed := allowed d (by simp)
        rw [Multiset.sum_cons] at sum
        omega

open Classical in
private theorem successor_cycle_type (C : TwelveArcStructure n H h) :
    C.successor.cycleType = {12} ∨ C.successor.cycleType = {3, 9} ∨
      C.successor.cycleType = {5, 7} := by
  let σ := C.successor
  have support : σ.support = univ := eq_univ_of_forall fun x =>
    Equiv.Perm.mem_support.mpr (C.no_fixed_point x)
  have total : σ.cycleType.sum = 12 := by
    rw [σ.sum_cycleType, support, card_univ, C.active_card]
  have allowed (a : ℕ) (ha : a ∈ σ.cycleType) : 3 ≤ a ∧ a ≠ 4 := by
    have two := Equiv.Perm.two_le_of_mem_cycleType ha
    have excludes (k : ℕ) (neq : ∀ v, (σ ^ k) v ≠ v) : a ≠ k := by
      intro ak
      obtain ⟨c, hc, hcard⟩ := Multiset.mem_map.mp (σ.cycleType_def ▸ ha)
      change c ∈ σ.cycleFactorsFinset at hc
      obtain ⟨v, hv⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
      have length : (σ.cycleOf v).support.card = k := by
        rw [← Equiv.Perm.cycle_is_cycleOf hv hc]
        exact hcard.trans ak
      have period := σ.pow_mod_card_support_cycleOf_self_apply k v
      rw [length, Nat.mod_self, pow_zero, Equiv.Perm.one_apply] at period
      exact neq v period.symm
    have notTwo := excludes 2 (by
      simpa only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply] using C.no_two_cycle)
    have notFour := excludes 4 (by
      simpa only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply] using no_square C)
    exact ⟨by omega, notFour⟩
  apply remaining_partitions _ total allowed
  by_contra! allDivide
  have order : orderOf σ ∣ 6 := by
    rw [← σ.lcm_cycleType]
    exact Multiset.lcm_dvd.mpr allDivide
  have pow := orderOf_dvd_iff_pow_eq_one.mp order
  obtain ⟨v, hv⟩ := not_all_step_orbits_three C
  have ev := congrArg (fun p : Equiv.Perm (Active H h) => p v) pow
  apply hv
  simpa only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using ev

end Orbits

open Classical in
/-- At the twelve-arc bound the successor has cycle type 12, 3 + 9, or 5 + 7. -/
theorem twelve_arc_structure {V : Type} [Fintype V] {G : Digraph V} {g : V → ℤ}
    {H : Digraph W} {h : W → ℤ} (hg : IsDDMLabeling G g)
    (ha : UnshiftedAttachment 4 G g H h) (budget : edgeCount H ≤ 12) :
    edgeCount H = 12 ∧ ∃ C : TwelveArcStructure (Fintype.card V) H h,
      C.successor.cycleType = {12} ∨ C.successor.cycleType = {3, 9} ∨
        C.successor.cycleType = {5, 7} := by
  obtain ⟨edges, ⟨C⟩⟩ := equality_structure hg ha budget
  exact ⟨edges, C, successor_cycle_type C⟩

#print axioms twelve_arc_structure

namespace Saturation

export DDMOGWeightedFourSites (site_sizes degree_saturation)

end Saturation

end D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites
