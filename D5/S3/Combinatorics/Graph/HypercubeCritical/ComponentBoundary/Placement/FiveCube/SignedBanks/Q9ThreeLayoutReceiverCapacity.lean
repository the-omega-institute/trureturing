/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThreeLayoutReceiverCapacity
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Signed transport and separation bound the capacity of three two-colour layouts. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenSquareOrbitCapacity

/-! Exterior parity identifies actual receivers in the opposite colour's pure
banks, tightening the adjacent-pair packing bound. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThreeLayoutReceiverCapacity

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q IsBalanced IsSwitching)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCubeComponentBoundary (directions mem_directions regular_directions exterior_even)
open Q9IsotropicHuang (parity)
open Q9ChosenBankTransport (chosenSupport transverse lift maskWord mem_chosenSupport_iff)
open Q9ChosenSquareOrbitCapacity
open private masks mem_masks axes mem_axes support supportTable supportTable_complete contactFree
  contactFree_support noContact_chosenSlice freeWeight_chosenSlice from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenSquareOrbitCapacity
open private flip_lift_free flip_lift_transverse from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator

local notation "flip" => BalancedCriticalSpectrum.flip

inductive Layout where
  | fullyPure | emptyFirst | emptySecond
  deriving DecidableEq

def Layout.red : Layout → List Mask
  | .fullyPure => [1, 2, 3, 4, 5, 7, 11, 13]
  | .emptyFirst => [1, 2, 5, 6, 11, 15]
  | .emptySecond => [1, 2, 3, 5, 6, 9, 10]

def Layout.blue (L : Layout) : List Mask :=
  masks.filter fun p => !L.red.contains p && (L == .fullyPure || p != 0)

private def count (S : List Mask) (p : Mask) : ℕ :=
  (axes.filter fun i => S.contains (maskFlip p i)).length

private def Force (colour : List Mask) (b : Bool) (S : List Mask) (p : Mask) : Prop :=
  p ∉ colour ∧ maskParity p ≠ b ∧ count S p % 2 = 1

private instance (colour : List Mask) (b : Bool) (S : List Mask) (p : Mask) :
    Decidable (Force colour b S p) := by unfold Force; infer_instance

private def allowed (colour : List Mask) (b : Bool) (S T : List Mask) : Bool :=
  masks.all fun p => decide (Force colour b S p → count S p = 3 ∧ count T p = 0)

private def compatible (colour : List Mask) (b : Bool) (S T : List Mask) : Bool :=
  masks.all fun p => decide (Force colour b S p → p ∉ T)

private def table (L : Layout) (b : Bool) : List (List Mask × List Mask) :=
  (supportTable L.red b).flatMap fun R =>
    (supportTable L.blue b).filterMap fun B =>
      if allowed L.red b R B && allowed L.blue b B R then some (R, B) else none

private def fits (L : Layout) (b : Bool) (x y : List Mask × List Mask) : Bool :=
  contactFree x.1 y.2 && contactFree y.1 x.2 &&
    compatible L.red b x.1 y.2 && compatible L.blue b x.2 y.1 &&
    compatible L.red (!b) y.1 x.2 && compatible L.blue (!b) y.2 x.1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem table_capacity (L : Layout) (b : Bool) :
    (table L b).all (fun x => (table L (!b)).all fun y =>
      !fits L b x y || decide (x.1.length + x.2.length + (y.1.length + y.2.length) ≤ 8)) = true := by
  cases L <;> cases b <;> decide

private theorem mem_support {v : Slice} {p : Mask} : p ∈ support v ↔ v p ≠ 0 := by
  simp [support, mem_masks]

private theorem degree_absent {C : Finset (Q 9)} {σ : Q 9 → ℝ} {top : Bool}
    {colour : List Mask} (hs : IsSwitching C σ)
    (hcolour : ∀ p, maskWord p ∈ chosenSupport C top → p ∈ colour)
    (u : Q 5) (p : Mask) (hp : p ∉ colour) (hpar : maskParity p ≠ sliceParity top u) :
    (directions C (lift u (maskWord p))).card =
      count (support (chosenSlice C σ top u)) p := by
  classical
  have hx : parity (lift u (maskWord p)) ≠ top := fun h =>
    hpar ((maskParity_eq_sliceParity top u p).mp h)
  have hop : parity (lift u (maskWord p)) = !top := by
    cases top <;> cases h : parity (lift u (maskWord p)) <;> simp_all
  have hchosen (i : Fin 9) : parity (flip (lift u (maskWord p)) i) = top := by
    rw [parity_flip, hop, Bool.not_not]
  let available := axes.filter fun i => (support (chosenSlice C σ top u)).contains (maskFlip p i)
  have hnd : available.Nodup := (List.nodup_finRange 4).filter _
  have hEq : directions C (lift u (maskWord p)) = available.toFinset.map transverse := by
    ext k
    refine Fin.addCases (m := 5) (n := 4) (motive := fun k => _ ↔ _)
      (fun i => ?_) (fun i => ?_) k
    · have hfree : flip (lift u (maskWord p)) (i.castAdd 4) ∉ C := by
        intro h
        apply hp
        apply hcolour
        refine mem_chosenSupport_iff.mpr ⟨flip u i, ?_, ?_⟩
        · simpa only [flip_lift_free] using h
        · simpa only [flip_lift_free] using hchosen (i.castAdd 4)
      have hnot : i.castAdd 4 ∉ available.toFinset.map transverse := by
        intro h
        obtain ⟨j, _, he⟩ := mem_map.mp h
        have hv := congrArg Fin.val he
        change 5 + j.val = i.val at hv
        omega
      simpa only [mem_directions, hnot, iff_false] using hfree
    · change (transverse i ∈ directions C (lift u (maskWord p))) ↔
        transverse i ∈ available.toFinset.map transverse
      have hpr : parity (lift u (maskWord (maskFlip p i))) = top := by
        rw [maskWord_flip, ← flip_lift_transverse]
        exact hchosen (transverse i)
      rw [maskWord_flip] at hpr
      simp [available, mem_axes, mem_directions, mem_support,
        chosenSlice_ne_zero_iff hs, chosenAt, maskWord_flip, flip_lift_transverse, hpr]
  rw [hEq, card_map, List.toFinset_card_of_nodup hnd]
  rfl

open Classical in
private theorem forced_mem {C : Finset (Q 9)} {σ : Q 9 → ℝ} {top : Bool}
    {colour : List Mask} (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hs : IsSwitching C σ) (hcolour : ∀ p, maskWord p ∈ chosenSupport C top → p ∈ colour)
    {u : Q 5} {p : Mask}
    (h : Force colour (sliceParity top u) (support (chosenSlice C σ top u)) p) :
    lift u (maskWord p) ∈ C ∧ count (support (chosenSlice C σ top u)) p = 3 := by
  have hc := degree_absent hs hcolour u p h.1 h.2.1
  have hi : lift u (maskWord p) ∈ C := by
    by_contra he
    obtain ⟨k, hk⟩ := exterior_even C hr ⟨σ, hs⟩ _ he
    have hm := h.2.2
    omega
  exact ⟨hi, hc.symm.trans (regular_directions C hr hi)⟩

private theorem count_other_zero {S : List Mask} {p : Mask}
    (h : ∀ i : Fin 4, maskFlip p i ∉ S) : count S p = 0 := by
  have he : axes.filter (fun i => S.contains (maskFlip p i)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro i _
    simpa using h i
  unfold count
  rw [he]
  rfl

open Classical in
private theorem allowed_of_geometry {C D : Finset (Q 9)} {σ τ : Q 9 → ℝ} {top : Bool}
    {colour : List Mask}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hs : IsSwitching C σ) (ht : IsSwitching D τ)
    (hcolour : ∀ p, maskWord p ∈ chosenSupport C top → p ∈ colour)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, ¬ (hypercube 9).Adj x y) (u : Q 5) :
    allowed colour (sliceParity top u) (support (chosenSlice C σ top u))
      (support (chosenSlice D τ top u)) = true := by
  apply List.all_eq_true.mpr
  intro p _
  apply decide_eq_true
  intro h
  obtain ⟨hp, hc⟩ := forced_mem hr hs hcolour h
  refine ⟨hc, count_other_zero fun i hi => ?_⟩
  have hD := (chosenSlice_ne_zero_iff ht top u (maskFlip p i)).mp (mem_support.mp hi)
  have hy := (mem_filter.mp hD).2.1
  rw [maskWord_flip, ← flip_lift_transverse] at hy
  exact hsep _ hp _ hy (BalancedCriticalSpectrum.flip_adj _ _)

open Classical in
private theorem compatible_of_geometry {C D : Finset (Q 9)} {σ τ : Q 9 → ℝ} {top : Bool}
    {colour : List Mask}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hs : IsSwitching C σ) (ht : IsSwitching D τ)
    (hcolour : ∀ p, maskWord p ∈ chosenSupport C top → p ∈ colour)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, ¬ (hypercube 9).Adj x y) (u : Q 5) :
    compatible colour (sliceParity top u) (support (chosenSlice C σ top u))
      (support (chosenSlice D τ top (flip u 0))) = true := by
  apply List.all_eq_true.mpr
  intro p _
  apply decide_eq_true
  intro h hp
  have hc := (forced_mem hr hs hcolour h).1
  have hD := (chosenSlice_ne_zero_iff ht top (flip u 0) p).mp (mem_support.mp hp)
  have hy := (mem_filter.mp hD).2.1
  rw [← flip_lift_free] at hy
  exact hsep _ hc _ hy (BalancedCriticalSpectrum.flip_adj _ _)

open Classical in
/-- The fully pure layout and the two layouts with one empty bank allow at most 128 chosen vertices.
Odd exterior incidence forces the additional cross-colour exclusions. -/
theorem chosen_total_le (L : Layout) {R B : Finset (Q 9)} {top : Bool}
    (hR : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3)
    (hB : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3)
    (hbR : IsBalanced R) (hbB : IsBalanced B)
    (hred : ∀ p, maskWord p ∈ chosenSupport R top → p ∈ L.red)
    (hblue : ∀ p, maskWord p ∈ chosenSupport B top → p ∈ L.blue)
    (hcontact : NoChosenContact R B top)
    (hsep : ∀ x ∈ R, ∀ y ∈ B, ¬ (hypercube 9).Adj x y) :
    (R.filter (fun x => parity x = top)).card + (B.filter (fun x => parity x = top)).card ≤ 128 := by
  obtain ⟨σ, hs⟩ := hbR
  obtain ⟨τ, ht⟩ := hbB
  let code (u : Q 5) :=
    (support (chosenSlice R σ top u), support (chosenSlice B τ top u))
  have hsep' : ∀ x ∈ B, ∀ y ∈ R, ¬ (hypercube 9).Adj x y := by
    intro x hx y hy hadj
    exact hsep y hy x hx hadj.symm
  have hm (u : Q 5) : code u ∈ table L (sliceParity top u) := by
    refine List.mem_flatMap.mpr ⟨_, supportTable_complete
      (admissible_chosenSlice hR hs hred u), ?_⟩
    apply List.mem_filterMap.mpr
    refine ⟨_, supportTable_complete (admissible_chosenSlice hB ht hblue u), ?_⟩
    simp [code, allowed_of_geometry hR hs ht hred hsep,
      allowed_of_geometry hB ht hs hblue hsep']
  have hc (u : Q 5) : compatible L.red (sliceParity top u) (code u).1 (code (flip u 0)).2 = true :=
    compatible_of_geometry hR hs ht hred hsep u
  have hd (u : Q 5) : compatible L.blue (sliceParity top u) (code u).2 (code (flip u 0)).1 = true :=
    compatible_of_geometry hB ht hs hblue hsep' u
  have hn (u : Q 5) : contactFree (code u).1 (code (flip u 0)).2 = true :=
    contactFree_support (noContact_chosenSlice hs ht hcontact u)
  have hf (u : Q 5) : fits L (sliceParity top u) (code u) (code (flip u 0)) = true := by
    have hc' := hc (flip u 0)
    have hd' := hd (flip u 0)
    have hn' := hn (flip u 0)
    simp only [sliceParity_flip, BalancedCriticalSpectrum.flip_flip] at hc' hd' hn'
    simp [fits, hn, hn', hc, hc', hd, hd']
  rw [chosen_card_eq_sum, chosen_card_eq_sum, ← sum_add_distrib]
  change ∑ u, chosenWeight R B top u ≤ 16 * 8
  apply sum_le_sixteen_mul_of_pair_bound
  intro u
  have hb := hm (flip u 0)
  rw [sliceParity_flip] at hb
  have h := List.all_eq_true.mp (List.all_eq_true.mp (table_capacity L _) _ (hm u)) _ hb
  rw [hf u] at h
  simpa [code, ← freeWeight_chosenSlice hs ht, freeWeight, weight] using h

#print axioms chosen_total_le

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThreeLayoutReceiverCapacity
