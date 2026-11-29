/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9PurePairInvariance
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.InformationTheory.Hamming]
   utility: none
   digest: Opposite pure banks pack their two-flip orbit closures in a common parity bank. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity

/-! The two forbidden corrections pack both orbit closures in one parity fibre. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PurePairInvariance

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q flip flip_apply_same)
open BalancedCubeGirth (flip_comm)
open Q9InactiveContactFibre (restrictToFibre)
open Q9IsotropicHuang (parity)
open Q9MinimumDistanceOperator (minimumDisplacements)
open private five_axis_parity_fibre_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity
open private diff_pair flip_same_fibre from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private minimumDisplacements_swap_two from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoCenter
open private differingAxes mem_minimumDisplacements parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private at_most_one_pure_interior from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PureFibreEdgeCapacity

private theorem two_flip_involutive (j k : Fin 9) :
    Function.Involutive (fun x : Q 9 => flip (flip x j) k) := by
  intro x
  change flip (flip (flip (flip x j) k) j) k = x
  simp only [flip_comm (flip x j) k j, BalancedCriticalSpectrum.flip_flip]

open Classical in
private theorem orbit_closure_card (S : Finset (Q 9)) (j k : Fin 9) :
    let σ := fun x : Q 9 => flip (flip x j) k
    (S ∪ S.image σ).card = S.card + (S \ S.image σ).card := by
  intro σ
  have hcard := card_sdiff_add_card S (S.image σ)
  rw [card_image_of_injective S (two_flip_involutive j k).injective] at hcard
  simpa only [Nat.add_comm] using hcard.symm

open Classical in
private theorem orbit_closure_subset (S : Finset (Q 9)) (b : Bool) (z : Q 9)
    (A : Finset (Fin 9)) {j k : Fin 9} (hj : j ∈ A) (hk : k ∈ A) :
    let L := (restrictToFibre S A z).filter (fun x => parity x = b)
    let σ := fun x : Q 9 => flip (flip x j) k
    L ∪ L.image σ ⊆ (restrictToFibre univ A z).filter (fun x => parity x = b) := by
  intro L σ
  apply union_subset
  · intro x hx
    obtain ⟨hx, hp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩, hp⟩
  · apply image_subset_iff.mpr
    intro x hx
    obtain ⟨hx, hp⟩ := mem_filter.mp hx
    have hf := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · intro l hl
      exact ((flip_same_fibre (z := flip x j) hk) l hl).trans
        (((flip_same_fibre (z := x) hj) l hl).trans (hf l hl))
    · simp only [σ, parity_flip, Bool.not_not, hp]

open Classical in
/-- A bank and its two-flip image use at most the sixteen points of its parity fibre. -/
theorem fibre_orbit_capacity (S : Finset (Q 9)) (b : Bool) (z : Q 9)
    (e : Fin 5 ↪ Fin 9) {j k : Fin 9} (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) :
    let L := (restrictToFibre S (univ.map e) z).filter (fun x => parity x = b)
    let σ := fun x : Q 9 => flip (flip x j) k
    L.card + (L \ L.image σ).card ≤ 16 := by
  intro L σ
  have h := card_le_card (orbit_closure_subset S b z (univ.map e) hj hk)
  rw [five_axis_parity_fibre_card e z b] at h
  rw [← orbit_closure_card L j k]
  exact h

open Classical in
/-- The transported left closure and the right closure are disjoint in a common
sixteen-point parity bank. A nonempty left bank excludes a full orbit on the right. -/
theorem adjacent_fibre_orbit_packing {C D : Finset (Q 9)} (b : Bool) (z : Q 9)
    (e : Fin 5 ↪ Fin 9) {i j k : Fin 9} (hi : i ∉ univ.map e)
    (hj : j ∈ univ.map e) (hk : k ∈ univ.map e)
    (hmj : ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hmk : ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2) :
    let A := univ.map e
    let L := (restrictToFibre C A z).filter (fun x => parity x = b)
    let R := (restrictToFibre D A (flip z i)).filter (fun x => parity x = b)
    let σ := fun x : Q 9 => flip (flip x j) k
    let Lc := L ∪ L.image σ
    let Rc := R ∪ R.image σ
    let T := Lc.image (fun x : Q 9 => flip (flip x i) j)
    let F := (restrictToFibre univ A (flip z i)).filter (fun x => parity x = b)
    Disjoint T Rc ∧ T ⊆ F ∧ Rc ⊆ F ∧ F.card = 16 ∧
      L.card + R.card + (L \ L.image σ).card + (R \ R.image σ).card ≤ 16 := by
  intro A L R σ Lc Rc T F
  let tau (l : Fin 9) (x : Q 9) := flip (flip x i) l
  have hinv : Function.Involutive σ := two_flip_involutive j k
  have htransport : tau j ∘ σ = tau k := by
    funext x
    change flip (flip (flip (flip x j) k) i) j = flip (flip x i) k
    rw [flip_comm (flip x j) k i, flip_comm x j i,
      flip_comm (flip (flip x i) j) k j, BalancedCriticalSpectrum.flip_flip]
  have hcomm : σ ∘ tau j = tau j ∘ σ := by
    rw [htransport]
    funext x
    change flip (flip (flip (flip x i) j) j) k = flip (flip x i) k
    rw [BalancedCriticalSpectrum.flip_flip]
  have hT : T = L.image (tau j) ∪ L.image (tau k) := by
    change (L ∪ L.image σ).image (tau j) = _
    rw [image_union, image_image, htransport]
  have hLc : Lc.image σ = Lc := by
    have htwice : σ ∘ σ = id := funext hinv
    dsimp only [Lc]
    rw [image_union, image_image, htwice, image_id, union_comm]
  have hTc : T.image σ = T := calc
    T.image σ = (Lc.image σ).image (tau j) := by
      change (Lc.image (tau j)).image σ = _
      simp only [image_image, hcomm]
    _ = T := by rw [hLc]
  have hmove (l : Fin 9) (hl : l ∈ A) : L.image (tau l) ⊆ F := by
    apply image_subset_iff.mpr
    intro x hx
    obtain ⟨hx, hp⟩ := mem_filter.mp hx
    have hf := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · intro a ha
      have hal : a ≠ l := fun h => ha (h.symm ▸ hl)
      by_cases hai : a = i
      · subst a
        simp [tau, BalancedCriticalSpectrum.flip, hal, hf i hi]
      · simp [tau, BalancedCriticalSpectrum.flip, hal, hai, hf a ha]
    · simp only [tau, parity_flip, Bool.not_not, hp]
  have hleft : T ⊆ F := by
    rw [hT]
    exact union_subset (hmove j hj) (hmove k hk)
  have hright : Rc ⊆ F := orbit_closure_subset D b (flip z i) A hj hk
  have hforbidden (l : Fin 9) (hl : l ∈ A)
      (hm : ({i, l} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2) :
      Disjoint (L.image (tau l)) R := by
    apply disjoint_left.mpr
    intro y hyL hyR
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hyL
    obtain ⟨hx, hp⟩ := mem_filter.mp hx
    have hil : i ≠ l := fun h => hi (h.symm ▸ hl)
    have hd : differingAxes x (tau l x) = {i, l} := diff_pair x hil
    have hdist : hammingDist x (tau l x) = 2 := by
      change (differingAxes x (tau l x)).card = 2
      rw [hd, card_pair hil]
    exact hm (mem_minimumDisplacements.mpr
      ⟨x, (mem_filter.mp hx).1, tau l x, (mem_filter.mp (mem_filter.mp hyR).1).1, hp, hdist, hd⟩)
  have hbase : Disjoint T R := by
    rw [hT]
    apply disjoint_left.mpr
    intro y hyL hyR
    rcases mem_union.mp hyL with hyL | hyL
    · exact disjoint_left.mp (hforbidden j hj hmj) hyL hyR
    · exact disjoint_left.mp (hforbidden k hk hmk) hyL hyR
  have hdisj : Disjoint T Rc := by
    apply disjoint_left.mpr
    intro y hyT hyR
    rcases mem_union.mp hyR with hyR | hyR
    · exact disjoint_left.mp hbase hyT hyR
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hyR
      have hback : x ∈ T := by
        rw [← hTc]
        exact mem_image.mpr ⟨σ x, hyT, hinv x⟩
      exact disjoint_left.mp hbase hback hx
  have hF : F.card = 16 := five_axis_parity_fibre_card e (flip z i) b
  have hsum := card_le_card (union_subset hleft hright)
  rw [card_union_of_disjoint hdisj, hF] at hsum
  have hTcard : T.card = Lc.card :=
    card_image_of_injective Lc (two_flip_involutive i j).injective
  rw [hTcard, show Lc.card = _ from orbit_closure_card L j k,
    show Rc.card = _ from orbit_closure_card R j k] at hsum
  change L.card + (L \ L.image σ).card + (R.card + (R \ R.image σ).card) ≤ 16 at hsum
  exact ⟨hdisj, hleft, hright, hF, by omega⟩

open Classical in
/-- A nonempty opposite-colour neighbour excludes at least two slots from the closure. -/
theorem adjacent_fibre_orbit_capacity_fourteen {C D : Finset (Q 9)} (b : Bool) (z : Q 9)
    (e : Fin 5 ↪ Fin 9) {i j k : Fin 9} (hi : i ∉ univ.map e)
    (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmj : ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hmk : ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2) :
    let A := univ.map e
    let L := (restrictToFibre C A z).filter (fun x => parity x = b)
    let R := (restrictToFibre D A (flip z i)).filter (fun x => parity x = b)
    let σ := fun x : Q 9 => flip (flip x j) k
    L.Nonempty → R.card + (R \ R.image σ).card ≤ 14 := by
  intro A L R σ hne
  obtain ⟨_, _, _, _, hpack⟩ := adjacent_fibre_orbit_packing b z e hi hj hk hmj hmk
  change L.card + R.card + (L \ L.image σ).card + (R \ R.image σ).card ≤ 16 at hpack
  obtain ⟨x, hx⟩ := hne
  have hbit : σ x j = !(x j) := by
    change flip (flip x j) k j = !(x j)
    rw [show flip (flip x j) k j = flip x j j from Function.update_of_ne hjk _ _,
      flip_apply_same]
  have hne' : x ≠ σ x := by
    intro he
    have h := (congrFun he j).trans hbit
    cases hval : x j <;> simp [hval] at h
  have hsub : ({x, σ x} : Finset (Q 9)) ⊆ L ∪ L.image σ := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact mem_union.mpr (Or.inl hx)
    · obtain rfl := mem_singleton.mp hy
      exact mem_union.mpr (Or.inr (mem_image_of_mem σ hx))
  have htwo := card_le_card hsub
  rw [card_pair hne', orbit_closure_card L j k] at htwo
  change 2 ≤ L.card + (L \ L.image σ).card at htwo
  omega

open Classical in
/-- The two edge bounds charge four matched pure patterns. Each of the other
three contributes at most fourteen, with two additional slots for a pure interior. -/
theorem seven_pure_two_opposite_edges_orbit_budget
    (P M E₁ E₂ : Finset (Q 4)) (n r : Q 4 → ℕ) (d : ℕ)
    (hP : P.card = 7) (hM : M.card = 9) (hPM : Disjoint P M)
    (hE₁ : E₁.card = 2) (hE₂ : E₂.card = 2) (hdisj : Disjoint E₁ E₂) (hsub : E₁ ∪ E₂ ⊆ P)
    (hpair₁ : (∑ p ∈ E₁, (n p + r p)) ≤ 16) (hpair₂ : (∑ p ∈ E₂, (n p + r p)) ≤ 16)
    (hcap : ∀ p ∈ P, n p + r p ≤ 16)
    (hexposed : ∀ p ∈ P, (∃ i : Fin 4, flip p i ∈ M) → n p + r p ≤ 14)
    (hoccupancy : 75 + d ≤ ∑ p ∈ P, n p) :
    let U := P \ (E₁ ∪ E₂)
    let Iout := U.filter (fun p => ¬ ∃ i : Fin 4, flip p i ∈ M)
    d + (∑ p ∈ P, r p) + 24 ≤ 23 + 2 * Iout.card ∧ (2 ≤ d → False) := by
  intro U Iout
  have hU : U ⊆ P := fun _ hp => (mem_sdiff.mp hp).1
  have hends : (E₁ ∪ E₂).card = 4 := by
    rw [card_union_of_disjoint hdisj, hE₁, hE₂]
  have hcounts := card_sdiff_add_card_eq_card hsub
  change U.card + (E₁ ∪ E₂).card = P.card at hcounts
  have hthree : U.card = 3 := by omega
  have hI : Iout.card ≤ 1 := by
    have hsubI : Iout ⊆ P.filter (fun p => ¬ ∃ i : Fin 4, flip p i ∈ M) := by
      intro p hp
      obtain ⟨hu, hi⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hU hu, hi⟩
    exact (card_le_card hsubI).trans (at_most_one_pure_interior P M hPM (by omega))
  let flag (p : Q 4) : ℕ := if p ∈ Iout then 1 else 0
  have hflag : (∑ p ∈ U, flag p) = Iout.card := by
    have hfilter : U.filter (fun p => p ∈ Iout) = Iout := by
      ext p
      exact ⟨fun hp => (mem_filter.mp hp).2,
        fun hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, hp⟩⟩
    simp only [flag, sum_boole, Nat.cast_id, hfilter]
  have houtside : (∑ p ∈ U, (n p + r p)) ≤ 42 + 2 * Iout.card := calc
    _ ≤ ∑ p ∈ U, (14 + 2 * flag p) := by
      apply sum_le_sum
      intro p hp
      by_cases hm : ∃ i : Fin 4, flip p i ∈ M
      · have hnot : p ∉ Iout := fun hi => (mem_filter.mp hi).2 hm
        simpa [flag, hnot] using hexposed p (hU hp) hm
      · have hin : p ∈ Iout := mem_filter.mpr ⟨hp, hm⟩
        simpa [flag, hin] using hcap p (hU hp)
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, hflag, sum_const, nsmul_eq_mul, hthree]
      rfl
  have hsum := sum_sdiff (f := fun p => n p + r p) hsub
  change (∑ p ∈ U, (n p + r p)) + (∑ p ∈ E₁ ∪ E₂, (n p + r p)) =
    (∑ p ∈ P, (n p + r p)) at hsum
  rw [sum_union hdisj, sum_add_distrib (s := P)] at hsum
  have hbudget : d + (∑ p ∈ P, r p) + 24 ≤ 23 + 2 * Iout.card := by omega
  refine ⟨hbudget, ?_⟩
  have hsmall : d + (∑ p ∈ P, r p) ≤ 1 := by omega
  intro hd
  omega

open Classical in
/-- The two-flip orbit packing rules out disjoint opposite pure edges once the
mixed deficit is at least two. Each edge is oriented from the C bank to the D bank. -/
theorem seven_pure_no_disjoint_opposite_edges {C D : Finset (Q 9)} (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9) (lift : Q 4 → Q 9)
    (hout : ∀ i : Fin 4, g i ∉ univ.map e)
    {j k : Fin 9} (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmissing : ∀ i ∉ univ.map e,
      ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2 ∧
      ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hCD : Disjoint C D) (deficit : ℕ) (hd2 : 2 ≤ deficit) :
    let A := univ.map e
    let bank (S : Finset (Q 9)) (p : Q 4) :=
      (S.filter (fun x => parity x = b)).filter (fun x => (fun i => x (g i)) = p)
    let P := univ.filter (fun p => ((bank C p).Nonempty ∧ bank D p = ∅) ∨
      (bank C p = ∅ ∧ (bank D p).Nonempty))
    let M := univ.filter (fun p => (bank C p).Nonempty ∧ (bank D p).Nonempty)
    let occ (p : Q 4) := (bank C p).card + (bank D p).card
    P.card = 7 → M.card = 9 → Disjoint P M → (75 + deficit ≤ ∑ p ∈ P, occ p) →
    (∀ S p, (restrictToFibre S A (lift p)).filter (fun x => parity x = b) = bank S p) →
    (∀ S p i, (restrictToFibre S A (flip (lift p) (g i))).filter
      (fun x => parity x = b) = bank S (flip p i)) →
    ∀ (p r : Q 4) (i l : Fin 4),
      p ∈ P → flip p i ∈ P → r ∈ P → flip r l ∈ P →
      (bank C p).Nonempty → (bank D (flip p i)).Nonempty →
      (bank C r).Nonempty → (bank D (flip r l)).Nonempty →
      Disjoint ({p, flip p i} : Finset (Q 4)) {r, flip r l} → False := by
  intro A bank P M occ hpure hm9 hdis hpureOcc hrawLeft hrawRight
  let U := C ∪ D
  have hbankUnion (p : Q 4) : bank U p = bank C p ∪ bank D p := by
    ext x
    simp only [U, bank, mem_filter, mem_union]
    tauto
  have hsumOcc (p : Q 4) : (bank U p).card = occ p := by
    rw [hbankUnion, card_union_of_disjoint]
    exact disjoint_left.mpr fun x hx hy => disjoint_left.mp hCD
      (mem_filter.mp (mem_filter.mp hx).1).1 (mem_filter.mp (mem_filter.mp hy).1).1
  have hflipNe (p : Q 4) (i : Fin 4) : flip p i ≠ p := by
    intro he
    have h := congrFun he i
    cases hi : p i <;> simp [BalancedCriticalSpectrum.flip, hi] at h
  let σ (x : Q 9) := BalancedCriticalSpectrum.flip (BalancedCriticalSpectrum.flip x j) k
  let splitOrbits (p : Q 4) := (bank U p \ (bank U p).image σ).card
  have hUseC (p : Q 4) (hp : p ∈ P) (hC : (bank C p).Nonempty) :
      bank U p = bank C p := by
    rw [hbankUnion]
    rcases (mem_filter.mp hp).2 with h | h
    · rw [h.2, union_empty]
    · exact (hC.ne_empty h.1).elim
  have hUseD (p : Q 4) (hp : p ∈ P) (hD : (bank D p).Nonempty) :
      bank U p = bank D p := by
    rw [hbankUnion]
    rcases (mem_filter.mp hp).2 with h | h
    · exact (hD.ne_empty h.2).elim
    · rw [h.1, empty_union]
  have hcap (p : Q 4) : occ p + splitOrbits p ≤ 16 := by
    have h := fibre_orbit_capacity U b (lift p) e hj hk
    dsimp only at h
    rw [hrawLeft, hsumOcc p] at h
    exact h
  have hnear (p : Q 4) (hp : p ∈ P)
      (hm : ∃ i : Fin 4, BalancedCriticalSpectrum.flip p i ∈ M) :
      occ p + splitOrbits p ≤ 14 := by
    obtain ⟨i, hi⟩ := hm
    obtain ⟨hMC, hMD⟩ := (mem_filter.mp hi).2
    have hf := BalancedCriticalSpectrum.flip_flip p i
    obtain ⟨hmj, hmk⟩ := hmissing (g i) (hout i)
    rw [← hsumOcc]
    change (bank U p).card + (bank U p \ (bank U p).image σ).card ≤ 14
    rcases (mem_filter.mp hp).2 with hC | hD
    · rw [hUseC p hp hC.1]
      have h := adjacent_fibre_orbit_capacity_fourteen
        (C := D) (D := C) b (lift (BalancedCriticalSpectrum.flip p i)) e
        (hout i) hj hk hjk
        (by simpa only [minimumDisplacements_swap_two D C b] using hmj)
        (by simpa only [minimumDisplacements_swap_two D C b] using hmk)
      dsimp only at h
      rw [hrawLeft, hrawRight, hf] at h
      exact h hMD
    · rw [hUseD p hp hD.2]
      have h := adjacent_fibre_orbit_capacity_fourteen
        (C := C) (D := D) b (lift (BalancedCriticalSpectrum.flip p i)) e
        (hout i) hj hk hjk hmj hmk
      dsimp only at h
      rw [hrawLeft, hrawRight, hf] at h
      exact h hMC
  have hpair (p : Q 4) (i : Fin 4) (hp : p ∈ P)
      (hq : BalancedCriticalSpectrum.flip p i ∈ P)
      (hC : (bank C p).Nonempty)
      (hD : (bank D (BalancedCriticalSpectrum.flip p i)).Nonempty) :
      (∑ q ∈ ({p, BalancedCriticalSpectrum.flip p i} : Finset (Q 4)),
        (occ q + splitOrbits q)) ≤ 16 := by
    obtain ⟨hmj, hmk⟩ := hmissing (g i) (hout i)
    have h := (adjacent_fibre_orbit_packing
      b (lift p) e (hout i) hj hk hmj hmk).2.2.2.2
    rw [hrawLeft, hrawRight, ← hUseC p hp hC,
      ← hUseD (BalancedCriticalSpectrum.flip p i) hq hD, hsumOcc p,
      hsumOcc (flip p i)] at h
    rw [sum_insert (by simpa using (hflipNe p i).symm), sum_singleton]
    dsimp only [splitOrbits, σ]
    omega
  intro p r i l hp hpi hr hrl hC hD hCr hDrl hdisj
  let E₁ : Finset (Q 4) := {p, BalancedCriticalSpectrum.flip p i}
  let E₂ : Finset (Q 4) := {r, BalancedCriticalSpectrum.flip r l}
  have hsub : E₁ ∪ E₂ ⊆ P :=
    union_subset (insert_subset hp (singleton_subset_iff.mpr hpi))
      (insert_subset hr (singleton_subset_iff.mpr hrl))
  exact (seven_pure_two_opposite_edges_orbit_budget
    P M E₁ E₂ occ splitOrbits deficit hpure hm9 hdis
    (card_pair (hflipNe p i).symm) (card_pair (hflipNe r l).symm) hdisj hsub
    (hpair p i hp hpi hC hD) (hpair r l hr hrl hCr hDrl)
    (fun p _ => hcap p) hnear hpureOcc).2 hd2

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PurePairInvariance
