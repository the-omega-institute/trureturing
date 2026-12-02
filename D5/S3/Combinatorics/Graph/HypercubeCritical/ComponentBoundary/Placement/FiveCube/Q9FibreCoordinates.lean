/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9FibreCoordinates
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A coordinate partition transports cube directions and unsigned parity rows. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9DescendingEdgeParity

/-! Unsigned degree transport to the transverse and free coordinate cubes. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary

open Finset
open BalancedCriticalSpectrum (Q)
local notation "flip" => BalancedCriticalSpectrum.flip
open BalancedCubeComponentBoundary (directions mem_directions)
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum
open private indicator flip_parity balanced_neighbour_parity from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9DescendingEdgeParity

private def projectPair (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (x : Q 9) : Q 4 × Q 5 := (x ∘ g, x ∘ e)

private theorem projectPair_injective (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ k, k ∉ univ.map e ↔ ∃ i, g i = k) :
    Function.Injective (projectPair g e) := by
  intro x y hxy
  funext i
  by_cases hi : i ∈ univ.map e
  · obtain ⟨j, _, rfl⟩ := mem_map.mp hi
    exact congrFun (congrArg Prod.snd hxy) j
  · obtain ⟨j, rfl⟩ := (hcover i).mp hi
    exact congrFun (congrArg Prod.fst hxy) j

noncomputable def fibreCoordinates (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ k, k ∉ univ.map e ↔ ∃ i, g i = k) :
    Q 9 ≃ Q 4 × Q 5 :=
  Equiv.ofBijective (projectPair g e)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨projectPair_injective g e hcover, by simp [Fintype.card_fun, Fintype.card_prod]⟩)

private theorem off_axis (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ k, k ∉ univ.map e ↔ ∃ i, g i = k) (i : Fin 4) (j : Fin 5) :
    g i ≠ e j := fun h =>
  (hcover (g i)).mpr ⟨i, rfl⟩ (h.symm ▸ mem_map_of_mem e (mem_univ j))

open Classical in
/-- The parity section in free coordinates over a given transverse pattern. -/
noncomputable def coordinateBank (C : Finset (Q 9)) (b : Bool)
    (split : Q 9 ≃ Q 4 × Q 5) (p : Q 4) : Finset (Q 5) :=
  univ.filter (fun u => split.symm (p,u) ∈ C ∧ cubeParity (split.symm (p,u)) = b)

private theorem projected_flip {n m : ℕ} (f : Fin m ↪ Fin n)
    (x : Q n) (i : Fin m) : flip x (f i) ∘ f = flip (x ∘ f) i := by
  funext j
  by_cases h : j = i
  · subst j
    simp [Function.comp_def]
  · simp [Function.comp_def, BalancedCriticalSpectrum.flip, h, f.injective.ne h]

open Classical in
/-- The free degree of a vertex and the four transverse neighbours contribute
disjointly to its degree. The opposite-parity section is therefore exactly
the odd part of this sum for a balanced cubic support. -/
theorem fibre_degree_split (D : Finset (Q 9)) (b : Bool)
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ k, k ∉ univ.map e ↔ ∃ i, g i = k)
    (p : Q 4) (u : Q 5) :
    let split := fibreCoordinates g e hcover
    let x := split.symm (p,u)
    let B := coordinateBank D b split
    (directions (D.filter (fun z => cubeParity z = b)) x).card =
        (directions (B p) u).card +
          (univ.filter (fun i => u ∈ B (flip p i))).card := by
  intro split x B
  let U := D.filter (fun z => cubeParity z = b)
  have hproj : projectPair g e x = (p,u) := split.apply_symm_apply (p,u)
  have hp : x ∘ g = p := congrArg Prod.fst hproj
  have hu : x ∘ e = u := congrArg Prod.snd hproj
  have hxTrans (i : Fin 4) : flip x (g i) = split.symm (flip p i,u) := by
    apply split.injective
    rw [Equiv.apply_symm_apply]
    change projectPair g e (flip x (g i)) = _
    apply Prod.ext
    · exact (projected_flip g x i).trans (congrArg (fun q => flip q i) hp)
    · rw [← hu]
      funext j
      simp [projectPair, Function.comp_def, BalancedCriticalSpectrum.flip, (off_axis g e hcover i j).symm]
  have hxFree (j : Fin 5) : flip x (e j) = split.symm (p,flip u j) := by
    apply split.injective
    rw [Equiv.apply_symm_apply]
    change projectPair g e (flip x (e j)) = _
    apply Prod.ext
    · rw [← hp]
      funext i
      simp [projectPair, Function.comp_def, BalancedCriticalSpectrum.flip, off_axis g e hcover i j]
    · exact (projected_flip e x j).trans (congrArg (fun q => flip q j) hu)
  let F := directions (B p) u
  let T := univ.filter (fun i => u ∈ B (flip p i))
  have hm (y : Q 9) (q : Q 4) (v : Q 5) (h : y = split.symm (q,v))
      : v ∈ B q ↔ y ∈ U := by
    simp [B, coordinateBank, U, ← h]
  have hF (j : Fin 5) : j ∈ F ↔ e j ∈ directions U x := by
    rw [mem_directions, mem_directions]
    exact hm _ _ _ (hxFree j)
  have hT (i : Fin 4) : i ∈ T ↔ g i ∈ directions U x := by
    simpa only [T, mem_filter, mem_univ, true_and, mem_directions] using
      hm _ _ _ (hxTrans i)
  have hdis : Disjoint (F.map e) (T.map g) := by
    apply disjoint_left.mpr
    intro k hkF hkT
    obtain ⟨j, _, rfl⟩ := mem_map.mp hkF
    obtain ⟨i, _, hi⟩ := mem_map.mp hkT
    exact off_axis g e hcover i j hi
  have heq : directions U x = F.map e ∪ T.map g := by
    ext k
    constructor
    · intro hk
      by_cases he : k ∈ univ.map e
      · obtain ⟨j, _, rfl⟩ := mem_map.mp he
        exact mem_union_left _ (mem_map_of_mem _ ((hF j).mpr hk))
      · obtain ⟨i, rfl⟩ := (hcover k).mp he
        exact mem_union_right _ (mem_map_of_mem _ ((hT i).mpr hk))
    · intro hk
      rcases mem_union.mp hk with h | h
      · obtain ⟨j, hj, rfl⟩ := mem_map.mp h
        exact (hF j).mp hj
      · obtain ⟨i, hi, rfl⟩ := mem_map.mp h
        exact (hT i).mp hi
  rw [heq, card_union_of_disjoint hdis, card_map, card_map]

open Classical in
private theorem coordinateBank_eq_image (D : Finset (Q 9)) (b : Bool)
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ k, k ∉ univ.map e ↔ ∃ i, g i = k) (p : Q 4) :
    coordinateBank D b (fibreCoordinates g e hcover) p =
      ((D.filter fun x => cubeParity x = b).filter fun x => x ∘ g = p).image (fun x => x ∘ e) := by
  let split := fibreCoordinates g e hcover
  ext u
  rw [mem_image]
  simp only [coordinateBank, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hx, hb⟩
    have h : projectPair g e (split.symm (p,u)) = (p,u) := split.apply_symm_apply (p,u)
    exact ⟨split.symm (p,u), ⟨⟨hx,hb⟩, congrArg Prod.fst h⟩, congrArg Prod.snd h⟩
  · rintro ⟨x, ⟨⟨hx,hb⟩,hp⟩,hu⟩
    have h : split x = (p,u) := Prod.ext hp hu
    have he : split.symm (p,u) = x := h ▸ split.symm_apply_apply x
    rw [he]
    exact ⟨hx,hb⟩

open Classical in
private theorem coordinateBank_card (D : Finset (Q 9)) (b : Bool)
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ k, k ∉ univ.map e ↔ ∃ i, g i = k) (p : Q 4) :
    (coordinateBank D b (fibreCoordinates g e hcover) p).card =
      ((D.filter fun x => cubeParity x = b).filter fun x => x ∘ g = p).card := by
  rw [coordinateBank_eq_image]
  apply card_image_of_injOn
  intro x hx y hy hxy
  have hp := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  exact projectPair_injective g e hcover (Prod.ext hp hxy)

open Classical in
private theorem opposite_mem_iff_odd (D : Finset (Q 9)) (b : Bool)
    (hr : ((D5.S3.Combinatorics.Graph.Hypercube.hypercube 9).induce
      (D : Set (Q 9))).IsRegularOfDegree 3)
    (hbal : BalancedCriticalSpectrum.IsBalanced D)
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ k, k ∉ univ.map e ↔ ∃ i, g i = k)
    (p : Q 4) (u : Q 5) :
    let split := fibreCoordinates g e hcover
    let x := split.symm (p,u)
    let B := coordinateBank D b split
    u ∈ coordinateBank D (!b) split p ↔
      Odd ((directions (B p) u).card +
        (univ.filter (fun i => u ∈ B (flip p i))).card) := by
  intro split x B
  let U := D.filter (fun z => cubeParity z = b)
  change u ∈ coordinateBank D (!b) split p ↔
    Odd ((directions (B p) u).card + (univ.filter (fun i => u ∈ B (flip p i))).card)
  rw [← fibre_degree_split D b g e hcover p u]
  change u ∈ coordinateBank D (!b) split p ↔ Odd (directions U x).card
  by_cases hx : cubeParity x = !b
  · have hdir : directions U x = directions D x := by
      ext i
      simp [U, flip_parity, hx]
    have hpara := balanced_neighbour_parity hr hbal x
    have hm : u ∈ coordinateBank D (!b) split p ↔ x ∈ D := by
      simp [coordinateBank, x, hx]
    rw [hm, hdir]
    by_cases h : x ∈ D
    · simp only [indicator, h, if_true] at hpara
      exact iff_of_true h (ZMod.natCast_eq_one_iff_odd.mp hpara)
    · simp only [indicator, h, if_false] at hpara
      exact iff_of_false h (Nat.not_odd_iff_even.mpr (ZMod.natCast_eq_zero_iff_even.mp hpara))
  · have hxb : cubeParity x = b := by
      cases hb : b <;> cases hxp : cubeParity x <;> simp_all
    have hdir : directions U x = ∅ := by
      ext i
      cases b <;> simp_all [U, flip_parity]
    rw [hdir, card_empty]
    simp [coordinateBank, x, hx]

open Classical in
private theorem coordinateBank_degree (D : Finset (Q 9)) (b : Bool)
    (hD : ∀ x ∈ D, (directions D x).card = 3)
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ k, k ∉ univ.map e ↔ ∃ i, g i = k)
    (p : Q 4) (u : Q 5) :
    let split := fibreCoordinates g e hcover
    let B := coordinateBank D b split
    u ∈ coordinateBank D (!b) split p →
      (directions (B p) u).card +
        (univ.filter (fun i => u ∈ B (flip p i))).card = 3 := by
  intro split B hu
  let x := split.symm (p,u)
  obtain ⟨hxD, hxp⟩ : x ∈ D ∧ cubeParity x = !b := by
    simpa [coordinateBank, x] using hu
  have hdir : directions (D.filter (fun z => cubeParity z = b)) x = directions D x := by
    ext i
    simp [flip_parity, hxp]
  have hdeg := fibre_degree_split D b g e hcover p u
  change (directions (D.filter (fun z => cubeParity z = b)) x).card = _ at hdeg
  rw [hdir, hD x hxD] at hdeg
  exact hdeg.symm

private theorem hammingDist_free_of_same_pattern (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ k, k ∉ univ.map e ↔ ∃ i, g i = k)
    {x y : Q 9} (h : x ∘ g = y ∘ g) :
    hammingDist x y = hammingDist (x ∘ e) (y ∘ e) := by
  have heq : (univ.filter (fun k : Fin 9 => x k ≠ y k)) =
      (univ.filter (fun j : Fin 5 => x (e j) ≠ y (e j))).map e := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro hk
      by_cases hm : k ∈ univ.map e
      · obtain ⟨j, _, rfl⟩ := mem_map.mp hm
        exact ⟨j, hk, rfl⟩
      · obtain ⟨i, rfl⟩ := (hcover k).mp hm
        exact (hk (congrFun h i)).elim
    · rintro ⟨j, hj, rfl⟩
      exact hj
  change (univ.filter (fun k : Fin 9 => x k ≠ y k)).card =
    (univ.filter (fun j : Fin 5 => x (e j) ≠ y (e j))).card
  rw [heq, card_map]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem distance_four_is_antipode_leaf :
    ∀ c y : Q 5, hammingDist c y = 4 → ∃ j : Fin 5, y = flip (fun i => !c i) j := by
  decide

open Classical in
private theorem coordinateBank_in_star_of_distance_four
    (D : Finset (Q 9)) (b : Bool) (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ k, k ∉ univ.map e ↔ ∃ i, g i = k)
    (p : Q 4) (c : Q 9) (hc : c ∘ g = p)
    (hcross : ∀ y ∈ D, cubeParity y = b → y ∘ g = p → hammingDist c y = 4) :
    coordinateBank D b (fibreCoordinates g e hcover) p ⊆ univ.image (flip (fun i => !c (e i))) := by
  rw [coordinateBank_eq_image]
  intro u hu
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
  obtain ⟨hyD, hyb⟩ := mem_filter.mp (mem_filter.mp hy).1
  have hpy := (mem_filter.mp hy).2
  have hd := hcross y hyD hyb hpy
  rw [hammingDist_free_of_same_pattern g e hcover (hc.trans hpy.symm)] at hd
  obtain ⟨i, hi⟩ := distance_four_is_antipode_leaf _ _ hd
  exact mem_image.mpr ⟨i, mem_univ _, hi.symm⟩

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary
