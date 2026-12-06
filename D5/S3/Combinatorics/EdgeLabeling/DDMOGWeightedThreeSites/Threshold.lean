/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Threshold
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Threshold
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Threshold.threeSites_nine_arc_threshold; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Threshold.check_base_three
   digest: An unshifted three-site ornament needs at least nine arcs, attains its minimum of ten at order twelve, and attains its minimum of nine from order thirteen onward. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments
import Mathlib.Data.List.Sublists

/-! The three-site unshifted weighted ornament threshold in Question 1.11 of
arXiv:2611.10196v1. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.Threshold

open Finset AceskaLortRippergerSparsest14
open DDMOGThreeNodeOrnaments (Balanced magnitudes group positive negative group_card_ge_three
  card_group sign_cards_pos edgeless_ddm)
open DDMOGThreeNodeOrnaments.WeightedSum (UnshiftedAttachment unshiftedAttachment_iff)

section Balance

variable {V W : Type} [Fintype V] [Fintype W]

private theorem label_offset (h : W → ℤ) (n : ℕ)
    (hh : Set.BijOn h Set.univ (Set.Icc ((n : ℤ) + 1) ((n : ℤ) + Fintype.card W))) :
    ∃ e : W ≃ Fin (Fintype.card W),
      ∀ x, (DDMOGThreeNodeOrnaments.label n e x : ℤ) = h x := by
  let f (x : W) : Fin (Fintype.card W) :=
    ⟨(h x - n - 1).toNat, by
      have hb := hh.mapsTo (Set.mem_univ x)
      simp only [Set.mem_Icc] at hb
      omega⟩
  have hf (x : W) : ((f x).val : ℤ) = h x - n - 1 := by
    have hb := (hh.mapsTo (Set.mem_univ x)).1
    dsimp [f]
    omega
  have hinj : Function.Injective f := by
    intro a b hab
    apply hh.injOn (Set.mem_univ a) (Set.mem_univ b)
    have he := congrArg (fun i : Fin (Fintype.card W) => (i.val : ℤ)) hab
    rw [hf, hf] at he
    omega
  have hsurj : Function.Surjective f := by
    intro y
    have hy := y.isLt
    obtain ⟨x, _, hx⟩ := hh.surjOn (a := (n : ℤ) + y.val + 1) (by simp only [Set.mem_Icc]; omega)
    refine ⟨x, Fin.ext ?_⟩
    have hfx := hf x
    omega
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun x => ?_⟩
  change ((n + (f x).val + 1 : ℕ) : ℤ) = h x
  simp only [Nat.cast_add, Nat.cast_one, hf]
  omega

open Classical in
private theorem balanced_of_attachment {G : Digraph V} {g : V → ℤ}
    {H : Digraph W} {h : W → ℤ} (hg : IsDDMLabeling G g)
    (ha : UnshiftedAttachment 3 G g H h) :
    let w := weight H h
    let n := Fintype.card V
    let sites := (magnitudes w).erase 0
    (∀ x, (n : ℤ) < h x) ∧
    (∀ x, |w x| ≤ n) ∧
    sites.card = 3 ∧
    ∃ e : W ≃ Fin (Fintype.card W),
      (∀ x, (DDMOGThreeNodeOrnaments.label n e x : ℤ) = h x) ∧
      Balanced n e w := by
  dsimp
  obtain ⟨hh, _, _, hfit, hbalance, hsites⟩ := (unshiftedAttachment_iff hg).mp ha
  obtain ⟨e, he⟩ := label_offset h (Fintype.card V) hh
  have hsiteCard : ((magnitudes (weight H h)).erase 0).card = 3 := by
    let w := weight H h
    let E : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ heq => Int.ofNat_inj.mp heq⟩
    have himage : ((magnitudes w).erase 0).map E =
        ((univ.image fun x => |w x|).erase 0) := by
      ext z
      simp only [mem_map, mem_erase, magnitudes, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨a, ⟨hna, x, rfl⟩, rfl⟩
        exact ⟨by change ((w x).natAbs : ℤ) ≠ 0; exact_mod_cast hna, x, (Int.natCast_natAbs _).symm⟩
      · rintro ⟨hz, x, rfl⟩
        refine ⟨(w x).natAbs, ⟨?_, x, rfl⟩, Int.natCast_natAbs _⟩
        intro hzero
        exact hz (by rw [← Int.natCast_natAbs, hzero]; rfl)
    change ((magnitudes w).erase 0).card = 3
    rw [← card_map E, himage]
    exact hsites
  refine ⟨fun x => by have := (hh.mapsTo (Set.mem_univ x)).1; omega,
    fun x => ?_, hsiteCard, e, he, ?_⟩
  · rcases hfit x with hz | ⟨v, hv⟩
    · simp [hz]
    · rw [hv]
      exact (hg.1.mapsTo (Set.mem_univ v)).2
  · intro a hmem
    by_cases hz : a = 0
    · subst a
      simp [positive, negative]
    obtain ⟨x, _, hx⟩ := mem_image.mp hmem
    have hw : weight H h x ≠ 0 := by
      intro hh
      exact hz (by simpa [hh] using hx.symm)
    obtain ⟨v, hv⟩ := (hfit x).resolve_left hw
    have hv' : g v = (a : ℤ) := by rw [← hv, ← Int.natCast_natAbs, hx]
    have hb := hbalance v
    rw [hv'] at hb
    exact_mod_cast (show
      (∑ x ∈ positive (weight H h) a, (DDMOGThreeNodeOrnaments.label (Fintype.card V) e x : ℤ)) =
      ∑ x ∈ negative (weight H h) a, (DDMOGThreeNodeOrnaments.label (Fintype.card V) e x : ℤ) by
        simpa only [he, positive, negative, sum_filter] using hb)

private noncomputable def active (H : Digraph W) (h : W → ℤ) : Finset W :=
  univ.filter fun x => weight H h x ≠ 0

open Classical in
private theorem card_active_groups {H : Digraph W} {h : W → ℤ} :
    (active H h).card = ∑ a ∈ (magnitudes (weight H h)).erase 0,
      (group (weight H h) a).card := by
  let w := weight H h
  let sites := (magnitudes w).erase 0
  have hfilter : univ.filter (fun x => (w x).natAbs ∈ sites) = active H h := by
    ext x
    simp [sites, active, w, magnitudes, mem_image, Int.natAbs_eq_zero]
  rw [← hfilter]
  exact (sum_card_fiberwise_eq_card_filter univ sites (fun x => (w x).natAbs)).symm

open Classical in
private theorem active_card {H : Digraph W} {h : W → ℤ} {n : ℕ} {k : ℕ}
    (e : W ≃ Fin k) (hb : Balanced n e (weight H h))
    (hc : ((magnitudes (weight H h)).erase 0).card = 3) :
    9 ≤ (active H h).card := by
  let w := weight H h
  let sites := (magnitudes w).erase 0
  rw [card_active_groups]
  calc
    9 = ∑ _ ∈ sites, 3 := by simp [show sites.card = 3 from hc]
    _ ≤ _ := sum_le_sum fun a ha =>
      group_card_ge_three e w hb (mem_erase.mp ha).2 (Nat.pos_of_ne_zero (mem_erase.mp ha).1)

open Classical in
private theorem active_has_arcs {H : Digraph W} {h : W → ℤ} {n : ℕ}
    (hl : ∀ x, (n : ℤ) < h x) (hw : ∀ x, |weight H h x| ≤ n)
    {x : W} (hx : x ∈ active H h) :
    (∃ y, H.Adj y x) ∧ (∃ y, H.Adj x y) := by
  have hne := (mem_filter.mp hx).2
  have oneSide (P : W → Prop) [DecidablePred P] (hp : ∃ y, P y) :
      (n : ℤ) < ∑ y, if P y then h y else 0 := by
    obtain ⟨y, hy⟩ := hp
    have hle := single_le_sum (f := fun z => if P z then h z else 0)
      (s := (univ : Finset W)) (fun z _ => by have := hl z; split <;> omega) (mem_univ y)
    rw [ite_eq_left hy] at hle
    exact (hl y).trans_le hle
  have hz (P : W → Prop) [DecidablePred P] (hp : ¬ ∃ y, P y) :
      (∑ y, if P y then h y else 0) = 0 := by
    simp [not_exists.mp hp]
  have hdiff : |(∑ y, if H.Adj y x then h y else 0) -
      (∑ y, if H.Adj x y then h y else 0)| ≤ (n : ℤ) := hw x
  simp only [weight, Set.mem_ofPred_eq] at hne
  by_cases hi : ∃ y, H.Adj y x <;> by_cases ho : ∃ y, H.Adj x y
  · exact ⟨hi, ho⟩
  · have hp := oneSide _ hi
    rw [hz _ ho, sub_zero, abs_of_pos (by omega)] at hdiff
    omega
  · have hp := oneSide _ ho
    rw [hz _ hi, zero_sub, abs_neg, abs_of_pos (by omega)] at hdiff
    omega
  · rw [hz _ hi, hz _ ho, sub_zero] at hne
    exact (hne rfl).elim

open Classical in
private theorem edgeCount_incidence (H : Digraph W) (incoming : Bool) :
    edgeCount H = ∑ x, (univ.filter fun y => if incoming then H.Adj y x else H.Adj x y).card := by
  let arcs : Finset (W × W) := univ.filter fun p => H.Adj p.1 p.2
  let endpoint (p : W × W) := if incoming then p.2 else p.1
  rw [edgeCount, Fintype.card_subtype]
  change arcs.card = _
  rw [card_eq_sum_card_fiberwise (f := endpoint) (t := (univ : Finset W)) (by simp)]
  apply sum_congr rfl
  intro x _
  cases incoming
  · apply card_bij (fun p _ => p.2)
    · rintro ⟨a, b⟩ hp
      simp [arcs, endpoint] at hp ⊢
      simpa [hp.2] using hp.1
    · rintro ⟨a, b⟩ ha ⟨c, d⟩ hc hbd
      simp [arcs, endpoint] at ha hc
      simp_all
    · intro y hy
      exact ⟨(x, y), by simpa [arcs, endpoint] using hy, rfl⟩
  · apply card_bij (fun p _ => p.1)
    · rintro ⟨a, b⟩ hp
      simp [arcs, endpoint] at hp ⊢
      simpa [hp.2] using hp.1
    · rintro ⟨a, b⟩ ha ⟨c, d⟩ hc hac
      simp [arcs, endpoint] at ha hc
      simp_all
    · intro y hy
      exact ⟨(y, x), by simpa [arcs, endpoint] using hy, rfl⟩

private theorem nine_le_arcs (G : Digraph V) (g : V → ℤ) (H : Digraph W) (h : W → ℤ)
    (hg : IsDDMLabeling G g) (ha : UnshiftedAttachment 3 G g H h) :
    9 ≤ edgeCount H := by
  classical
  obtain ⟨hl, hw, hc, e, _, hb⟩ := balanced_of_attachment hg ha
  refine (active_card e hb hc).trans ?_
  rw [edgeCount_incidence H true]
  calc
    (active H h).card = ∑ _ ∈ active H h, 1 := card_eq_sum_ones _
    _ ≤ ∑ x ∈ active H h, (univ.filter (fun y => H.Adj y x)).card :=
      sum_le_sum fun x hx => card_pos.mpr <| by
        obtain ⟨y, hy⟩ := (active_has_arcs hl hw hx).1
        exact ⟨y, by simp [hy]⟩
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

open Classical in
private theorem nine_arc_structure {H : Digraph W} {h : W → ℤ} {n : ℕ}
    (hl : ∀ x, (n : ℤ) < h x) (hw : ∀ x, |weight H h x| ≤ n)
    (hcard : 9 ≤ (active H h).card) (hbudget : edgeCount H ≤ 9) :
    (active H h).card = 9 ∧
    (∀ x ∈ active H h, (∃! p, H.Adj p x) ∧ ∃! q, H.Adj x q) ∧
    ∀ {x y}, H.Adj x y → x ∈ active H h ∧ y ∈ active H h := by
  let S := active H h
  change 9 ≤ S.card at hcard
  have degrees (incoming : Bool) :
      ∀ x, (univ.filter fun y => if incoming then H.Adj y x else H.Adj x y).card =
        if x ∈ S then 1 else 0 := by
    let d (x : W) := (univ.filter fun y => if incoming then H.Adj y x else H.Adj x y).card
    have hd (x : W) : (if x ∈ S then 1 else 0) ≤ d x := by
      by_cases hx : x ∈ S
      · rw [ite_eq_left hx]
        apply card_pos.mpr
        have hh := active_has_arcs hl hw hx
        cases incoming
        · obtain ⟨y, hy⟩ := hh.2
          exact ⟨y, by simp [hy]⟩
        · obtain ⟨y, hy⟩ := hh.1
          exact ⟨y, by simp [hy]⟩
      · simp [hx]
    have hsum : (∑ x, if x ∈ S then 1 else 0) = S.card := by
      rw [← sum_filter]
      simp
    have htotal : (∑ x, d x) = edgeCount H := (edgeCount_incidence H incoming).symm
    intro x
    exact (le_antisymm (by
      by_contra! hlt
      have hstrict := sum_lt_sum (fun y (_ : y ∈ (univ : Finset W)) => hd y)
        ⟨x, mem_univ _, hlt⟩
      rw [hsum, htotal] at hstrict
      omega) (hd x))
  have hout (x : W) : (univ.filter (fun y => H.Adj x y)).card = if x ∈ S then 1 else 0 := by
    simpa using degrees false x
  have hin (x : W) : (univ.filter (fun y => H.Adj y x)).card = if x ∈ S then 1 else 0 := by
    simpa using degrees true x
  have hcount : edgeCount H = S.card := by
    rw [edgeCount_incidence H true]
    change (∑ x, (univ.filter (fun y => H.Adj y x)).card) = S.card
    simp_rw [hin]
    rw [← sum_filter]
    simp
  refine ⟨show S.card = 9 by omega, ?_, ?_⟩
  · intro x hx
    have hi := hin x
    have ho := hout x
    simp [hx, S] at hi ho
    exact ⟨by simpa using card_eq_one_iff_existsUnique.mp hi,
      by simpa using card_eq_one_iff_existsUnique.mp ho⟩
  · intro x y hxy
    have ho : 0 < (univ.filter fun z => H.Adj x z).card := card_pos.mpr ⟨y, by simp [hxy]⟩
    have hi : 0 < (univ.filter fun z => H.Adj z y).card := card_pos.mpr ⟨x, by simp [hxy]⟩
    constructor
    · by_contra hx
      simpa [hx, S, Nat.ne_of_gt ho] using hout x
    · by_contra hy
      simpa [hy, S, Nat.ne_of_gt hi] using hin y

open Classical in
private theorem active_groups_card_three {H : Digraph W} {h : W → ℤ} {n k : ℕ}
    (e : W ≃ Fin k) (hb : Balanced n e (weight H h)) (hactive : (active H h).card = 9)
    (hsites : ((magnitudes (weight H h)).erase 0).card = 3) :
    ∀ a ∈ (magnitudes (weight H h)).erase 0, (group (weight H h) a).card = 3 := by
  let w := weight H h
  let sites := (magnitudes w).erase 0
  change ∀ a ∈ sites, (group w a).card = 3
  have hle (a : ℕ) (ha : a ∈ sites) : 3 ≤ (group w a).card :=
    group_card_ge_three e w hb (mem_erase.mp ha).2 (Nat.pos_of_ne_zero (mem_erase.mp ha).1)
  intro a ha
  apply le_antisymm _ (hle a ha)
  by_contra! hlt
  have hs := sum_lt_sum hle ⟨a, ha, hlt⟩
  change (∑ _ ∈ sites, 3) < ∑ a ∈ (magnitudes w).erase 0, (group w a).card at hs
  rw [← card_active_groups, hactive] at hs
  simp [show sites.card = 3 from hsites] at hs

open Classical in
private theorem signed_triple {n k : ℕ} (e : W ≃ Fin k) (w : W → ℤ)
    (hb : Balanced n e w) {a : ℕ} (ha : a ∈ (magnitudes w).erase 0)
    (hc : (group w a).card = 3) :
    ∃ x y z : W, ∃ s : ℤ,
      s.natAbs = a ∧ w x = s ∧ w y = s ∧ w z = -s ∧
      DDMOGThreeNodeOrnaments.label n e x < DDMOGThreeNodeOrnaments.label n e y ∧
      DDMOGThreeNodeOrnaments.label n e x + DDMOGThreeNodeOrnaments.label n e y =
        DDMOGThreeNodeOrnaments.label n e z ∧
      ∀ v, v ∈ group w a ↔ v = x ∨ v = y ∨ v = z := by
  let L := DDMOGThreeNodeOrnaments.label n e
  have hn := Nat.pos_of_ne_zero (mem_erase.mp ha).1
  have hm := (mem_erase.mp ha).2
  have hl : Function.Injective L := by
    intro x y hxy
    apply e.injective
    apply Fin.ext
    dsimp [L, DDMOGThreeNodeOrnaments.label] at hxy
    omega
  have extract (s : ℤ) (hs : s.natAbs = a)
      (pair singleton : Finset W) (hp : pair.card = 2) (ht : singleton.card = 1)
      (hpair : ∀ x ∈ pair, w x = s) (hsingleton : ∀ x ∈ singleton, w x = -s)
      (hsums : (∑ v ∈ pair, L v) = ∑ v ∈ singleton, L v) :
      ∃ x y z : W, s.natAbs = a ∧ w x = s ∧ w y = s ∧ w z = -s ∧
        L x < L y ∧ L x + L y = L z ∧
        ∀ v, v ∈ group w a ↔ v = x ∨ v = y ∨ v = z := by
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hp
    obtain ⟨z, rfl⟩ := card_eq_one.mp ht
    have wx := hpair x (by simp)
    have wy := hpair y (by simp)
    have wz := hsingleton z (by simp)
    have hsum : L x + L y = L z := by simpa [hxy] using hsums
    have hz : x ≠ z ∧ y ≠ z := by
      have hp : 0 < L x ∧ 0 < L y := by dsimp [L, DDMOGThreeNodeOrnaments.label]; omega
      exact ⟨fun e => by rw [← e] at hsum; omega, fun e => by rw [← e] at hsum; omega⟩
    have hcover : ({x, y, z} : Finset W) = group w a := by
      apply eq_of_subset_of_card_le
      · intro v hv
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [group, wx, wy, wz, hs]
      · simp [hc, hxy, hz.1, hz.2]
    have hmem (v : W) : v ∈ group w a ↔ v = x ∨ v = y ∨ v = z := by rw [← hcover]; simp
    rcases lt_or_gt_of_ne (fun hxy' => hxy (hl hxy')) with hlt | hlt
    · exact ⟨x, y, z, hs, wx, wy, wz, hlt, hsum, hmem⟩
    · exact ⟨y, x, z, hs, wy, wx, wz, hlt, by omega, fun v => by
        simpa [or_left_comm] using hmem v⟩
  have ⟨hp, ht⟩ := sign_cards_pos e w hb hm
  have hcounts := card_group w hn
  by_cases h : (positive w a).card = 2
  · obtain ⟨x, y, z, hxy⟩ := extract (a : ℤ) (by simp) (positive w a) (negative w a)
      h (by omega) (fun _ hx => (mem_filter.mp hx).2) (fun _ hx => (mem_filter.mp hx).2) (hb a hm)
    exact ⟨x, y, z, a, hxy⟩
  · obtain ⟨x, y, z, hxy⟩ := extract (-(a : ℤ)) (by simp) (negative w a) (positive w a)
      (by omega) (by omega) (fun _ hx => (mem_filter.mp hx).2)
      (fun _ hx => by simpa using (mem_filter.mp hx).2) (hb a hm).symm
    exact ⟨x, y, z, -(a : ℤ), hxy⟩

end Balance

section Certificate

private abbrev Block := ℕ × ℕ
private abbrev Row := ℕ × ℤ
private abbrev Arc := ℕ × ℕ

private def blockLabels (b : Block) : List ℕ := [b.1, b.2, b.1 + b.2]

private def blocks (n : ℕ) : List Block :=
  (List.range' (n + 1) 12).flatMap fun a =>
    ((List.range' (n + 1) 12).filter fun b => a < b && a + b ≤ n + 12).map (a, ·)

private def partitions (n : ℕ) : List (List Block) :=
  ((blocks n).sublistsLen 3).filter fun bs => (bs.flatMap blockLabels).Nodup

private def signedSites (n : ℕ) : List ℤ :=
  (List.range' 1 n).flatMap fun a : ℕ => [(a : ℤ), -(a : ℤ)]

private def blockRows (b : Block) (s : ℤ) : List Row :=
  [(b.1, s), (b.2, s), (b.1 + b.2, -s)]

private def assignments : List Block → List ℤ → List (List Row)
  | [], _ => [[]]
  | b :: bs, sites => sites.flatMap fun s =>
      (assignments bs (sites.filter fun t => t.natAbs != s.natAbs)).map
        (blockRows b s ++ ·)

private theorem assignments_complete (bs : List Block) (sites : List ℤ) (s : Block → ℤ)
    (hmem : ∀ b ∈ bs, s b ∈ sites)
    (hd : bs.Pairwise fun a b => (s a).natAbs ≠ (s b).natAbs) :
    bs.flatMap (fun b => blockRows b (s b)) ∈ assignments bs sites := by
  induction bs generalizing sites with
  | nil => simp [assignments]
  | cons b bs ih =>
    rw [List.pairwise_cons] at hd
    simp only [List.flatMap_cons, assignments, List.mem_flatMap, List.mem_map]
    refine ⟨s b, hmem b (by simp), _, ih _ ?_ hd.2, rfl⟩
    intro a ha
    exact List.mem_filter.mpr ⟨hmem a (List.mem_cons_of_mem _ ha), by simpa using (hd.1 a ha).symm⟩

private def rowChoices (labels : List ℕ) (r : Row) : List (ℕ × ℕ) :=
  labels.flatMap fun p => (labels.filter fun q =>
    p != r.1 && r.1 != q && p != q && ((p : ℤ) - (q : ℤ) == r.2)).map (p, ·)

private def compatible (a b : Arc) : Bool :=
  (a.1 == b.1) == (a.2 == b.2)

private def realizeRows (labels : List ℕ) : List Row → List Arc → Bool
  | [], _ => true
  | r :: rs, chosen => (rowChoices labels r).any fun (p, q) =>
      let incoming := (p, r.1)
      let outgoing := (r.1, q)
      chosen.all (fun a => compatible a incoming && compatible a outgoing) &&
        realizeRows labels rs (incoming :: outgoing :: chosen)

private def orderTwelveAssignments (n : ℕ) : List (List Row) :=
  (partitions n).flatMap fun bs => assignments bs (signedSites n)

private def checkOrderTwelve (n : ℕ) : Bool :=
  (orderTwelveAssignments n).all fun rs => !realizeRows (rs.map Prod.fst) rs []

private theorem realizeRows_complete (labels : List ℕ) (adj : ℕ → ℕ → Prop)
    (hunique : ∀ {a b c d}, adj a b → adj c d → (a = c ↔ b = d))
    (rows : List Row) (chosen : List Arc) (hc : ∀ a ∈ chosen, adj a.1 a.2)
    (hrows : ∀ r ∈ rows, ∃ p ∈ labels, ∃ q ∈ labels,
      p ≠ r.1 ∧ r.1 ≠ q ∧ p ≠ q ∧ (p : ℤ) - (q : ℤ) = r.2 ∧ adj p r.1 ∧ adj r.1 q) :
    realizeRows labels rows chosen = true := by
  have agrees {a b : Arc} (ha : adj a.1 a.2) (hb : adj b.1 b.2) :
      compatible a b = true := by
    by_cases h : a.1 = b.1
    · simp [compatible, h, (hunique ha hb).mp h]
    · simp [compatible, h, (hunique ha hb).not.mp h]
  induction rows generalizing chosen with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨p, hp, q, hq, hpne, hqne, hpq, hw, hin, hout⟩ := hrows r (by simp)
    simp only [realizeRows, List.any_eq_true]
    refine ⟨(p, q), ?_, ?_⟩
    · simp only [rowChoices, List.mem_flatMap, List.mem_map]
      exact ⟨p, hp, q, List.mem_filter.mpr ⟨hq, by simp [hpne, hqne, hpq, hw]⟩, rfl⟩
    · simp only [Bool.and_eq_true, List.all_eq_true]
      refine ⟨fun a ha => ⟨agrees (hc a ha) hin, agrees (hc a ha) hout⟩, ih _ ?_ ?_⟩
      · intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | rfl | ha
        · exact hin
        · exact hout
        · exact hc a ha
      · exact fun a ha => hrows a (List.mem_cons_of_mem _ ha)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem check_base_three : (orderTwelveAssignments 3).length = 624 ∧
    checkOrderTwelve 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem check_base_four : (orderTwelveAssignments 4).length = 384 ∧
    checkOrderTwelve 4 = true := by decide +kernel

private theorem lower_label_sum (xs : List ℕ) (hd : xs.Nodup) (m : ℕ)
    (hm : ∀ x ∈ xs, m ≤ x) :
    (List.range' m xs.length).sum ≤ xs.sum := by
  let ys := xs.mergeSort (fun a b => decide (a ≤ b))
  have hp : ys.Perm xs := List.mergeSort_perm _ _
  have hsorted : ys.Pairwise (· ≤ ·) := by
    simpa [ys] using List.pairwise_mergeSort
      (le := fun a b : ℕ => decide (a ≤ b))
      (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b => by simp [le_total a b]) xs
  rw [← hp.length_eq, ← hp.sum_eq]
  have hbound (zs : List ℕ) (hs : zs.Pairwise (· ≤ ·)) (hn : zs.Nodup) (k : ℕ)
      (hk : ∀ z ∈ zs, k ≤ z) : (List.range' k zs.length).sum ≤ zs.sum := by
    induction zs generalizing k with
    | nil => simp
    | cons a as ih =>
      rw [List.pairwise_cons] at hs
      rw [List.nodup_cons] at hn
      simp only [List.length_cons, List.range'_succ, List.sum_cons]
      exact Nat.add_le_add (hk a (by simp)) (ih hs.2 hn.2 (k + 1) fun b hb => by
        have hab := hs.1 b hb
        have hne : a ≠ b := fun he => hn.1 (he ▸ hb)
        have hka := hk a (by simp)
        omega)
  exact hbound ys hsorted (hp.nodup_iff.mpr hd) m (fun x hx => hm x (hp.mem_iff.mp hx))

private theorem base_upper_bound (bs : List Block) (n : ℕ) (hlen : bs.length = 3)
    (hd : (bs.flatMap blockLabels).Nodup)
    (hb : ∀ b ∈ bs, n + 1 ≤ b.1 ∧ n + 1 ≤ b.2 ∧ b.1 + b.2 ≤ n + 12) :
    n ≤ 4 := by
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hlen
  have boundA := hb a (by simp)
  have boundB := hb b (by simp)
  have boundC := hb c (by simp)
  let summands := [a.1, a.2, b.1, b.2, c.1, c.2]
  have hn : summands.Nodup :=
    hd.sublist (by
      change [a.1, a.2, b.1, b.2, c.1, c.2].Sublist
        [a.1, a.2, a.1 + a.2, b.1, b.2, b.1 + b.2, c.1, c.2, c.1 + c.2]
      exact .cons_cons _ (.cons_cons _ (.cons _ (.cons_cons _ (.cons_cons _
        (.cons _ (.cons_cons _ (.cons_cons _ (.cons _ .slnil)))))))))
  have hlow := lower_label_sum summands hn (n + 1) (fun x hx => by
    simp only [summands, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
  simp only [summands, List.length_cons, List.length_nil, List.range'_succ, List.range'_zero,
    List.sum_cons, List.sum_nil] at hlow
  have hsingles : [a.1 + a.2, b.1 + b.2, c.1 + c.2].Nodup :=
    hd.sublist (by
      change [a.1 + a.2, b.1 + b.2, c.1 + c.2].Sublist
        [a.1, a.2, a.1 + a.2, b.1, b.2, b.1 + b.2, c.1, c.2, c.1 + c.2]
      exact .cons _ (.cons _ (.cons_cons _ (.cons _ (.cons _ (.cons_cons _
        (.cons _ (.cons _ (.cons_cons _ .slnil)))))))))
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hsingles
  omega

private theorem block_mem {b : Block} {n : ℕ}
    (ha : n + 1 ≤ b.1) (hlt : b.1 < b.2) (hb : b.1 + b.2 ≤ n + 12) :
    b ∈ blocks n := by
  unfold blocks
  refine List.mem_flatMap.mpr ⟨b.1, List.mem_range'.mpr ⟨b.1 - (n + 1), by omega, by omega⟩, ?_⟩
  refine List.mem_map.mpr ⟨b.2, List.mem_filter.mpr
    ⟨List.mem_range'.mpr ⟨b.2 - (n + 1), by omega, by omega⟩, ?_⟩, rfl⟩
  simp [hlt, hb]

private theorem signedSite_mem {n : ℕ} {s : ℤ} (hpos : 0 < s.natAbs) (hbound : s.natAbs ≤ n) :
    s ∈ signedSites n := by
  have hm : s.natAbs ∈ List.range' 1 n :=
    List.mem_range'.mpr ⟨s.natAbs - 1, by omega, by omega⟩
  apply (List.mem_flatMap (l := List.range' 1 n)
    (f := fun a : ℕ => [(a : ℤ), -(a : ℤ)])).mpr
  refine ⟨s.natAbs, hm, ?_⟩
  simpa using (Int.natAbs_eq_iff.mp (rfl : s.natAbs = s.natAbs))

private theorem partition_complete {bs : List Block} {n : ℕ} (hlen : bs.length = 3)
    (hd : (bs.flatMap blockLabels).Nodup) (hblocks : bs ⊆ blocks n) :
    ∃ ps ∈ partitions n, ps.Perm bs := by
  have hn : bs.Nodup := by
    rw [List.nodup_flatMap] at hd
    apply hd.2.imp
    intro a b hab he
    subst b
    exact hab (show a.1 ∈ blockLabels a by simp [blockLabels])
      (show a.1 ∈ blockLabels a by simp [blockLabels])
  obtain ⟨ps, hperm, hsub⟩ := hn.subperm hblocks
  refine ⟨ps, List.mem_filter.mpr ⟨List.mem_sublistsLen.mpr ⟨hsub, hperm.length_eq.trans hlen⟩, ?_⟩,
    hperm⟩
  simpa using (hperm.flatMap_right blockLabels).nodup_iff.mpr hd

open Classical in
private theorem block_cover {W : Type} [Fintype W] {n k : ℕ} {w : W → ℤ} (e : W ≃ Fin k)
    (hk : k = 12) (hw : ∀ x, |w x| ≤ n) (hb : Balanced n e w)
    (hc : ((magnitudes w).erase 0).card = 3)
    (hgroups : ∀ a ∈ (magnitudes w).erase 0, (group w a).card = 3) :
    let L := DDMOGThreeNodeOrnaments.label n e
    3 ≤ n ∧ n ≤ 4 ∧
    ∃ rs ∈ orderTwelveAssignments n,
      (∀ x, w x ≠ 0 → (L x, w x) ∈ rs) ∧
      ∀ r ∈ rs, ∃ x, w x ≠ 0 ∧ r = (L x, w x) := by
  subst k
  dsimp
  let L := DDMOGThreeNodeOrnaments.label n e
  let sites := (magnitudes w).erase 0
  let a : Fin 3 ≃ sites := (Fintype.equivFinOfCardEq (by simpa using hc)).symm
  choose x y z s hs hx hy hz hlt hadd hgroup using
    (fun i : Fin 3 => signed_triple e w hb (a i).property (hgroups _ (a i).property))
  let B (i : Fin 3) : Block := (L (x i), L (y i))
  let bs := (List.finRange 3).map B
  have hlen : bs.length = 3 := by simp [bs]
  have hlower (v : W) : n + 1 ≤ L v := by dsimp [L, DDMOGThreeNodeOrnaments.label]; omega
  have hupper (v : W) : L v ≤ n + 12 := by
    have := (e v).isLt
    dsimp [L, DDMOGThreeNodeOrnaments.label]
    omega
  have hL : Function.Injective L := by
    intro u v huv
    apply e.injective
    apply Fin.ext
    dsimp [L, DDMOGThreeNodeOrnaments.label] at huv
    omega
  have hlabels (i : Fin 3) :
      blockLabels (B i) = [L (x i), L (y i), L (z i)] := by
    simp [blockLabels, B, L, hadd i]
  have hmember (i : Fin 3) {l : ℕ} (hl : l ∈ blockLabels (B i)) :
      ∃ v ∈ group w (a i).val, L v = l := by
    rw [hlabels] at hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact ⟨x i, (hgroup i _).mpr (Or.inl rfl), rfl⟩
    · exact ⟨y i, (hgroup i _).mpr (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨z i, (hgroup i _).mpr (Or.inr (Or.inr rfl)), rfl⟩
  have hinjSite : Function.Injective (fun i => (a i).val) :=
    fun _ _ he => a.injective (Subtype.ext he)
  have hd : (bs.flatMap blockLabels).Nodup := by
    rw [List.nodup_flatMap]
    constructor
    · intro b hb'
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb'
      rw [hlabels]
      have hlo : 0 < L (x i) := lt_of_lt_of_le (Nat.succ_pos _) (hlower _)
      have hlt' : L (x i) < L (y i) := hlt i
      have hadd' : L (x i) + L (y i) = L (z i) := hadd i
      have hyz : L (y i) < L (z i) := by omega
      have hxz := hlt'.trans hyz
      simp [ne_of_lt hlt', ne_of_lt hxz, ne_of_lt hyz]
    · rw [List.pairwise_map]
      apply (List.nodup_finRange 3).imp
      intro i j hij l hi hj
      obtain ⟨u, hu, hU⟩ := hmember i hi
      obtain ⟨v, hv, hV⟩ := hmember j hj
      have heq := hL (hU.trans hV.symm)
      subst v
      exact hij (hinjSite ((mem_filter.mp hu).2.symm.trans (mem_filter.mp hv).2))
  have hmag (m : ℕ) (hm : m ∈ sites) : 0 < m ∧ m ≤ n := by
    obtain ⟨hne, hmem⟩ := mem_erase.mp hm
    obtain ⟨v, _, hv⟩ := mem_image.mp hmem
    have hbound := hw v
    rw [← Int.natCast_natAbs, hv] at hbound
    exact ⟨Nat.pos_of_ne_zero hne, by exact_mod_cast hbound⟩
  have hinterval : sites ⊆ Finset.Icc 1 n := fun m hm => mem_Icc.mpr (hmag m hm)
  have hmin := card_le_card hinterval
  rw [show sites.card = 3 from hc, Nat.card_Icc] at hmin
  have hbound (b : Block) (hb' : b ∈ bs) :
      n + 1 ≤ b.1 ∧ n + 1 ≤ b.2 ∧ b.1 + b.2 ≤ n + 12 := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb'
    exact ⟨hlower _, hlower _, by simpa [B, L, hadd i] using hupper (z i)⟩
  refine ⟨by omega, base_upper_bound bs n hlen hd hbound, ?_⟩
  obtain ⟨ps, hp, hperm⟩ := partition_complete hlen hd (fun b hmem => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
    exact block_mem (hlower _) (hlt i) (hbound _ hmem).2.2)
  let _ : Nonempty W := ⟨x 0⟩
  let read (b : Block) := w (Function.invFun L b.1)
  have hread (i : Fin 3) : read (B i) = s i := by
    change w (Function.invFun L (L (x i))) = s i
    rw [Function.leftInverse_invFun hL (x i), hx]
  let rs := ps.flatMap (fun b => blockRows b (read b))
  have hsites' : ∀ b ∈ ps, read b ∈ signedSites n := by
    intro b hm
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp hm)
    rw [hread]
    have hh := hmag _ (a i).property
    exact signedSite_mem (by simpa only [hs] using hh.1) (by simpa only [hs] using hh.2)
  have hdist : ps.Pairwise (fun b c => (read b).natAbs ≠ (read c).natAbs) := by
    apply (hperm.pairwise_iff (fun h => Ne.symm h)).mpr
    rw [List.pairwise_map]
    apply (List.nodup_finRange 3).imp
    intro i j hij he
    apply hij
    apply hinjSite
    simpa only [hread, hs] using he
  have hr (i : Fin 3) :
      blockRows (B i) (read (B i)) = [(L (x i), w (x i)), (L (y i), w (y i)), (L (z i), w (z i))] := by
    simp [blockRows, B, L, hread i, hx i, hy i, hz i, hadd i]
  refine ⟨rs, List.mem_flatMap.mpr ⟨ps, hp,
    assignments_complete ps (signedSites n) read hsites' hdist⟩, ?_, ?_⟩
  · intro v hv
    have hm : (w v).natAbs ∈ sites := by
      simp [sites, hv, magnitudes, mem_image, Int.natAbs_eq_zero]
    obtain ⟨i, hi⟩ := a.surjective ⟨(w v).natAbs, hm⟩
    have he : (a i).val = (w v).natAbs := congrArg Subtype.val hi
    have hvgroup : v ∈ group w (a i).val := by simp [group, he]
    apply List.mem_flatMap.mpr
    refine ⟨B i, hperm.mem_iff.mpr (List.mem_map.mpr ⟨i, by simp, rfl⟩), ?_⟩
    rw [hr]
    rcases (hgroup i v).mp hvgroup with rfl | rfl | rfl <;> simp [L]
  · intro r hr'
    obtain ⟨b, hb', hrow⟩ := List.mem_flatMap.mp hr'
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp hb')
    rw [hr] at hrow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
    have hnonzero : s i ≠ 0 := by
      have := (mem_erase.mp (a i).property).1
      intro he
      have hz := hs i
      rw [he] at hz
      exact this (by simpa using hz.symm)
    rcases hrow with rfl | rfl | rfl
    · exact ⟨x i, by simpa [hx i] using hnonzero, rfl⟩
    · exact ⟨y i, by simpa [hy i] using hnonzero, rfl⟩
    · exact ⟨z i, by simpa [hz i] using hnonzero, rfl⟩

open Classical in
/-- An order-twelve ornament attached at three sites needs at least ten internal
arcs, for every base order and every labeling permitted by the weighted sum. -/
private theorem twelve_ge_ten {V W : Type} [Fintype V] [Fintype W]
    (G : Digraph V) (g : V → ℤ) (H : Digraph W) (h : W → ℤ)
    (hg : IsDDMLabeling G g) (hk : Fintype.card W = 12)
    (ha : UnshiftedAttachment 3 G g H h) :
    10 ≤ edgeCount H := by
  by_contra! hbudget
  let n := Fintype.card V
  let w := weight H h
  obtain ⟨hl, hw, hs, e, he, hb⟩ := balanced_of_attachment hg ha
  have hor := ((unshiftedAttachment_iff hg).mp ha).2.2.1
  obtain ⟨hc, hdegree, hend⟩ := nine_arc_structure hl hw (active_card e hb hs) (by omega)
  have hgroups := active_groups_card_three e hb hc hs
  obtain ⟨hnlo, hnhi, rs, hmem, hhasRow, hrealized⟩ := block_cover e hk hw hb hs hgroups
  let L := DDMOGThreeNodeOrnaments.label n e
  have hL : Function.Injective L := by
    intro x y hxy
    apply e.injective
    apply Fin.ext
    dsimp [L, DDMOGThreeNodeOrnaments.label] at hxy
    omega
  let adj (a b : ℕ) : Prop := ∃ x y, L x = a ∧ L y = b ∧ H.Adj x y
  have huniq {a b c d : ℕ} (hab : adj a b) (hcd : adj c d) : a = c ↔ b = d := by
    obtain ⟨x, y, rfl, rfl, hxy⟩ := hab
    obtain ⟨u, v, rfl, rfl, huv⟩ := hcd
    constructor
    · intro heq
      have hxu := hL heq
      subst u
      exact congrArg L ((hdegree x (hend hxy).1).2.unique hxy huv)
    · intro heq
      have hyv := hL heq
      subst v
      exact congrArg L ((hdegree y (hend hxy).2).1.unique hxy huv)
  have hyes : realizeRows (rs.map Prod.fst) rs [] = true := by
    apply realizeRows_complete _ adj @huniq rs [] (by simp)
    intro r hr
    obtain ⟨x, hx, rfl⟩ := hrealized r hr
    have hx' : x ∈ active H h := by simp [active, hx]
    obtain ⟨⟨p, hp, hpu⟩, ⟨q, hq, hqu⟩⟩ := hdegree x hx'
    have hp' : w p ≠ 0 := (mem_filter.mp (hend hp).1).2
    have hq' : w q ≠ 0 := (mem_filter.mp (hend hq).2).2
    have hpx : p ≠ x := fun h => by subst p; exact hor.asymm _ _ hp hp
    have hxq : x ≠ q := fun h => by subst q; exact hor.asymm _ _ hq hq
    have hpq : p ≠ q := fun h => by subst q; exact hor.asymm _ _ hp hq
    refine ⟨L p, List.mem_map.mpr ⟨(L p, w p), hhasRow p hp', rfl⟩,
      L q, List.mem_map.mpr ⟨(L q, w q), hhasRow q hq', rfl⟩,
      fun h => hpx (hL h), fun h => hxq (hL h), fun h => hpq (hL h), ?_,
      ⟨p, x, rfl, rfl, hp⟩, ⟨x, q, rfl, rfl, hq⟩⟩
    have hin (y : W) : H.Adj y x ↔ y = p := ⟨hpu y, fun e' => e'.symm ▸ hp⟩
    have hout (y : W) : H.Adj x y ↔ y = q := ⟨hqu y, fun e' => e'.symm ▸ hq⟩
    change (L p : ℤ) - (L q : ℤ) = weight H h x
    rw [show (L p : ℤ) = h p from he p, show (L q : ℤ) = h q from he q]
    simp only [weight, Set.mem_ofPred_eq, hin, hout, sum_ite_eq', mem_univ, ite_true]
  have hcheck : checkOrderTwelve n = true := by
    rcases (show n = 3 ∨ n = 4 by omega) with h | h
    · rw [h]; exact check_base_three.2
    · rw [h]; exact check_base_four.2
  have hno := List.all_eq_true.mp hcheck rs hmem
  rw [hyes] at hno
  contradiction

end Certificate

section Attainment

private def arcs : Finset (Fin 13 × Fin 13) :=
  {(0, 1), (1, 3), (3, 0), (4, 11), (11, 5), (5, 9), (9, 7), (7, 12), (12, 4)}

private def core : Digraph (Fin 13) := ⟨fun u v => (u, v) ∈ arcs⟩

private def label {k : ℕ} (i : Fin k) : ℤ := (i.val : ℤ) + 4

private def baseLabel (i : Fin 3) : ℤ := (i.val : ℤ) + 1

private def values : Fin 13 → ℤ := ![2, -3, 0, 1, 1, 2, 0, -3, 0, -2, 0, -1, 3]

private theorem core_oriented : Std.Asymm core.Adj := by
  refine ⟨?_⟩
  change ∀ u v : Fin 13, (u, v) ∈ arcs → (v, u) ∈ arcs → False
  decide +kernel

private theorem core_weight (i : Fin 13) : weight core label i = values i := by
  fin_cases i <;> norm_num [weight, core, arcs, label, values, Fin.sum_univ_succ]

private def extendedArcs {k : ℕ} (e : Fin 13 ↪ Fin k) : Finset (Fin k × Fin k) :=
  arcs.map (e.prodMap e)

private def extend {k : ℕ} (e : Fin 13 ↪ Fin k) : Digraph (Fin k) :=
  ⟨fun u v => (u, v) ∈ extendedArcs e⟩

private theorem adj_extend {k : ℕ} (e : Fin 13 ↪ Fin k) (u v : Fin k) :
    (extend e).Adj u v ↔ ∃ i j, core.Adj i j ∧ e i = u ∧ e j = v := by
  change (u, v) ∈ arcs.map (e.prodMap e) ↔ _
  simp only [mem_map, Prod.exists, Function.Embedding.coe_prodMap, Prod.map_apply,
    Prod.mk.injEq, core]

private theorem adj_on_image {k : ℕ} (e : Fin 13 ↪ Fin k) (i j : Fin 13) :
    (extend e).Adj (e i) (e j) ↔ core.Adj i j := by
  rw [adj_extend]
  simp [e.injective.eq_iff]

private theorem extend_oriented {k : ℕ} (e : Fin 13 ↪ Fin k) : Std.Asymm (extend e).Adj := by
  refine ⟨fun u v huv hvu => ?_⟩
  obtain ⟨i, j, hij, rfl, rfl⟩ := (adj_extend e u v).mp huv
  exact core_oriented.asymm i j hij ((adj_on_image e j i).mp hvu)

private theorem extended_count {k : ℕ} (e : Fin 13 ↪ Fin k) : edgeCount (extend e) = 9 := by
  classical
  unfold edgeCount
  rw [Fintype.card_subtype]
  have hs : univ.filter (fun p => (extend e).Adj p.1 p.2) = extendedArcs e := by
    ext p
    simp [extend]
  rw [hs, extendedArcs, card_map]
  decide +kernel

private theorem extended_weight {k : ℕ} (hk : 13 ≤ k) (i : Fin 13) :
    weight (extend (Fin.castLEEmb hk)) label (Fin.castLEEmb hk i) = values i := by
  classical
  let e := Fin.castLEEmb hk
  change weight (extend e) label (e i) = _
  rw [← core_weight]
  have restrict (g : Fin k → ℤ) (hg : ∀ v ∉ Set.range e, g v = 0) :
      (∑ v, g v) = ∑ j, g (e j) := by
    rw [← sum_map]
    exact (sum_subset (subset_univ _) fun v _ hv => hg v (by simpa using hv)).symm
  have hin (v : Fin k) (hv : v ∉ Set.range e) : ¬ (extend e).Adj v (e i) := by
    intro ha
    obtain ⟨j, _, _, hj, _⟩ := (adj_extend e _ _).mp ha
    exact hv ⟨j, hj⟩
  have hout (v : Fin k) (hv : v ∉ Set.range e) : ¬ (extend e).Adj (e i) v := by
    intro ha
    obtain ⟨_, j, _, _, hj⟩ := (adj_extend e _ _).mp ha
    exact hv ⟨j, hj⟩
  simp only [weight, Set.mem_ofPred_eq]
  rw [restrict _ (fun v hv => ite_eq_right (hin v hv)),
    restrict _ (fun v hv => ite_eq_right (hout v hv))]
  simp only [adj_on_image]
  rfl

private theorem isolated_weight {k : ℕ} (e : Fin 13 ↪ Fin k) {v : Fin k}
    (hv : v ∉ Set.range e) : weight (extend e) label v = 0 := by
  classical
  have hin (u : Fin k) : ¬ (extend e).Adj u v := by
    intro ha
    obtain ⟨_, j, _, _, hj⟩ := (adj_extend e _ _).mp ha
    exact hv ⟨j, hj⟩
  have hout (u : Fin k) : ¬ (extend e).Adj v u := by
    intro ha
    obtain ⟨i, _, _, hi, _⟩ := (adj_extend e _ _).mp ha
    exact hv ⟨i, hi⟩
  simp [weight, hin, hout]

private theorem label_bijOn (k : ℕ) :
    Set.BijOn (label : Fin k → ℤ) Set.univ (Set.Icc 4 (3 + (k : ℤ))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x _
    have := x.isLt
    simp only [Set.mem_Icc, label]
    omega
  · intro x _ y _ he
    apply Fin.ext
    simp only [label] at he
    omega
  · intro y hy
    simp only [Set.mem_Icc] at hy
    refine ⟨⟨(y - 4).toNat, by omega⟩, Set.mem_univ _, ?_⟩
    simp only [label]
    omega

/-- The order-eleven ten-arc construction with the additional isolated label 15. -/
private def twelveArcs : Finset (Fin 12 × Fin 12) :=
  {(0, 1), (0, 4), (1, 2), (2, 4), (3, 10), (4, 9), (5, 8), (8, 3), (9, 5), (10, 0)}
private def twelveWitness : Digraph (Fin 12) := ⟨fun v u => (v, u) ∈ twelveArcs⟩
private def twelveValues : Fin 12 → ℤ := ![1, -2, -3, -2, -3, 1, 0, 0, 2, -1, 3, 0]

private theorem twelve_attaches : UnshiftedAttachment 3 ⊥ baseLabel twelveWitness label := by
  classical
  have hbase : IsDDMLabeling (⊥ : Digraph (Fin 3)) baseLabel := edgeless_ddm 3
  have hweight (v : Fin 12) : weight twelveWitness label v = twelveValues v := by
    fin_cases v <;> norm_num [weight, twelveWitness, twelveArcs, label, twelveValues, Fin.sum_univ_succ]
  refine (unshiftedAttachment_iff hbase).mpr
    ⟨by simpa using label_bijOn 12, asymm_def.mpr (by simp), asymm_def.mpr ?_, ?_, ?_, ?_⟩
  · change ∀ {u v : Fin 12}, (u, v) ∈ twelveArcs → (v, u) ∈ twelveArcs → False
    have orient : ∀ u v : Fin 12, (u, v) ∈ twelveArcs → (v, u) ∈ twelveArcs → False := by
      decide +kernel
    exact fun {u v} => orient u v
  · simp only [hweight]
    decide +kernel
  · simp only [hweight]
    decide +kernel
  · simp only [hweight]
    decide +kernel

private theorem twelve_count : edgeCount twelveWitness = 10 := by
  classical
  unfold edgeCount
  rw [Fintype.card_subtype]
  have hf : univ.filter (fun e : Fin 12 × Fin 12 => twelveWitness.Adj e.1 e.2) = twelveArcs := by
    ext e
    simp [twelveWitness]
  rw [hf]
  decide +kernel

open Classical in
private theorem extended_attaches (k : ℕ) (hk : 13 ≤ k) :
    UnshiftedAttachment 3 ⊥ baseLabel (extend (Fin.castLEEmb hk)) label := by
  let e := Fin.castLEEmb hk
  let w := weight (extend e) label
  have hg : IsDDMLabeling ⊥ baseLabel := edgeless_ddm 3
  have hw (i : Fin 13) : w (e i) = values i := extended_weight hk i
  have hzero (v : Fin k) (hv : v ∉ Set.range e) : w v = 0 := isolated_weight e hv
  have fibres (c : ℤ) (hc : c ≠ 0) :
      (univ.filter (fun i => values i = c)).map e = univ.filter (fun v => w v = c) := by
    ext v
    simp only [mem_filter, mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (hw i).trans hi
    · intro hv
      by_cases he : v ∈ Set.range e
      · obtain ⟨i, rfl⟩ := he
        exact ⟨i, (hw i).symm.trans hv, rfl⟩
      · exact False.elim (hc (hv.symm.trans (hzero v he)))
  have hfit (v : Fin k) : w v = 0 ∨ ∃ u, |w v| = baseLabel u := by
    by_cases he : v ∈ Set.range e
    · obtain ⟨i, rfl⟩ := he
      rw [hw]
      exact (show ∀ i : Fin 13, values i = 0 ∨ ∃ u, |values i| = baseLabel u by
        decide +kernel) i
    · exact Or.inl (hzero v he)
  have hbal (v : Fin 3) :
      (∑ i with w i = baseLabel v, label i) = ∑ i with w i = -baseLabel v, label i := by
    have hne : baseLabel v ≠ 0 := by unfold baseLabel; omega
    rw [← fibres _ hne, ← fibres _ (neg_ne_zero.mpr hne), sum_map, sum_map]
    change (∑ i with values i = baseLabel v, label i) =
      ∑ i with values i = -baseLabel v, label i
    exact (show ∀ v : Fin 3, (∑ i with values i = baseLabel v, label i) =
      ∑ i with values i = -baseLabel v, label i from by decide +kernel) v
  have hset : (univ.image fun v => |w v|).erase 0 = {1, 2, 3} := by
    ext a
    simp only [mem_erase, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨ha, v, rfl⟩
      obtain hz | ⟨u, hu⟩ := hfit v
      · simp [hz] at ha
      · rw [hu]
        fin_cases u <;> decide +kernel
    · rintro (rfl | rfl | rfl)
      · exact ⟨by decide, e 3, by rw [hw]; decide +kernel⟩
      · exact ⟨by decide, e 0, by rw [hw]; decide +kernel⟩
      · exact ⟨by decide, e 12, by rw [hw]; decide +kernel⟩
  refine (unshiftedAttachment_iff hg).mpr
    ⟨?_, asymm_def.mpr (by simp), extend_oriented e, hfit, ?_, ?_⟩
  · simpa using label_bijOn k
  · intro v
    simpa only [sum_filter] using hbal v
  · change ((univ.image fun v => |w v|).erase 0).card = 3
    rw [hset]
    decide +kernel


end Attainment

/-- Over every finite DDM base, an unshifted three-site ornament needs at least
nine internal arcs. The exact minimum is ten at order twelve and nine at
every ornament order from thirteen onward, attained over an edgeless
three-vertex base. -/
theorem threeSites_nine_arc_threshold :
    (∀ {V W : Type} [Fintype V] [Fintype W] (G : Digraph V) (g : V → ℤ)
      (H : Digraph W) (h : W → ℤ), IsDDMLabeling G g →
      UnshiftedAttachment 3 G g H h →
      9 ≤ edgeCount H ∧ (Fintype.card W = 12 → 10 ≤ edgeCount H)) ∧
    (∃ H : Digraph (Fin 12),
      IsDDMLabeling (⊥ : Digraph (Fin 3)) (fun i => (i.val : ℤ) + 1) ∧
      UnshiftedAttachment 3 (⊥ : Digraph (Fin 3)) (fun i => (i.val : ℤ) + 1)
        H (fun i => (i.val : ℤ) + 4) ∧ edgeCount H = 10) ∧
    (∀ k : ℕ, 13 ≤ k → ∃ H : Digraph (Fin k),
      IsDDMLabeling (⊥ : Digraph (Fin 3)) (fun i => (i.val : ℤ) + 1) ∧
      UnshiftedAttachment 3 (⊥ : Digraph (Fin 3)) (fun i => (i.val : ℤ) + 1)
        H (fun i => (i.val : ℤ) + 4) ∧ edgeCount H = 9) := by
  refine ⟨fun G g H h hg ha => ⟨nine_le_arcs G g H h hg ha,
    fun hk => twelve_ge_ten G g H h hg hk ha⟩,
    ⟨twelveWitness, edgeless_ddm 3, twelve_attaches, twelve_count⟩, fun k hk => ?_⟩
  exact ⟨extend (Fin.castLEEmb hk), edgeless_ddm 3, extended_attaches k hk, extended_count _⟩

#print axioms threeSites_nine_arc_threshold

end D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.Threshold
