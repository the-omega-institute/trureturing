/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Threshold
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Threshold
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: none
   digest: Nine internal arcs are necessary at three occupied sites and attainable at every ornament order at least thirteen. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments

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
private theorem active_card {H : Digraph W} {h : W → ℤ} {n : ℕ} {k : ℕ}
    (e : W ≃ Fin k) (hb : Balanced n e (weight H h))
    (hc : ((magnitudes (weight H h)).erase 0).card = 3) :
    9 ≤ (active H h).card := by
  let w := weight H h
  let sites := (magnitudes w).erase 0
  have hfilter : univ.filter (fun x => (w x).natAbs ∈ sites) = active H h := by
    ext x
    simp [sites, active, w, magnitudes, mem_image, Int.natAbs_eq_zero]
  have hc' : (active H h).card = ∑ a ∈ sites, (group w a).card := by
    rw [← hfilter]
    exact (sum_card_fiberwise_eq_card_filter univ sites (fun x => (w x).natAbs)).symm
  rw [hc']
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

end Balance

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

/-- The arc lower bound holds over every DDM base. The edgeless three-vertex
base attains it at every ornament order from thirteen onward. -/
theorem threeSites_nine_arc_bound :
    (∀ {V W : Type} [Fintype V] [Fintype W] (G : Digraph V) (g : V → ℤ)
      (H : Digraph W) (h : W → ℤ), IsDDMLabeling G g →
      UnshiftedAttachment 3 G g H h → 9 ≤ edgeCount H) ∧
    (∀ k : ℕ, 13 ≤ k → ∃ H : Digraph (Fin k),
      IsDDMLabeling (⊥ : Digraph (Fin 3)) (fun i => (i.val : ℤ) + 1) ∧
      UnshiftedAttachment 3 (⊥ : Digraph (Fin 3)) (fun i => (i.val : ℤ) + 1)
        H (fun i => (i.val : ℤ) + 4) ∧ edgeCount H = 9) := by
  refine ⟨nine_le_arcs, fun k hk => ?_⟩
  exact ⟨extend (Fin.castLEEmb hk), edgeless_ddm 3, extended_attaches k hk, extended_count _⟩

#print axioms threeSites_nine_arc_bound

end D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.Threshold
