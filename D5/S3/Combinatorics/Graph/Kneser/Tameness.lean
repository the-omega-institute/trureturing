/- GID: D5/S3/Combinatorics/Graph/Kneser/Tameness
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Kneser/Tameness
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Tameness and strong tameness of Kneser graphs in Question 9.1. -/

import D5.S3.Combinatorics.Graph.Kneser.Matching
import D5.S3.Combinatorics.Graph.Kneser.LayerArithmetic

/-! Question 9.1 of Mijailovic–Petrache, arXiv:2612.06772v1.
Tameness uses the equal-degree and perfect-matching formulation of Lemma 5.2.
For Definition 5.3, every mixed pair in the positive cases has a `Γ⁰` endpoint.
The minimum covers of the two other layers therefore satisfy the covering condition. -/

namespace D5.S3.Combinatorics.Graph.Kneser

open Finset MatchingLayers LayerArithmetic

private theorem overlap_swap {n k : ℕ} (A B : Vertex n k) : overlap B A = overlap A B := by
  simp only [overlap, inter_comm B.val A.val]

private theorem overlap_le {n k : ℕ} (A B : Vertex n k) : overlap A B ≤ k :=
  (card_le_card inter_subset_left).trans_eq A.property

private theorem overlap_lt_of_ne {n k : ℕ} {A B : Vertex n k} (hne : A ≠ B) :
    overlap A B < k := by
  apply lt_of_le_of_ne (overlap_le A B)
  intro he
  have hInter : A.val ∩ B.val = A.val :=
    eq_of_subset_of_card_le inter_subset_left (A.property.trans he.symm).le
  exact hne (Subtype.ext (eq_of_subset_of_card_le (hInter ▸ inter_subset_right)
    (B.property.trans A.property.symm).le))

section Layers

variable {n k : ℕ} {hk : 0 < k} (hn : 2 * k < n)
variable {A B U W : Vertex n k} {i j : ℕ}

local notation "KG" => graph (n := n) hk
local notation "ρ" => width n k
local notation "σ" => overlap A B
local notation "η" => (k - overlap A B)
local notation "δ" => SimpleGraph.dist KG A B

include hn in
private theorem pairDist_eq_dist : pairDist ρ σ η = δ := by
  rw [dist_eq hk hn, pairDist, Nat.add_sub_of_le (overlap_le A B)]
  rfl

include hn in
private theorem neighbourDist_eq_dist (hu : InClass hk A B i U) :
    neighbourDist ρ σ η i = SimpleGraph.dist KG U B := by
  rw [dist_of_inClass hk hn hu, neighbourDist, Nat.add_sub_of_le (overlap_le A B)]
  rfl

include hn in
private theorem feasible_of_inClass (hu : InClass hk A B i U) : Feasible ρ η i :=
  le_min_iff.mp (inClass_index_le hk hn.le hu)

include hn in
private theorem star_iff (hu : InClass hk A B i U) :
    U ∈ gammaStar KG A B ↔ Star ρ σ η i := by
  change SimpleGraph.Adj KG A U ∧ SimpleGraph.dist KG U B = δ ↔ Feasible ρ η i ∧ _
  rw [pairDist_eq_dist (hk := hk) hn, neighbourDist_eq_dist hn hu]
  simp only [hu.1, feasible_of_inClass hn hu, true_and]

include hn in
private theorem plus_iff (hu : InClass hk A B i U) :
    U ∈ gammaPlus KG A B ↔ Plus ρ σ η i := by
  change SimpleGraph.Adj KG A U ∧ SimpleGraph.dist KG U B = δ + 1 ↔ Feasible ρ η i ∧ _
  rw [pairDist_eq_dist (hk := hk) hn, neighbourDist_eq_dist hn hu]
  simp only [hu.1, feasible_of_inClass hn hu, true_and]

include hn in
private theorem dist_le_cross_add_one (hw : SimpleGraph.Adj KG B W) :
    SimpleGraph.dist KG U B ≤ SimpleGraph.dist KG U W + 1 := by
  simpa only [SimpleGraph.dist_eq_one_iff_adj.mpr hw.symm] using
    (reachable hk hn U W).dist_triangle_left B

include hn in
private theorem exists_at_min_iff (hu : InClass hk A B i U) {t : ℕ}
    (hj : Feasible ρ η j) (lower : ∀ W, InClass hk B A j W → t ≤ SimpleGraph.dist KG U W) :
    (∃ W, InClass hk B A j W ∧ SimpleGraph.dist KG U W = t) ↔ M ρ σ η i j = t :=
  exists_opposite_at_lower_bound_iff hk hn hu (le_min hj.1 hj.2) lower

include hn in
/-- An opposite-side witness can be indexed by its class whenever the target is a lower bound. -/
private theorem exists_witness_iff (hu : InClass hk A B i U) {S : Set (Vertex n k)}
    {P : ℕ → Prop} {t : ℕ} (adj : ∀ W ∈ S, SimpleGraph.Adj KG B W)
    (mem : ∀ W j, InClass hk B A j W → (W ∈ S ↔ P j))
    (feasible : ∀ j, P j → Feasible ρ η j)
    (lower : ∀ W ∈ S, t ≤ SimpleGraph.dist KG U W) :
    (∃ W ∈ S, SimpleGraph.dist KG U W = t) ↔ ∃ j, P j ∧ M ρ σ η i j = t := by
  have test (j : ℕ) (hj : P j) :=
    exists_at_min_iff hn hu (feasible j hj) (fun W hw => lower W ((mem W j hw).mpr hj))
  constructor
  · rintro ⟨W, hw, hd⟩
    obtain ⟨j, ⟨_, hj⟩, _⟩ := existsUnique_inClass hk hn.le (adj W hw)
    have hp := (mem W j hj).mp hw
    exact ⟨j, hp, (test j hp).mp ⟨W, hj, hd⟩⟩
  · rintro ⟨j, hj, hd⟩
    obtain ⟨W, hw, hdist⟩ := (test j hj).mpr hd
    exact ⟨W, (mem W j hw).mpr hj, hdist⟩

include hn in
private theorem dist_pos (hne : A ≠ B) : 0 < δ := by
  exact Nat.pos_of_ne_zero (SimpleGraph.dist_ne_zero_iff_ne_and_reachable.mpr
    ⟨hne, reachable hk hn A B⟩)

include hn in
private theorem zero_iff (hu : InClass hk A B i U) :
    U ∈ gammaZero KG A B ↔ ZeroLayer ρ σ η i := by
  have opp (W : Vertex n k) (j : ℕ) (hw : InClass hk B A j W) :
      W ∈ gammaPlus KG B A ↔ Plus ρ σ η j := by
    simpa only [overlap_swap A B] using plus_iff hn hw
  have witnesses (hp : U ∈ gammaPlus KG A B) :=
    exists_witness_iff hn hu (fun _ hw => hw.1) opp (fun _ hj => hj.1)
      (t := δ) (fun W hw => by
        have hd := dist_le_cross_add_one hn (U := U) hw.1
        have hplus := hp.2
        omega)
  constructor
  · rintro ⟨hp, hw⟩
    obtain ⟨j, hj, hd⟩ := (witnesses hp).mp hw
    exact ⟨j, (plus_iff hn hu).mp hp, hj, hd.trans (pairDist_eq_dist hn).symm⟩
  · rintro ⟨j, hi, hj, hd⟩
    have hp := (plus_iff hn hu).mpr hi
    exact ⟨hp, (witnesses hp).mpr ⟨j, hj, hd.trans (pairDist_eq_dist hn)⟩⟩

private def baseSet (G : SimpleGraph (Vertex n k)) (A B : Vertex n k) :
    Layer → Set (Vertex n k)
  | .neg => gammaStar G A B
  | .zero => gammaPlus G A B
  | .one => gammaPlus G A B \ gammaZero G A B

private def baseClass (r s h : ℕ) (l : Layer) (i : ℕ) : Prop :=
  match l with
  | .neg => Star r s h i
  | .zero => Plus r s h i
  | .one => Plus r s h i ∧ ¬ ZeroLayer r s h i

/-- The arithmetic edge test for the matching layer at a pair. -/
private def classEdge (r s h : ℕ) : Layer → ℕ → ℕ → Prop
  | .neg => MinusEdge r s h
  | .zero => ZeroEdge r s h
  | .one => OneEdge r s h

private theorem baseSet_adj (l : Layer) (hu : U ∈ baseSet KG A B l) : SimpleGraph.Adj KG A U := by
  cases l with
  | neg => exact hu.1
  | zero => exact hu.1
  | one => exact hu.1.1

private theorem baseClass_feasible (l : Layer) (hi : baseClass ρ σ η l i) : Feasible ρ η i := by
  cases l with
  | neg => exact hi.1
  | zero => exact hi.1
  | one => exact hi.1.1

include hn in
private theorem baseSet_iff (l : Layer) (hu : InClass hk A B i U) :
    U ∈ baseSet KG A B l ↔ baseClass ρ σ η l i := by
  cases l with
  | neg => exact star_iff hn hu
  | zero => exact plus_iff hn hu
  | one => exact and_congr (plus_iff hn hu) (not_congr (zero_iff hn hu))

private theorem layerSet_def (l : Layer) :
    U ∈ layerSet KG A B l ↔
      U ∈ baseSet KG A B l ∧ ∃ W ∈ baseSet KG B A l, SimpleGraph.dist KG U W = target KG A B l := by
  cases l <;> exact Iff.rfl

include hn in
private theorem layer_target_le (l : Layer) (hu : U ∈ baseSet KG A B l)
    (hw : W ∈ baseSet KG B A l) : target KG A B l ≤ SimpleGraph.dist KG U W := by
  have hd := dist_le_cross_add_one hn (U := U) (baseSet_adj l hw)
  cases l with
  | neg =>
    have hs : SimpleGraph.dist KG U B = δ := hu.2
    change δ - 1 ≤ _
    omega
  | zero =>
    have hp : SimpleGraph.dist KG U B = δ + 1 := hu.2
    change δ ≤ _
    omega
  | one =>
    have hp : SimpleGraph.dist KG U B = δ + 1 := hu.1.2
    have hne : SimpleGraph.dist KG U W ≠ δ := fun he => hu.2 ⟨hu.1, W, hw.1, he⟩
    change δ + 1 ≤ _
    omega

include hn in
private theorem classEdge_iff (hne : A ≠ B) (l : Layer) :
    classEdge ρ σ η l i j ↔
      baseClass ρ σ η l i ∧ baseClass ρ σ η l j ∧ M ρ σ η i j = target KG A B l := by
  have hpos := dist_pos (hk := hk) hn hne
  have hd := pairDist_eq_dist (hk := hk) (A := A) (B := B) hn
  cases l with
  | neg =>
    change (Star ρ σ η i ∧ Star ρ σ η j ∧ M ρ σ η i j + 1 = pairDist ρ σ η) ↔
      (Star ρ σ η i ∧ Star ρ σ η j ∧ M ρ σ η i j = δ - 1)
    rw [hd]
    exact and_congr_right' (and_congr_right' (by omega))
  | zero => simp only [classEdge, ZeroEdge, baseClass, target, hd]
  | one => simp only [classEdge, OneEdge, baseClass, target, hd, and_assoc, and_left_comm]

private theorem classEdge_swap (l : Layer) :
    classEdge ρ σ η l i j ↔ classEdge ρ σ η l j i := by
  cases l <;>
    simp only [classEdge, MinusEdge, ZeroEdge, OneEdge, and_left_comm, M_comm,
      iff_self]

include hn in
/-- Membership in the paper's graph layer is equivalent to an arithmetic class witness. -/
private theorem mem_layerSet_iff_exists_classEdge (hne : A ≠ B) (l : Layer)
    (hu : InClass hk A B i U) :
    U ∈ layerSet KG A B l ↔ ∃ j, classEdge ρ σ η l i j := by
  rw [layerSet_def l]
  have opp (W : Vertex n k) (j : ℕ) (hw : InClass hk B A j W) :
      W ∈ baseSet KG B A l ↔ baseClass ρ σ η l j := by
    simpa only [overlap_swap A B] using baseSet_iff hn l hw
  have witnesses (hp : U ∈ baseSet KG A B l) :=
    exists_witness_iff hn hu (fun _ hw => baseSet_adj l hw) opp
      (fun _ hj => baseClass_feasible l hj) (fun _ hw => layer_target_le hn l hp hw)
  constructor
  · rintro ⟨hp, hw⟩
    obtain ⟨j, hj, hd⟩ := (witnesses hp).mp hw
    exact ⟨j, (classEdge_iff hn hne l).mpr ⟨(baseSet_iff hn l hu).mp hp, hj, hd⟩⟩
  · rintro ⟨j, he⟩
    obtain ⟨hi, hj, hd⟩ := (classEdge_iff hn hne l).mp he
    have hp := (baseSet_iff hn l hu).mpr hi
    exact ⟨hp, (witnesses hp).mpr ⟨j, hj, hd⟩⟩

include hn in
private theorem classEdge_of_layer_distance (hne : A ≠ B) (l : Layer)
    (hu : InClass hk A B i U) (hw : InClass hk B A j W)
    (hul : U ∈ layerSet KG A B l) (hwl : W ∈ layerSet KG B A l)
    (hd : SimpleGraph.dist KG U W = target KG A B l) : classEdge ρ σ η l i j := by
  have hU := ((layerSet_def l).mp hul).1
  have hW := ((layerSet_def l).mp hwl).1
  have hi := (baseSet_iff hn l hu).mp hU
  have hj : baseClass ρ σ η l j := by
    simpa only [overlap_swap A B] using (baseSet_iff hn l hw).mp hW
  have lower (V : Vertex n k) (hv : InClass hk B A j V) :
      target KG A B l ≤ SimpleGraph.dist KG U V := by
    apply layer_target_le hn l hU
    apply (baseSet_iff hn l hv).mpr
    simpa only [overlap_swap A B] using hj
  exact (classEdge_iff hn hne l).mpr
    ⟨hi, hj, (exists_at_min_iff hn hu (baseClass_feasible l hj) lower).mp ⟨W, hw, hd⟩⟩

include hn in
private theorem mixedEdge_of_mixedPair (hu : InClass hk A B i U) (hw : InClass hk B A j W)
    (hm : MixedPair KG A B U W) : MixedEdge ρ σ η i j := by
  have hparts : (Star ρ σ η i ∧ Plus ρ σ η j) ∨ (Plus ρ σ η i ∧ Star ρ σ η j) := by
    rcases hm.1 with ⟨hu', hw'⟩ | ⟨hu', hw'⟩
    · exact Or.inl ⟨(star_iff hn hu).mp hu',
        by simpa only [overlap_swap A B] using (plus_iff hn hw).mp hw'⟩
    · exact Or.inr ⟨(plus_iff hn hu).mp hu',
        by simpa only [overlap_swap A B] using (star_iff hn hw).mp hw'⟩
  have hj : Feasible ρ η j := by
    simpa only [overlap_swap A B] using feasible_of_inClass hn hw
  have lower (V : Vertex n k) (hv : InClass hk B A j V) : δ ≤ SimpleGraph.dist KG U V := by
    rcases hparts with ⟨_, hj⟩ | ⟨hi, _⟩
    · have hplus : V ∈ gammaPlus KG B A := (plus_iff hn hv).mpr
        (by simpa only [overlap_swap A B] using hj)
      have hdist := dist_le_cross_add_one hn (U := V) hu.1
      have hp : SimpleGraph.dist KG V A = SimpleGraph.dist KG B A + 1 := hplus.2
      rw [SimpleGraph.dist_comm (G := KG) (u := B) (v := A)] at hp
      rw [SimpleGraph.dist_comm (G := KG) (u := V) (v := U)] at hdist
      omega
    · have hplus := (plus_iff hn hu).mpr hi
      have hp : SimpleGraph.dist KG U B = δ + 1 := hplus.2
      have hdist := dist_le_cross_add_one hn (U := U) hv.1
      omega
  exact ⟨hparts, ((exists_at_min_iff hn hu hj lower).mp ⟨W, hw, hm.2⟩).trans
    (pairDist_eq_dist (hk := hk) hn).symm⟩

include hn in
private theorem no_eligibleMixed_of_classCover
    (cover : ∀ i j, MixedEdge ρ σ η i j → ZeroLayer ρ σ η i ∨ ZeroLayer ρ σ η j) :
    ¬ EligibleMixedPair KG A B U W := by
  rintro ⟨hm, hzU, hzW⟩
  have adj : SimpleGraph.Adj KG A U ∧ SimpleGraph.Adj KG B W :=
    hm.1.elim (fun h => ⟨h.1.1, h.2.1⟩) (fun h => ⟨h.1.1, h.2.1⟩)
  obtain ⟨i, ⟨_, hi⟩, _⟩ := existsUnique_inClass hk hn.le adj.1
  obtain ⟨j, ⟨_, hj⟩, _⟩ := existsUnique_inClass hk hn.le adj.2
  rcases cover i j (mixedEdge_of_mixedPair hn hi hj hm) with h | h
  · exact hzU ((zero_iff hn hi).mpr h)
  · exact hzW ((zero_iff hn hj).mpr (by simpa only [overlap_swap A B] using h))

include hn in
private theorem layerPerfectMatching_of_arithmetic (hne : A ≠ B) (l : Layer)
    (self : ∀ i, (∃ j, classEdge ρ σ η l i j) → classEdge ρ σ η l i i) :
    LayerPerfectMatching KG A B l := by
  apply layerPerfectMatching_of_classWitnesses hk hn
  intro i hactive
  have he : classEdge ρ σ η l i i := self i (by
    rcases hactive with ⟨u, hu⟩ | ⟨w, hw⟩
    · exact (mem_layerSet_iff_exists_classEdge hn hne l u.property).mp hu
    · simpa only [overlap_swap A B] using
        (mem_layerSet_iff_exists_classEdge hn hne.symm l w.property).mp hw)
  obtain ⟨hi, hj, hd⟩ := (classEdge_iff hn hne l).mp he
  have hfi := baseClass_feasible l hi
  obtain ⟨u⟩ := (neighborClass_nonempty_iff hk hn.le A B i).mpr (le_min hfi.1 hfi.2)
  have hU := (baseSet_iff hn l u.property).mpr hi
  have hW (w : Vertex n k) (hw : InClass hk B A i w) : w ∈ baseSet KG B A l :=
    (baseSet_iff hn l hw).mpr (by simpa only [overlap_swap A B] using hj)
  obtain ⟨w, hw, hdist⟩ := (exists_at_min_iff hn u.property (baseClass_feasible l hj)
    (fun w hw => layer_target_le hn l hU (hW w hw))).mpr hd
  refine ⟨u, ⟨w, hw⟩, ?_, ?_, hdist⟩
  · exact (mem_layerSet_iff_exists_classEdge hn hne l u.property).mpr ⟨i, he⟩
  · apply (mem_layerSet_iff_exists_classEdge hn hne.symm l hw).mpr
    exact ⟨i, by simpa only [overlap_swap A B] using he⟩

include hn in
private theorem no_layerPerfectMatching_of_arithmetic (hne : A ≠ B) (l : Layer)
    (edge : classEdge ρ σ η l i j) (only : ∀ m, classEdge ρ σ η l i m → m = j)
    (smaller : classSize ρ σ η j < classSize ρ σ η i) :
    ¬ LayerPerfectMatching KG A B l := by
  apply no_layerPerfectMatching_of_class_card_lt hk (i := i) (j := j)
  · intro a
    exact (mem_layerSet_iff_exists_classEdge hn hne l a.property).mpr ⟨j, edge⟩
  · intro b
    apply (mem_layerSet_iff_exists_classEdge hn hne.symm l b.property).mpr
    exact ⟨i, by simpa only [overlap_swap A B] using (classEdge_swap l).mp edge⟩
  · rw [card_neighborClass hk hn.le, card_neighborClass hk hn.le, overlap_swap A B]
    exact smaller
  · intro a b hab
    obtain ⟨m, ⟨_, hm⟩, _⟩ := existsUnique_inClass hk hn.le (adj_of_mem_layer _ _ _ b.property)
    have he := classEdge_of_layer_distance hn hne l a.property hm
      ((mem_layerSet_iff_exists_classEdge hn hne l a.property).mpr ⟨j, edge⟩) b.property hab
    exact only m he ▸ hm

include hn in
private theorem stronglyTameAt_of_arithmetic (hne : A ≠ B)
    (good : SameClassWitnessesAndCover ρ σ η) : StronglyTameAt KG A B := by
  apply stronglyTameAt_of_no_eligibleMixed
  · refine ⟨card_neighborSet_eq hk A B, fun l => layerPerfectMatching_of_arithmetic hn hne l ?_⟩
    cases l
    · exact good.1
    · exact good.2.1
    · exact good.2.2.1
  · intro u w
    exact no_eligibleMixed_of_classCover hn good.2.2.2

end Layers

section Classification

variable {n k : ℕ}

private theorem exists_pair_overlap (hn : 2 * k ≤ n) {s : ℕ} (hs : s < k) :
    ∃ A B : Vertex n k, A ≠ B ∧ overlap A B = s := by
  obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin n)))
    (n := k) (by simp only [card_univ, Fintype.card_fin]; omega)
  have hdiff : ((univ : Finset (Fin n)) \ A).card = n - k := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hA]
  obtain ⟨B, _, hB, hab⟩ := (exists_subset_card_inter_iff (subset_univ A) k s).mpr
    ⟨by omega, hs.le, by omega⟩
  refine ⟨⟨A, hA⟩, ⟨B, hB⟩, ?_, hab⟩
  intro he
  have he' : A = B := congrArg Subtype.val he
  rw [← he', inter_self, hA] at hab
  omega

private theorem not_tameAt_of_exceptional {hk : 0 < k} (hn : 2 * k < n)
    {A B : Vertex n k} (hne : A ≠ B)
    (hex : Exceptional (width n k) (overlap A B) (k - overlap A B)) :
    ¬ TameAt (graph hk) A B := by
  intro ht
  exact no_layerPerfectMatching_of_arithmetic hn hne .neg
    (i := 1) (j := 0)
    ((exceptional_minusEdge_iff hex).mpr rfl)
    (fun _ he => (exceptional_minusEdge_iff hex).mp he)
    (exceptional_classSize hex).2 (ht.2 .neg)

private theorem not_tameAt_of_disjoint {hk : 0 < k} (hn : 2 * k < n)
    {A B : Vertex n k} (hne : A ≠ B) (hs : overlap A B = 0)
    (hr : 3 ≤ width n k) (hrk : width n k + 2 ≤ k) :
    ¬ TameAt (graph hk) A B := by
  intro ht
  obtain ⟨only, smaller⟩ := disjoint_hall_obstruction hr hrk
  apply no_layerPerfectMatching_of_arithmetic hn hne .zero (i := width n k - 1) (j := 1)
    _ _ _ (ht.2 .zero)
  · simpa only [classEdge, hs, Nat.sub_zero] using (only 1).mpr rfl
  · intro j he
    exact (only j).mp (by simpa only [classEdge, hs, Nat.sub_zero] using he)
  · simpa only [hs, Nat.sub_zero] using smaller

/-- For widths one and two, the exceptional overlap is the only obstruction at a pair. -/
private theorem kneser_pair_classification {hk : 0 < k} (hn : 2 * k < n)
    (hr₂ : width n k ≤ 2) {A B : Vertex n k} (hne : A ≠ B) :
    TameAt (graph hk) A B ↔
      ¬ Exceptional (width n k) (overlap A B) (k - overlap A B) := by
  have hr : 0 < width n k := by unfold width; omega
  have hh : 0 < k - overlap A B := Nat.sub_pos_of_lt (overlap_lt_of_ne hne)
  exact ⟨fun ht he => not_tameAt_of_exceptional hn hne he ht, fun he =>
    (stronglyTameAt_of_arithmetic hn hne
      ((small_r_witnesses_and_cover_iff hr hr₂ hh).mpr he)).1⟩

private theorem stronglyTameAt_of_good_width {hk : 0 < k} (hn : 2 * k < n)
    (hrk : width n k + 2 ≤ k) (good : width n k = 1 ∨ (width n k = 2 ∧ k % 4 ≠ 3))
    {A B : Vertex n k} (hne : A ≠ B) : StronglyTameAt (graph hk) A B := by
  have hr : 0 < width n k := by unfold width; omega
  have hs := overlap_lt_of_ne hne
  apply stronglyTameAt_of_arithmetic hn hne
  exact (all_pairs_witnesses_and_cover_iff hr hrk).mpr good _ _
    (Nat.add_sub_of_le hs.le) (Nat.sub_pos_of_lt hs)

/-- Question 9.1, tameness at every distinct pair. -/
theorem kneser_tame_iff (hmin : 2 * k + 1 ≤ n) (hmax : n ≤ 3 * k - 2) :
    (∀ A B : Vertex n k, A ≠ B → TameAt (graph (by omega : 0 < k)) A B) ↔
      width n k = 1 ∨ (width n k = 2 ∧ k % 4 ≠ 3) := by
  have hn : 2 * k < n := by omega
  have hr : 0 < width n k := by unfold width; omega
  have hrk : width n k + 2 ≤ k := by unfold width; omega
  constructor
  · intro ht
    have hr₂ : width n k ≤ 2 := by
      by_contra! hlarge
      obtain ⟨A, B, hne, hs⟩ := exists_pair_overlap hn.le (s := 0) (by omega)
      exact not_tameAt_of_disjoint hn hne hs (by omega) hrk (ht A B hne)
    rcases (show width n k = 1 ∨ width n k = 2 by omega) with h₁ | h₂
    · exact Or.inl h₁
    · refine Or.inr ⟨h₂, ?_⟩
      intro hk₄
      obtain ⟨s, h, hsum, he⟩ := exceptional_exists_iff.mpr hk₄
      have hpos : 0 < h := by have := he.2.2; omega
      obtain ⟨A, B, hne, hs⟩ := exists_pair_overlap hn.le (s := s) (by omega)
      apply (kneser_pair_classification hn (by omega) hne).mp (ht A B hne)
      simpa only [h₂, hs, show k - s = h by omega] using he
  · intro good A B hne
    exact (stronglyTameAt_of_good_width hn hrk good hne).1

/-- Question 9.1, strong tameness at every distinct pair. -/
theorem kneser_stronglyTame_iff (hmin : 2 * k + 1 ≤ n) (hmax : n ≤ 3 * k - 2) :
    (∀ A B : Vertex n k, A ≠ B → StronglyTameAt (graph (by omega : 0 < k)) A B) ↔
      width n k = 1 ∨ (width n k = 2 ∧ k % 4 ≠ 3) := by
  constructor
  · intro ht
    exact (kneser_tame_iff hmin hmax).mp (fun A B hne => (ht A B hne).1)
  · intro good A B hne
    apply stronglyTameAt_of_good_width (by omega) _ good hne
    unfold width
    omega

end Classification

end D5.S3.Combinatorics.Graph.Kneser
