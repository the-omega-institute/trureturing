/- GID: D5/S3/Combinatorics/Graph/ZeroDivisor/Rather/PrimePowerGraph
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/ZeroDivisor/Rather/PrimePowerGraph
   mirror-E: none(waiver:unbounded-prime-power-graph-family)
   anchors: [mathlib/module/Mathlib.Data.Nat.Factorization.Basic]
   utility: none
   digest: Valuation layers count the independence polynomial of the prime-power times prime zero-divisor graph. -/
import D5.S3.Combinatorics.Graph.ZeroDivisor.RatherProblemOne
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.Card

/-!
Valuation layers count the independence polynomial of the prime-power times prime zero-divisor graph.
admission_basis: escape-witness
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Maximal selected Q-layer decomposition for a finite induced domain. -/


noncomputable section

open Finset Polynomial
open scoped BigOperators Classical
open D5.S3.StatisticalMechanics.HardCore.IndependentPartitionDeletion

namespace RatherLayers

variable {α : Type*} [DecidableEq α]

/-- A grading on a graph with P- and Q-vertices. -/
structure Grading (α : Type*) where
  isQ : α → Bool
  level : α → ℕ
  height : ℕ

namespace Grading

variable (d : Grading α) (V : Finset α)

def pDomain : Finset α := V.filter fun v => d.isQ v = false

def qLayer (j : ℕ) : Finset α :=
  V.filter fun v => d.isQ v = true ∧ d.level v = j

/-- Vertices below the adjacency threshold of the selected top Q-layer.
For Q-vertices the level must also be strictly below the selected layer. -/
def compatible (j : ℕ) : Finset α :=
  V.filter fun v => d.level v + j < d.height ∧
    (d.isQ v = false ∨ d.level v < j)

/-- A top layer contributes a nonempty subset if independent and a singleton if a clique. -/
def topChoices (j : ℕ) : Finset (Finset α) :=
  if 2 * j < d.height then (d.qLayer V j).powerset.erase ∅
  else (d.qLayer V j).powersetCard 1

/-- Independent sets whose largest selected Q-level is j. -/
def topFamily (j : ℕ) : Finset (Finset α) :=
  ((d.compatible V j).powerset ×ˢ d.topChoices V j).image
    fun pair => pair.1 ∪ pair.2

omit [DecidableEq α] in
private theorem compatible_disjoint_layer (j : ℕ) :
    Disjoint (d.compatible V j) (d.qLayer V j) := by
  rw [Finset.disjoint_left]
  intro v hv hw
  obtain ⟨_, _, hp | hl⟩ := Finset.mem_filter.mp hv
  · exact Bool.noConfusion (hp.symm.trans (Finset.mem_filter.mp hw).2.1)
  · exact (Nat.ne_of_lt hl) (Finset.mem_filter.mp hw).2.2

private theorem mem_topChoices {j : ℕ} {T : Finset α} :
    T ∈ d.topChoices V j ↔
      T ⊆ d.qLayer V j ∧ T.Nonempty ∧ (d.height ≤ 2 * j → T.card = 1) := by
  by_cases hj : 2 * j < d.height
  · simp [topChoices, hj, Finset.nonempty_iff_ne_empty, Nat.not_le.mpr hj, and_comm]
  · have hj' := Nat.le_of_not_gt hj
    simp only [topChoices, ite_eq_right hj, Finset.mem_powersetCard, hj', true_implies]
    constructor
    · rintro ⟨hs, hc⟩
      exact ⟨hs, Finset.card_pos.mp (by omega), hc⟩
    · rintro ⟨hs, _, hc⟩
      exact ⟨hs, hc⟩

/-- The recorded largest level is realized, and bounds all the selected Q-levels. -/
private theorem topFamily_level {j : ℕ} {S : Finset α}
    (hS : S ∈ d.topFamily V j) :
    (∃ v ∈ S, d.isQ v = true ∧ d.level v = j) ∧
      (∀ v ∈ S, d.isQ v = true → d.level v ≤ j) := by
  obtain ⟨⟨L, T⟩, hp, rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨hL, hT⟩ := Finset.mem_product.mp hp
  obtain ⟨hTsub, ⟨v, hv⟩, _⟩ := (mem_topChoices d V).mp hT
  refine ⟨⟨v, Finset.mem_union_right _ hv, (Finset.mem_filter.mp (hTsub hv)).2⟩, ?_⟩
  intro u hu hq
  rcases Finset.mem_union.mp hu with hu | hu
  · rcases (Finset.mem_filter.mp ((Finset.mem_powerset.mp hL) hu)).2.2 with hp | hl
    · simp [hq] at hp
    · exact hl.le
  · exact (Finset.mem_filter.mp (hTsub hu)).2.2.le

variable (G : SimpleGraph α) [DecidableRel G.Adj]

/-- Adjacency inside V is the sum threshold for distinct endpoints when either endpoint is Q. -/
def HasThresholdAdjacency : Prop :=
  ∀ ⦃u⦄, u ∈ V → ∀ ⦃v⦄, v ∈ V → u ≠ v →
    (G.Adj u v ↔ (d.isQ u = true ∨ d.isQ v = true) ∧ d.height ≤ d.level u + d.level v)

private theorem topFamily_independent (hadj : d.HasThresholdAdjacency V G)
    {j : ℕ} {S : Finset α} (hS : S ∈ d.topFamily V j) :
    S ∈ configurations G V := by
  obtain ⟨⟨L, T⟩, hp, rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨hL, hT⟩ := Finset.mem_product.mp hp
  obtain ⟨hTsub, _, hTcard⟩ := (mem_topChoices d V).mp hT
  have lower {v : α} (hv : v ∈ L) :
      v ∈ V ∧ d.level v + j < d.height ∧ (d.isQ v = false ∨ d.level v < j) :=
    Finset.mem_filter.mp ((Finset.mem_powerset.mp hL) hv)
  have upper {v : α} (hv : v ∈ T) : v ∈ V ∧ d.isQ v = true ∧ d.level v = j :=
    Finset.mem_filter.mp (hTsub hv)
  have hsub : L ∪ T ⊆ V := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact (lower hv).1
    · exact (upper hv).1
  apply Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, ?_⟩
  intro u hu v hv huv hEdge
  have h := (hadj (hsub hu) (hsub hv) huv).mp hEdge
  rcases Finset.mem_union.mp hu with hu | hu <;>
    rcases Finset.mem_union.mp hv with hv | hv
  · rcases h.1 with hq | hq
    · have hlt : d.level u < j := (lower hu).2.2.resolve_left (by simp [hq])
      have hlt' := (lower hv).2.1
      omega
    · have hlt : d.level v < j := (lower hv).2.2.resolve_left (by simp [hq])
      have hlt' := (lower hu).2.1
      omega
  · have hlt := (lower hu).2.1
    have heq := (upper hv).2.2
    omega
  · have hlt := (lower hv).2.1
    have heq := (upper hu).2.2
    omega
  · have heq := (upper hu).2.2
    have heq' := (upper hv).2.2
    have hc := hTcard (by omega)
    exact huv (Finset.card_le_one.mp hc.le u hu v hv)

private theorem configuration_mem_topFamily (hadj : d.HasThresholdAdjacency V G)
    {S : Finset α} (hS : S ∈ configurations G V)
    {j : ℕ} {w : α} (hw : w ∈ S) (hwQ : d.isQ w = true) (hwj : d.level w = j)
    (hmax : ∀ v ∈ S, d.isQ v = true → d.level v ≤ j) :
    S ∈ d.topFamily V j := by
  obtain ⟨hsub, hind⟩ := Finset.mem_filter.mp hS
  have hsub := Finset.mem_powerset.mp hsub
  let T := S ∩ d.qLayer V j
  let L := S \ d.qLayer V j
  have hTsub : T ⊆ d.qLayer V j := fun _ hv => (Finset.mem_inter.mp hv).2
  have hwT : w ∈ T :=
    Finset.mem_inter.mpr ⟨hw, Finset.mem_filter.mpr ⟨hsub hw, hwQ, hwj⟩⟩
  refine Finset.mem_image.mpr ⟨(L, T), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
  · apply Finset.mem_powerset.mpr
    intro v hv
    obtain ⟨hvS, hvT⟩ := Finset.mem_sdiff.mp hv
    have hvw : v ≠ w := by
      rintro rfl
      exact hvT (hTsub hwT)
    have hlt : d.level v + j < d.height := by
      by_contra! hge
      exact hind hvS hw hvw ((hadj (hsub hvS) (hsub hw) hvw).mpr
        ⟨Or.inr hwQ, hwj.symm ▸ hge⟩)
    refine Finset.mem_filter.mpr ⟨hsub hvS, hlt, ?_⟩
    cases hq : d.isQ v
    · exact Or.inl rfl
    · right
      refine lt_of_le_of_ne (hmax v hvS hq) ?_
      intro hvj
      exact hvT (Finset.mem_filter.mpr ⟨hsub hvS, hq, hvj⟩)
  · apply (mem_topChoices d V).mpr
    refine ⟨hTsub, ⟨w, hwT⟩, fun hj => ?_⟩
    apply Nat.le_antisymm _ (Finset.card_pos.mpr ⟨w, hwT⟩)
    apply Finset.card_le_one.mpr
    intro u hu v hv
    by_contra huv
    have hu' := (Finset.mem_filter.mp (hTsub hu)).2
    have hv' := (Finset.mem_filter.mp (hTsub hv)).2
    have huS := (Finset.mem_inter.mp hu).1
    have hvS := (Finset.mem_inter.mp hv).1
    exact hind huS hvS huv ((hadj (hsub huS) (hsub hvS) huv).mpr
      ⟨Or.inl hu'.1, by omega⟩)
  · ext v
    simp only [L, T, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto

/-- All independent configurations split into the P powerset and the families
indexed by the largest selected Q-level. -/
private theorem configurations_by_top_layer (hadj : d.HasThresholdAdjacency V G)
    (hQ : ∀ v ∈ V, d.isQ v = true → d.level v < d.height) :
    configurations G V = (d.pDomain V).powerset ∪
      (Finset.range d.height).biUnion (d.topFamily V) := by
  ext S
  simp only [Finset.mem_union, Finset.mem_biUnion]
  constructor
  · intro hS
    obtain ⟨hsub, _⟩ := Finset.mem_filter.mp hS
    have hsub := Finset.mem_powerset.mp hsub
    by_cases hsome : ∃ v ∈ S, d.isQ v = true
    · right
      let levels := (S.filter fun v => d.isQ v = true).image d.level
      obtain ⟨u, hu, huQ⟩ := hsome
      have hne : levels.Nonempty :=
        ⟨d.level u, Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, huQ⟩, rfl⟩⟩
      let j := levels.max' hne
      obtain ⟨w, hw, hwj⟩ := Finset.mem_image.mp (levels.max'_mem hne)
      obtain ⟨hwS, hwQ⟩ := Finset.mem_filter.mp hw
      have hj : j < d.height := by
        change levels.max' hne < d.height
        rw [← hwj]
        exact hQ w (hsub hwS) hwQ
      refine ⟨j, Finset.mem_range.mpr hj, ?_⟩
      apply configuration_mem_topFamily d V G hadj hS hwS hwQ hwj
      intro v hv hvQ
      exact levels.le_max' _ (Finset.mem_image.mpr
        ⟨v, Finset.mem_filter.mpr ⟨hv, hvQ⟩, rfl⟩)
    · left
      apply Finset.mem_powerset.mpr
      intro v hv
      exact Finset.mem_filter.mpr ⟨hsub hv, Bool.eq_false_of_not_eq_true
        (fun hq => hsome ⟨v, hv, hq⟩)⟩
  · rintro (hP | ⟨j, _, hj⟩)
    · have hp {v : α} (hv : v ∈ S) : v ∈ V ∧ d.isQ v = false :=
        Finset.mem_filter.mp ((Finset.mem_powerset.mp hP) hv)
      apply Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun _ hv => (hp hv).1), ?_⟩
      intro u hu v hv huv hEdge
      have h := ((hadj (hp hu).1 (hp hv).1 huv).mp hEdge).1
      simp [(hp hu).2, (hp hv).2] at h
    · exact topFamily_independent d V G hadj hj

private theorem disjoint_p_topFamily (j : ℕ) :
    Disjoint (d.pDomain V).powerset (d.topFamily V j) := by
  rw [Finset.disjoint_left]
  intro S hP hS
  obtain ⟨⟨v, hv, hq, _⟩, _⟩ := topFamily_level d V hS
  have hp := (Finset.mem_filter.mp ((Finset.mem_powerset.mp hP) hv)).2
  simp [hq] at hp

private theorem pairwise_topFamily : Pairwise (fun i j =>
    Disjoint (d.topFamily V i) (d.topFamily V j)) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro S hi hj
  obtain ⟨⟨u, hu, huQ, hui⟩, hiMax⟩ := topFamily_level d V hi
  obtain ⟨⟨v, hv, hvQ, hvj⟩, hjMax⟩ := topFamily_level d V hj
  exact hij (Nat.le_antisymm (hui ▸ hjMax u hu huQ) (hvj ▸ hiMax v hv hvQ))

omit [DecidableEq α] in
private theorem powerset_sum (A : Finset α) :
    (∑ S ∈ A.powerset, (X : Polynomial ℤ) ^ S.card) = (1 + X) ^ A.card := by
  simpa only [Finset.prod_const] using
    (Finset.prod_one_add (f := fun _ : α => (X : Polynomial ℤ)) A).symm

private theorem topChoices_sum (j : ℕ) :
    (∑ T ∈ d.topChoices V j, (X : Polynomial ℤ) ^ T.card) =
      if 2 * j < d.height then (1 + X) ^ (d.qLayer V j).card - 1
      else ((d.qLayer V j).card : Polynomial ℤ) * X := by
  by_cases hj : 2 * j < d.height
  · rw [topChoices, ite_eq_left hj, ite_eq_left hj,
      Finset.sum_erase_eq_sub (Finset.empty_mem_powerset _), powerset_sum]
    simp
  · rw [topChoices, ite_eq_right hj, ite_eq_right hj]
    calc
      _ = ∑ _T ∈ (d.qLayer V j).powersetCard 1, (X : Polynomial ℤ) := by
        apply Finset.sum_congr rfl
        intro T hT
        rw [(Finset.mem_powersetCard.mp hT).2, pow_one]
      _ = _ := by simp

private theorem union_inter_left {A B L T : Finset α} (hd : Disjoint A B)
    (hL : L ⊆ A) (hT : T ⊆ B) : (L ∪ T) ∩ A = L := by
  have hd' := (Finset.disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hT))
  rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hL, hd', Finset.union_empty]

private theorem topFamily_sum (j : ℕ) :
    (∑ S ∈ d.topFamily V j, (X : Polynomial ℤ) ^ S.card) =
      (1 + X) ^ (d.compatible V j).card *
        (if 2 * j < d.height then (1 + X) ^ (d.qLayer V j).card - 1
         else ((d.qLayer V j).card : Polynomial ℤ) * X) := by
  have hd := compatible_disjoint_layer d V j
  have sub {pair : Finset α × Finset α}
      (hp : pair ∈ (d.compatible V j).powerset ×ˢ d.topChoices V j) :
      pair.1 ⊆ d.compatible V j ∧ pair.2 ⊆ d.qLayer V j := by
    obtain ⟨hL, hT⟩ := Finset.mem_product.mp hp
    exact ⟨Finset.mem_powerset.mp hL, ((mem_topChoices d V).mp hT).1⟩
  unfold topFamily
  rw [Finset.sum_image]
  · rw [← powerset_sum, ← topChoices_sum, Finset.sum_mul_sum, ← Finset.sum_product']
    apply Finset.sum_congr rfl
    intro pair hp
    obtain ⟨hL, hT⟩ := sub hp
    rw [Finset.card_union_of_disjoint (hd.mono hL hT), pow_add]
  · intro a ha b hb hab
    obtain ⟨haL, haT⟩ := sub ha
    obtain ⟨hbL, hbT⟩ := sub hb
    apply Prod.ext
    · have h := congrArg (fun S => S ∩ d.compatible V j) hab
      change (a.1 ∪ a.2) ∩ d.compatible V j = (b.1 ∪ b.2) ∩ d.compatible V j at h
      rwa [union_inter_left hd haL haT, union_inter_left hd hbL hbT] at h
    · have h := congrArg (fun S => S ∩ d.qLayer V j) hab
      change (a.1 ∪ a.2) ∩ d.qLayer V j = (b.1 ∪ b.2) ∩ d.qLayer V j at h
      rwa [union_comm a.1, union_comm b.1,
        union_inter_left hd.symm haT haL, union_inter_left hd.symm hbT hbL] at h

/-- The ordinary independence polynomial, with one summand for each possible
largest selected Q-layer. Exponents use the actual cardinalities inside V. -/
private theorem independencePolynomial_by_top_layer (hadj : d.HasThresholdAdjacency V G)
    (hQ : ∀ v ∈ V, d.isQ v = true → d.level v < d.height) :
    independencePolynomial G V =
      (1 + X) ^ (d.pDomain V).card +
      (∑ j ∈ (Finset.range d.height).filter (fun j => 2 * j < d.height),
        ((1 + X) ^ (d.qLayer V j).card - 1) * (1 + X) ^ (d.compatible V j).card) +
      (∑ j ∈ (Finset.range d.height).filter (fun j => d.height ≤ 2 * j),
        ((d.qLayer V j).card : Polynomial ℤ) * X * (1 + X) ^ (d.compatible V j).card) := by
  have hd : Disjoint (d.pDomain V).powerset
      ((Finset.range d.height).biUnion (d.topFamily V)) :=
    (Finset.disjoint_biUnion_right _ _ _).mpr (fun j _ => disjoint_p_topFamily d V j)
  unfold independencePolynomial partition
  simp only [Finset.prod_const]
  rw [configurations_by_top_layer d V G hadj hQ, Finset.sum_union hd,
    Finset.sum_biUnion (fun _ _ _ _ hij => pairwise_topFamily d V hij),
    powerset_sum, add_assoc]
  congr 1
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [topFamily_sum]
  by_cases hj : 2 * j < d.height
  · simp only [hj, ite_true, Nat.not_le.mpr hj, ite_false, add_zero]
    exact mul_comm _ _
  · simp only [hj, ite_false, Nat.le_of_not_gt hj, ite_true, zero_add]
    exact mul_comm _ _



end Grading
end RatherLayers

open scoped Classical

namespace RatherCRT

variable {p h : ℕ}

def level (h : ℕ) (x : ZMod (p ^ h)) : ℕ :=
  if x = 0 then h else x.val.factorization p

private theorem level_lt (hp : p.Prime) {x : ZMod (p ^ h)} (hx : x ≠ 0) :
    level h x < h := by
  let : NeZero (p ^ h) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [level, ite_eq_right hx]
  by_contra! hle
  have hd := (hp.pow_dvd_iff_le_factorization ((ZMod.val_eq_zero x).not.mpr hx)).mpr hle
  exact (not_le_of_gt (ZMod.val_lt x))
    (Nat.le_of_dvd (Nat.pos_of_ne_zero ((ZMod.val_eq_zero x).not.mpr hx)) hd)

private theorem pow_dvd_val_iff (hp : p.Prime) {k : ℕ} (hk : k ≤ h) (x : ZMod (p ^ h)) :
    p ^ k ∣ x.val ↔ k ≤ level h x := by
  by_cases hx : x = 0
  · simp [level, hx, hk]
  · simpa only [level, ite_eq_right hx] using
      (hp.pow_dvd_iff_le_factorization (k := k) ((ZMod.val_eq_zero x).not.mpr hx))

private theorem mul_eq_zero_iff (hp : p.Prime) (x y : ZMod (p ^ h)) :
    x * y = 0 ↔ h ≤ level h x + level h y := by
  by_cases hx : x = 0
  · simp [hx, level]
  by_cases hy : y = 0
  · simp [hy, level]
  rw [← ZMod.val_eq_zero, ZMod.val_mul, ← Nat.dvd_iff_mod_eq_zero,
      hp.pow_dvd_iff_le_factorization
        (mul_ne_zero ((ZMod.val_eq_zero x).not.mpr hx) ((ZMod.val_eq_zero y).not.mpr hy)),
      Nat.factorization_mul ((ZMod.val_eq_zero x).not.mpr hx)
        ((ZMod.val_eq_zero y).not.mpr hy)]
  simp [level, hx, hy]

noncomputable def dvdValEquivFin (hp : p.Prime) {k : ℕ} (hk : k ≤ h) :
    {x : ZMod (p ^ h) // p ^ k ∣ x.val} ≃ Fin (p ^ (h - k)) := by
  letI : NeZero (p ^ h) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hsplit : p ^ k * p ^ (h - k) = p ^ h := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  have hpos : 0 < p ^ k := pow_pos hp.pos _
  have bound (m : ℕ) : p ^ k * m < p ^ h ↔ m < p ^ (h - k) := by
    rw [← hsplit, Nat.mul_lt_mul_left hpos]
  refine
    { toFun := fun x => ⟨x.1.val / p ^ k, (bound _).mp ?_⟩
      invFun := fun m => ⟨((p ^ k * m.val : ℕ) : ZMod (p ^ h)), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rw [Nat.mul_div_cancel' x.2]
    exact ZMod.val_lt _
  · rw [ZMod.val_natCast_of_lt ((bound _).mpr m.isLt)]
    exact dvd_mul_right _ _
  · intro x
    apply Subtype.ext
    change ((p ^ k * (x.1.val / p ^ k) : ℕ) : ZMod (p ^ h)) = x.1
    rw [Nat.mul_div_cancel' x.2, ZMod.natCast_zmod_val]
  · intro m
    apply Fin.ext
    change (((p ^ k * m.val : ℕ) : ZMod (p ^ h))).val / p ^ k = m.val
    rw [ZMod.val_natCast_of_lt ((bound _).mpr m.isLt), Nat.mul_comm, Nat.mul_div_cancel _ hpos]

private theorem card_dvdVal (hp : p.Prime) {k : ℕ} (hk : k ≤ h) :
    letI : NeZero (p ^ h) := ⟨pow_ne_zero _ hp.ne_zero⟩
    Fintype.card {x : ZMod (p ^ h) // p ^ k ∣ x.val} = p ^ (h - k) := by
  let : NeZero (p ^ h) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [Fintype.card_congr (dvdValEquivFin hp hk), Fintype.card_fin]

end RatherCRT

open scoped Classical

noncomputable section
namespace RatherCRT

open D5.S3.Combinatorics.Graph.ZeroDivisor
open D5.S3.StatisticalMechanics.HardCore.IndependentPartitionDeletion

variable {p q h : ℕ} [Fact p.Prime] [Fact q.Prime]

private theorem primeP : p.Prime := Fact.out
private theorem primeQ : q.Prime := Fact.out

local instance powNeZero : NeZero (p ^ h) := ⟨pow_ne_zero _ primeP.ne_zero⟩
local instance modulusNeZero : NeZero (p ^ h * q) :=
  ⟨mul_ne_zero (NeZero.ne _) primeQ.ne_zero⟩

abbrev Vertex (p h q : ℕ) := Support.Vertex (ZMod (p ^ h * q))

def crt (hpq : p ≠ q) : ZMod (p ^ h * q) ≃+* ZMod (p ^ h) × ZMod q :=
  ZMod.chineseRemainder (((Nat.coprime_primes primeP primeQ).mpr hpq).pow_left h)

def grading (hpq : p ≠ q) : RatherLayers.Grading (Vertex p h q) where
  isQ v := decide (((crt hpq) v.1).2 = 0)
  level v := level h (((crt hpq) v.1).1)
  height := h

private theorem crt_mul_eq_zero (hpq : p ≠ q) (x y : ZMod (p ^ h * q)) :
    x * y = 0 ↔
      (((crt hpq) x).2 = 0 ∨ ((crt hpq) y).2 = 0) ∧
        h ≤ level h (((crt hpq) x).1) + level h (((crt hpq) y).1) := by
  let e : ZMod (p ^ h * q) ≃+* ZMod (p ^ h) × ZMod q := crt hpq
  rw [← e.injective.eq_iff, map_zero, map_mul]
  change _ ↔ _
  rw [Prod.ext_iff]
  change (e x).1 * (e y).1 = 0 ∧ (e x).2 * (e y).2 = 0 ↔ _
  rw [mul_eq_zero_iff primeP, _root_.mul_eq_zero]
  exact and_comm

private theorem adj_iff (hpq : p ≠ q) (u v : Vertex p h q) :
    (Support.graph (ZMod (p ^ h * q))).Adj u v ↔
      u ≠ v ∧
        ((grading (h := h) hpq).isQ u = true ∨ (grading hpq).isQ v = true) ∧
        h ≤ (grading hpq).level u + (grading hpq).level v := by
  change (u ≠ v ∧ u.1 * v.1 = 0) ↔ _
  simpa [grading] using and_congr_right (fun _ : u ≠ v => crt_mul_eq_zero hpq u.1 v.1)

private theorem hasThresholdAdjacency (hpq : p ≠ q) :
    (grading (h := h) hpq).HasThresholdAdjacency Finset.univ
      (Support.graph (ZMod (p ^ h * q))) := by
  intro u _ v _ huv
  change _ ↔ ((grading (h := h) hpq).isQ u = true ∨ (grading hpq).isQ v = true) ∧
    h ≤ (grading hpq).level u + (grading hpq).level v
  simp only [adj_iff hpq, and_iff_right huv]

private theorem level_lt_of_isQ (hpq : p ≠ q) (v : Vertex p h q)
    (hv : (grading hpq).isQ v = true) : (grading hpq).level v < h := by
  apply level_lt primeP
  intro ha
  apply v.2.1
  apply (crt hpq).injective
  rw [map_zero]
  refine Prod.ext ha ?_
  simpa [grading] using hv

private theorem crt_ne_zero (hpq : p ≠ q) {x : ZMod (p ^ h * q)} (hx : x ≠ 0) :
    crt hpq x ≠ 0 := by
  intro hz
  exact hx ((crt hpq).injective (hz.trans (map_zero (crt hpq)).symm))

private theorem vertex_iff_crt (hpq : p ≠ q) (hh : 0 < h) (x : ZMod (p ^ h * q)) :
    (x ≠ 0 ∧ ∃ y : ZMod (p ^ h * q), y ≠ 0 ∧ x * y = 0) ↔
      (((crt hpq) x).2 = 0 ∧ ((crt hpq) x).1 ≠ 0) ∨
      (((crt hpq) x).2 ≠ 0 ∧ 1 ≤ level h (((crt hpq) x).1)) := by
  let e : ZMod (p ^ h * q) ≃+* ZMod (p ^ h) × ZMod q := crt hpq
  have nonzero {z : ZMod (p ^ h * q)} (hz : (e z).1 ≠ 0 ∨ (e z).2 ≠ 0) : z ≠ 0 := by
    rintro rfl
    simp at hz
  constructor
  · rintro ⟨hx, y, hy, hxy⟩
    obtain ⟨hzero, hsum⟩ := (crt_mul_eq_zero hpq x y).mp hxy
    change h ≤ level h (e x).1 + level h (e y).1 at hsum
    by_cases hxq : (e x).2 = 0
    · exact Or.inl ⟨hxq, fun hxp => crt_ne_zero hpq hx (Prod.ext hxp hxq)⟩
    · have hyq := hzero.resolve_left hxq
      have hyp : (e y).1 ≠ 0 := fun hz => crt_ne_zero hpq hy (Prod.ext hz hyq)
      have hlt := level_lt primeP hyp
      refine Or.inr ⟨hxq, ?_⟩
      change 1 ≤ level h (e x).1
      omega
  · rintro (⟨hxq, hxp⟩ | ⟨hxq, hxp⟩)
    · let y := e.symm (0, 1)
      have hy : e y = (0, 1) := e.apply_symm_apply _
      refine ⟨nonzero (Or.inl hxp), y, nonzero (Or.inr ?_), ?_⟩
      · rw [hy]
        exact one_ne_zero
      · apply (crt_mul_eq_zero hpq x y).mpr
        refine ⟨Or.inl hxq, ?_⟩
        change h ≤ level h (e x).1 + level h (e y).1
        simp [hy, level]
    · have hb : p ^ (h - 1) < p ^ h := Nat.pow_lt_pow_right primeP.one_lt (by omega)
      let v : ZMod (p ^ h) := (p ^ (h - 1) : ℕ)
      have hv : v.val = p ^ (h - 1) := ZMod.val_natCast_of_lt hb
      let y := e.symm (v, 0)
      have hy : e y = (v, 0) := e.apply_symm_apply _
      refine ⟨nonzero (Or.inr hxq), y, nonzero (Or.inl ?_), ?_⟩
      · rw [hy]
        intro hz
        have hvzero := (ZMod.val_eq_zero v).mpr hz
        rw [hv] at hvzero
        exact pow_ne_zero _ primeP.ne_zero hvzero
      · apply (crt_mul_eq_zero hpq x y).mpr
        change ((e x).2 = 0 ∨ (e y).2 = 0) ∧
          h ≤ level h (e x).1 + level h (e y).1
        rw [hy]
        have hvlevel : h - 1 ≤ level h v :=
          (pow_dvd_val_iff primeP (Nat.sub_le h 1) v).mp (by rw [hv])
        refine ⟨Or.inr rfl, ?_⟩
        change h ≤ level h (e x).1 + level h v
        change 1 ≤ level h (e x).1 at hxp
        omega

end RatherCRT

open scoped Classical

noncomputable section
namespace RatherCRT

open D5.S3.Combinatorics.Graph.ZeroDivisor
open D5.S3.StatisticalMechanics.HardCore.IndependentPartitionDeletion
open Finset Polynomial

variable {p q h : ℕ} [Fact p.Prime] [Fact q.Prime]

private theorem hp : p.Prime := Fact.out
private theorem hq : q.Prime := Fact.out

local instance : NeZero (p ^ h) := ⟨pow_ne_zero _ hp.ne_zero⟩
local instance : NeZero q := ⟨hq.ne_zero⟩
local instance : NeZero (p ^ h * q) := ⟨mul_ne_zero (NeZero.ne _) hq.ne_zero⟩

private theorem card_level_ge {k : ℕ} (hk : k ≤ h) :
    Fintype.card {x : ZMod (p ^ h) // k ≤ level h x} = p ^ (h - k) := by
  rw [Fintype.card_congr (Equiv.subtypeEquivRight
    (fun x => (pow_dvd_val_iff hp hk x).symm))]
  exact card_dvdVal hp hk

private theorem card_level_interval {a b : ℕ} (hab : a ≤ b) (hb : b ≤ h) :
    Fintype.card {x : ZMod (p ^ h) // a ≤ level h x ∧ level h x < b} =
      p ^ (h - a) - p ^ (h - b) := by
  let A := {x : ZMod (p ^ h) // a ≤ level h x}
  let B (x : A) : Prop := b ≤ level h x.1
  have e₁ : {x : A // B x} ≃ {x : ZMod (p ^ h) // b ≤ level h x} :=
    Equiv.subtypeSubtypeEquivSubtype (fun hx => hab.trans hx)
  have e₂ : {x : A // ¬ B x} ≃
      {x : ZMod (p ^ h) // a ≤ level h x ∧ level h x < b} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter _ _).trans
      (Equiv.subtypeEquivRight (fun _ => and_congr_right (fun _ => Nat.not_le)))
  rw [← Fintype.card_congr e₂, Fintype.card_subtype_compl B,
    Fintype.card_congr e₁, card_level_ge hb]
  exact congrArg (fun n => n - p ^ (h - b)) (card_level_ge (hab.trans hb))

private theorem card_q_nonzero :
    Fintype.card {y : ZMod q // y ≠ 0} = q - 1 := by
  rw [Fintype.card_subtype_compl (fun y : ZMod q => y = 0), ZMod.card,
    Fintype.card_subtype_eq]

private def sectorP (hpq : p ≠ q) (F : ZMod (p ^ h) → Prop) [DecidablePred F] : Finset (Vertex p h q) :=
  Finset.univ.filter (fun v => (crt hpq v.1).2 ≠ 0 ∧ F (crt hpq v.1).1)

private def sectorQ (hpq : p ≠ q) (F : ZMod (p ^ h) → Prop) [DecidablePred F] : Finset (Vertex p h q) :=
  Finset.univ.filter (fun v => (crt hpq v.1).2 = 0 ∧ F (crt hpq v.1).1)

private theorem card_sectorP (hpq : p ≠ q) (hh : 0 < h) (F : ZMod (p ^ h) → Prop)
    [DecidablePred F] :
    (sectorP hpq F).card =
      Fintype.card {x : ZMod (p ^ h) // 1 ≤ level h x ∧ F x} * (q - 1) := by
  let V (z : ZMod (p ^ h * q)) : Prop :=
    z ≠ 0 ∧ ∃ y : ZMod (p ^ h * q), y ≠ 0 ∧ z * y = 0
  let e := (crt (h := h) hpq).toEquiv
  let C (z : ZMod (p ^ h * q)) : Prop := (e z).2 ≠ 0 ∧ F (e z).1
  let P (x : ZMod (p ^ h)) : Prop := 1 ≤ level h x ∧ F x
  let Q (y : ZMod q) : Prop := y ≠ 0
  have transport : {z // V z ∧ C z} ≃ {xy : ZMod (p ^ h) × ZMod q // P xy.1 ∧ Q xy.2} :=
    e.subtypeEquiv (fun z => by
      change (V z ∧ (crt hpq z).2 ≠ 0 ∧ F (crt hpq z).1) ↔
        ((1 ≤ level h (crt hpq z).1 ∧ F (crt hpq z).1) ∧ (crt hpq z).2 ≠ 0)
      change (z ≠ 0 ∧ (∃ y : ZMod (p ^ h * q), y ≠ 0 ∧ z * y = 0)) ∧
        (crt hpq z).2 ≠ 0 ∧ F (crt hpq z).1 ↔ _
      rw [vertex_iff_crt hpq hh]
      tauto)
  have eqv : {v : Vertex p h q // C v.1} ≃ {x // P x} × {y // Q y} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter V C).trans
      (transport.trans Equiv.subtypeProdEquivProd)
  calc
    _ = Fintype.card {v : Vertex p h q // C v.1} := (Fintype.card_subtype _).symm
    _ = Fintype.card ({x // P x} × {y // Q y}) := Fintype.card_congr eqv
    _ = _ := by
      rw [Fintype.card_prod]
      exact congrArg (fun n => Fintype.card {x // P x} * n) (card_q_nonzero (q := q))

private theorem card_sectorQ (hpq : p ≠ q) (hh : 0 < h) (F : ZMod (p ^ h) → Prop)
    [DecidablePred F] (hF : ∀ a, F a → a ≠ 0) :
    (sectorQ hpq F).card =
      Fintype.card {x : ZMod (p ^ h) // F x} := by
  let V (z : ZMod (p ^ h * q)) : Prop :=
    z ≠ 0 ∧ ∃ y : ZMod (p ^ h * q), y ≠ 0 ∧ z * y = 0
  let e := (crt (h := h) hpq).toEquiv
  let C (z : ZMod (p ^ h * q)) : Prop := (e z).2 = 0 ∧ F (e z).1
  let Q (y : ZMod q) : Prop := y = 0
  have transport : {z // V z ∧ C z} ≃ {xy : ZMod (p ^ h) × ZMod q // F xy.1 ∧ Q xy.2} :=
    e.subtypeEquiv (fun z => by
      change (z ≠ 0 ∧ (∃ y : ZMod (p ^ h * q), y ≠ 0 ∧ z * y = 0)) ∧
        (crt hpq z).2 = 0 ∧ F (crt hpq z).1 ↔ F (crt hpq z).1 ∧ (crt hpq z).2 = 0
      rw [vertex_iff_crt hpq hh]
      have hz := hF (crt hpq z).1
      tauto)
  have eqv : {v : Vertex p h q // C v.1} ≃ {x // F x} × {y // Q y} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter V C).trans
      (transport.trans Equiv.subtypeProdEquivProd)
  calc
    _ = Fintype.card {v : Vertex p h q // C v.1} := (Fintype.card_subtype _).symm
    _ = Fintype.card ({x // F x} × {y // Q y}) := Fintype.card_congr eqv
    _ = _ := by rw [Fintype.card_prod, Fintype.card_subtype_eq, mul_one]

private theorem card_pDomain (hpq : p ≠ q) (hh : 0 < h) :
    ((grading (h := h) hpq).pDomain Finset.univ).card = (q - 1) * p ^ (h - 1) := by
  have heq : (grading (h := h) hpq).pDomain Finset.univ =
      sectorP (h := h) hpq (fun _ => True) := by
    ext v
    simp [RatherLayers.Grading.pDomain, grading, sectorP]
  rw [heq, card_sectorP hpq hh (fun _ => True)]
  have hc : Fintype.card {x : ZMod (p ^ h) // 1 ≤ level h x ∧ True} = p ^ (h - 1) :=
    (Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => Iff.of_eq (and_true _)))).trans
      (card_level_ge (p := p) hh)
  rw [hc, Nat.mul_comm]

private theorem card_qLayer (hpq : p ≠ q) {j : ℕ} (hj : j < h) :
    ((grading (h := h) hpq).qLayer Finset.univ j).card = (p - 1) * p ^ (h - j - 1) := by
  have heq : (grading (h := h) hpq).qLayer Finset.univ j =
      sectorQ (h := h) hpq (fun a => j ≤ level h a ∧ level h a < j + 1) := by
    ext v
    simp only [RatherLayers.Grading.qLayer, sectorQ, Finset.mem_filter, Finset.mem_univ, true_and,
      grading, decide_eq_true_eq]
    exact and_congr_right (fun _ =>
      show level h (crt hpq v.1).1 = j ↔
        j ≤ level h (crt hpq v.1).1 ∧ level h (crt hpq v.1).1 < j + 1 by omega)
  rw [heq, card_sectorQ hpq (Nat.zero_lt_of_lt hj)
    (fun a => j ≤ level h a ∧ level h a < j + 1)
    (fun a ha hz => by simp [hz, level] at ha; omega),
    card_level_interval (Nat.le_succ j) (Nat.succ_le_of_lt hj)]
  rw [show h - j - 1 = h - (j + 1) by omega,
    show h - j = (h - (j + 1)) + 1 by omega, pow_succ', Nat.sub_mul, Nat.one_mul]

private theorem card_compatible (hpq : p ≠ q) {j : ℕ} (hj : j < h) :
    ((grading (h := h) hpq).compatible Finset.univ j).card =
      (q - 1) * (p ^ (h - 1) - p ^ j) +
        (p ^ h - p ^ (h - min j (h - j))) := by
  let P := sectorP (h := h) hpq (fun a => level h a < h - j)
  let Q := sectorQ (h := h) hpq (fun a => level h a < min j (h - j))
  have hsplit : (grading (h := h) hpq).compatible Finset.univ j = P ∪ Q := by
    ext v
    simp only [RatherLayers.Grading.compatible, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, P, Q, sectorP, sectorQ, grading, decide_eq_false_iff_not, lt_min_iff]
    by_cases hv : (crt hpq v.1).2 = 0 <;> simp [hv] <;> omega
  have hd : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro v hv hw
    simp only [P, sectorP, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [Q, sectorQ, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact hv.1 hw.1
  rw [hsplit, Finset.card_union_of_disjoint hd]
  dsimp only [P, Q]
  rw [card_sectorP hpq (Nat.zero_lt_of_lt hj) (fun a => level h a < h - j),
    card_sectorQ hpq (Nat.zero_lt_of_lt hj) (fun a => level h a < min j (h - j))
    (fun a ha hz => by simp [hz, level, lt_min_iff] at ha; omega)]
  rw [card_level_interval (show 1 ≤ h - j by omega) (Nat.sub_le _ _), mul_comm _ (q - 1),
    show h - (h - j) = j by omega]
  congr 1
  rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun x : ZMod (p ^ h) =>
    show level h x < min j (h - j) ↔ 0 ≤ level h x ∧ level h x < min j (h - j) by simp)),
    card_level_interval (Nat.zero_le _) (by omega : min j (h - j) ≤ h), Nat.sub_zero]


end RatherCRT

open scoped Classical

noncomputable section
namespace RatherCRT

open D5.S3.Combinatorics.Graph.ZeroDivisor
open D5.S3.StatisticalMechanics.HardCore.IndependentPartitionDeletion
open Finset Polynomial

variable {p q h : ℕ} [Fact p.Prime] [Fact q.Prime]

private theorem polynomialPrimeP : p.Prime := Fact.out
private theorem polynomialPrimeQ : q.Prime := Fact.out

local instance : NeZero (p ^ h) := ⟨pow_ne_zero _ polynomialPrimeP.ne_zero⟩
local instance : NeZero (p ^ h * q) := ⟨mul_ne_zero (NeZero.ne _) polynomialPrimeQ.ne_zero⟩

set_option maxHeartbeats 1000000 in
theorem independencePolynomial_primePower_mul_prime (hpq : p ≠ q) (hh : 0 < h) :
    independencePolynomial (Support.graph (ZMod (p ^ h * q))) Finset.univ =
      (1 + X) ^ ((q - 1) * p ^ (h - 1)) +
      (∑ j ∈ (Finset.range h).filter (fun j => 2 * j < h),
        ((1 + X) ^ ((p - 1) * p ^ (h - j - 1)) - 1) *
          (1 + X) ^ ((q - 1) * (p ^ (h - 1) - p ^ j) +
            (p ^ h - p ^ (h - min j (h - j))))) +
      (∑ j ∈ (Finset.range h).filter (fun j => h ≤ 2 * j),
        (((p - 1) * p ^ (h - j - 1) : ℕ) : Polynomial ℤ) * X *
          (1 + X) ^ ((q - 1) * (p ^ (h - 1) - p ^ j) +
            (p ^ h - p ^ (h - min j (h - j))))) := by
  rw [RatherLayers.Grading.independencePolynomial_by_top_layer (grading hpq) Finset.univ
    (Support.graph (ZMod (p ^ h * q))) (hasThresholdAdjacency hpq)
    (fun v _ hv => level_lt_of_isQ hpq v hv), card_pDomain hpq hh]
  change (1 + X) ^ _ + (∑ j ∈ (Finset.range h).filter (fun j => 2 * j < h), _) +
    (∑ j ∈ (Finset.range h).filter (fun j => h ≤ 2 * j), _) = _
  refine congrArg₂ (fun A B : Polynomial ℤ => (1 + X) ^ ((q - 1) * p ^ (h - 1)) + A + B) ?_ ?_
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    rw [card_qLayer hpq hj', card_compatible hpq hj']
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    rw [card_qLayer hpq hj', card_compatible hpq hj']


end RatherCRT
