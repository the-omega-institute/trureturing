/- GID: D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeSingletonRedistribution
   generality: I
   mirror-B: D5/B/S3/Topology/StableCategory/JoinAttachments/RelativeConeSingletonRedistribution
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Singleton carrier chains give a graph factor and the complementary colour reduces to higher labels. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeFacePartition
import D5.S3.Topology.StableCategory.InheritedDepthConeAttachment

/-!
# Singleton-carrier redistribution in the first ordinary subdivision
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeSingletonRedistribution

open RelativeConeFacePartition (ConeFace old flag apexFace AugFace coneFaceIso)
open PartialOrder (NonemptyFiniteChains)
open PartialOrder.NonemptyFiniteChains (orderHomMap)
open RelativeCoverNecessity (FixedOrderMaps singletonChain)
open InheritedDepthConeAttachment (FixedFence)
open Relation (EqvGen)
open private liftedRegion from D5.S3.Topology.StableCategory.RelativeMaximaDoubleSubdivision
open private inclusion onRegion liftMap mem_liftMap liftMap_fixed liftMap_lands
  lift_comparison glueInclusion glue_fence glue_inclusion glue_on_left glue_on_right
  fixedFence_map from D5.S3.Topology.StableCategory.InheritedDepthConeAttachment
open private map_fence from D5.S3.Topology.SubdivisionCategoricalCover

local notation "S" => NonemptyFiniteChains
local notation "SB" => liftedRegion
open scoped Classical

variable {A : Type} [PartialOrder A] [OrderBot A]

local instance (priority := 2000) : DecidableEq (ConeFace A) := Classical.decEq _

private def supports (p : ConeFace A) : Finset A := insert (old p) (flag p)

private theorem supports_chain (p : ConeFace A) : IsChain (· ≤ ·) (supports p : Set A) := by
  intro x hx y hy hne
  rcases Finset.mem_insert.mp hx with rfl | hx
  · rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Or.inl le_rfl
    · exact Or.inl (p.property.2.2 _ hy)
  · rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Or.inr (p.property.2.2 _ hx)
    · exact p.property.2.1 hx hy hne

/-- Carrier of a literal pair face: the greatest member of its support and flag. -/
def carrier (p : ConeFace A) : A :=
  (Finset.exists_maximal (Finset.insert_nonempty (old p) (flag p))).choose

private theorem carrier_mem (p : ConeFace A) : carrier p ∈ supports p :=
  (Finset.exists_maximal (Finset.insert_nonempty (old p) (flag p))).choose_spec.1

theorem carrier_le_iff (p : ConeFace A) (a : A) :
    carrier p ≤ a ↔ old p ≤ a ∧ ∀ b ∈ flag p, b ≤ a := by
  have greatest (b : A) (hb : b ∈ supports p) : b ≤ carrier p := by
    by_cases he : b = carrier p
    · exact he.le
    · rcases supports_chain p hb (carrier_mem p) he with h | h
      · exact h
      · exact (Finset.exists_maximal (Finset.insert_nonempty (old p) (flag p))).choose_spec.2 hb h
  constructor
  · intro h
    exact ⟨(greatest _ (Finset.mem_insert_self _ _)).trans h,
      fun b hb => (greatest b (Finset.mem_insert_of_mem hb)).trans h⟩
  · intro h
    rcases Finset.mem_insert.mp (carrier_mem p) with he | hm
    · exact he ▸ h.1
    · exact h.2 _ hm

theorem carrier_mono : Monotone (carrier : ConeFace A → A) := by
  intro p q h
  have hq := (carrier_le_iff q (carrier q)).mp le_rfl
  exact (carrier_le_iff p _).mpr ⟨h.1.trans hq.1, fun b hb => hq.2 b (h.2 hb)⟩

private theorem carrier_apex : carrier (apexFace : ConeFace A) = ⊥ := by
  apply le_antisymm _ bot_le
  exact (carrier_le_iff _ _).mpr ⟨le_rfl, by simp [flag, apexFace]⟩

private theorem carrier_eq_bot (p : ConeFace A) (h : carrier p = ⊥) : p = apexFace := by
  have hp := (carrier_le_iff p ⊥).mp h.le
  have ho : old p = ⊥ := le_antisymm hp.1 bot_le
  have hf : flag p = {⊥} := by
    apply Finset.Subset.antisymm
    · intro b hb
      exact Finset.mem_singleton.mpr (le_antisymm (hp.2 b hb) bot_le)
    · obtain ⟨b, hb⟩ := p.property.1.resolve_left (fun h => h ho)
      exact Finset.singleton_subset_iff.mpr ((le_antisymm (hp.2 b hb) bot_le) ▸ hb)
  apply Subtype.ext
  exact Prod.ext ho hf

variable (rank : A → ℕ) (strictRank : StrictMono rank) (bottomRank : rank ⊥ = 0)

include strictRank bottomRank in
private theorem rank_zero {a : A} (h : rank a = 0) : a = ⊥ :=
  by
    by_contra he
    have hh := strictRank (lt_of_le_of_ne bot_le (Ne.symm he))
    omega

include strictRank bottomRank in
private theorem rank_one_interval {a b : A} (ha : rank a = 1) (hb : b ≤ a) : b = ⊥ ∨ b = a := by
  by_cases he : b = a
  · exact Or.inr he
  · have h := strictRank (lt_of_le_of_ne hb he)
    exact Or.inl (rank_zero rank strictRank bottomRank (by omega))

/-- The mixed chains contain both a singleton carrier and a larger carrier. -/
def mixedRegion : Set (S (ConeFace A)) :=
  {C | (∃ p ∈ C.finset, rank (carrier p) = 1) ∧
    ∃ p ∈ C.finset, 2 ≤ rank (carrier p)}

/-- Chain parameter consisting exclusively of singleton-carrier points. -/
def singletonRegion : Set (S (ConeFace A)) :=
  {C | ∀ p ∈ C.finset, rank (carrier p) = 1}

/-- The complement contains the pure singleton blocks and the high-label part. -/
def highPoints : Set (ConeFace A) := {p | rank (carrier p) ≠ 1}

def lowPoints : Set (ConeFace A) := {p | rank (carrier p) ≤ 1}

def trim : mixedRegion rank →o singletonRegion rank where
  toFun C := ⟨⟨C.val.finset.filter (fun p => rank (carrier p) = 1), by
    obtain ⟨p, hp, hr⟩ := C.property.1
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hr⟩⟩, by
      rintro ⟨p,hp⟩ ⟨q,hq⟩
      exact C.val.comparable ⟨p,(Finset.mem_filter.mp hp).1⟩ ⟨q,(Finset.mem_filter.mp hq).1⟩⟩,
    fun _ h => (Finset.mem_filter.mp h).2⟩
  monotone' := fun _ _ h => Finset.filter_subset_filter _ h

include strictRank in
/-- A chain cannot contain distinct singleton carriers. -/
theorem singleton_carrier_unique (C : S (ConeFace A)) {p q : ConeFace A}
    (hp : p ∈ C.finset) (hq : q ∈ C.finset)
    (hrp : rank (carrier p) = 1) (hrq : rank (carrier q) = 1) :
    carrier p = carrier q := by
  have equalOfLe {a b : A} (h : a ≤ b) (he : rank a = rank b) : a = b := by
    by_contra hn
    exact (ne_of_lt (strictRank (lt_of_le_of_ne h hn))) he
  rcases C.comparable ⟨p, hp⟩ ⟨q, hq⟩ with h | h
  · exact equalOfLe (carrier_mono h) (hrp.trans hrq.symm)
  · exact (equalOfLe (carrier_mono h) (hrq.trans hrp.symm)).symm


private theorem trim_le (C : mixedRegion rank) : (trim rank C).val ≤ C.val :=
  Finset.filter_subset _ _

theorem complement_eq : (mixedRegion rank)ᶜ = SB (highPoints rank) ∪ SB (lowPoints rank) := by
  ext C
  change ¬ ((∃ p ∈ C.finset, rank (carrier p) = 1) ∧ ∃ p ∈ C.finset, 2 ≤ rank (carrier p)) ↔
    (∀ p ∈ C.finset, rank (carrier p) ≠ 1) ∨ (∀ p ∈ C.finset, rank (carrier p) ≤ 1)
  constructor
  · intro h
    by_cases hs : ∃ p ∈ C.finset, rank (carrier p) = 1
    · right
      intro p hp
      by_contra! hn
      exact h ⟨hs, p, hp, by omega⟩
    · exact Or.inl (fun p hp he => hs ⟨p, hp, he⟩)
  · rintro (h | h) ⟨⟨p,hp,hr⟩,⟨q,hq,hs⟩⟩
    · exact h p hp hr
    · have := h q hq
      omega

/-- The five literal faces over a rank-one label, in path order from old vertex to apex. -/
private def pathPoint (a : A) (ha : a ≠ ⊥) (i : Fin 5) : ConeFace A :=
  if i.val = 0 then ⟨(a, ∅), Or.inl ha, by simp, by simp⟩
  else if i.val = 1 then ⟨(a, {a}), Or.inl ha, by simp, by simp⟩
  else if i.val = 2 then ⟨(⊥, {a}), Or.inr (Finset.singleton_nonempty _), by simp, by simp⟩
  else if i.val = 3 then ⟨(⊥, {⊥, a}), Or.inr (Finset.insert_nonempty _ _), by
      intro x hx y hy _
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp, by simp⟩
  else apexFace

private def pathLE (i j : Fin 5) : Prop :=
  i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 2 ∧ (j = 1 ∨ j = 3)) ∨ (i = 4 ∧ j = 3)

private theorem pathPoint_le (a : A) (ha : a ≠ ⊥) (i j : Fin 5) :
    pathPoint a ha i ≤ pathPoint a ha j ↔ pathLE i j := by
  have hn : ¬ a ≤ ⊥ := fun h => ha (le_antisymm h bot_le)
  fin_cases i <;> fin_cases j <;>
    change (old (pathPoint a ha _) ≤ old (pathPoint a ha _) ∧
      flag (pathPoint a ha _) ⊆ flag (pathPoint a ha _)) ↔ _ <;>
    simp [pathPoint, pathLE, old, flag, apexFace, ha, Ne.symm ha, hn,
      Finset.singleton_subset_iff, Finset.insert_subset_iff]
  intro h
  have hm : a ∈ ({⊥, a} : Finset A) := by simp
  rw [h] at hm
  exact ha (Finset.mem_singleton.mp hm)

private theorem pathPoint_carrier (a : A) (ha : a ≠ ⊥) (i : Fin 5) :
    carrier (pathPoint a ha i) = if i = 4 then ⊥ else a := by
  fin_cases i
  · change carrier (pathPoint a ha 0) = a
    apply le_antisymm
    · exact (carrier_le_iff _ _).mpr (by simp [pathPoint, old, flag])
    · exact ((carrier_le_iff (pathPoint a ha 0) _).mp le_rfl).1
  · change carrier (pathPoint a ha 1) = a
    apply le_antisymm
    · exact (carrier_le_iff _ _).mpr (by simp [pathPoint, old, flag])
    · exact ((carrier_le_iff (pathPoint a ha 1) _).mp le_rfl).1
  · change carrier (pathPoint a ha 2) = a
    apply le_antisymm
    · exact (carrier_le_iff _ _).mpr (by simp [pathPoint, old, flag])
    · exact ((carrier_le_iff (pathPoint a ha 2) _).mp le_rfl).2 a (by simp [pathPoint, flag])
  · change carrier (pathPoint a ha 3) = a
    apply le_antisymm
    · exact (carrier_le_iff _ _).mpr (by simp [pathPoint, old, flag])
    · exact ((carrier_le_iff (pathPoint a ha 3) _).mp le_rfl).2 a (by simp [pathPoint, flag])
  · change carrier (apexFace : ConeFace A) = ⊥
    exact carrier_apex

include strictRank in
private theorem pathPoint_exists (a : A) (ha : rank a = 1) (p : ConeFace A)
    (hp : carrier p ≤ a) : ∃ i : Fin 5,
      p = pathPoint a (by intro h; rw [h, bottomRank] at ha; omega) i := by
  have hz : a ≠ ⊥ := by intro h; rw [h, bottomRank] at ha; omega
  obtain ⟨ho, hf⟩ := (carrier_le_iff p a).mp hp
  have hflag : flag p ⊆ {⊥, a} := by
    intro b hb
    rcases rank_one_interval rank strictRank bottomRank ha (hf b hb) with h | h <;> simp [h]
  rcases rank_one_interval rank strictRank bottomRank ha ho with hs | hs
  · by_cases hbot : ⊥ ∈ flag p <;> by_cases hatom : a ∈ flag p
    · refine ⟨3, Subtype.ext (Prod.ext hs ?_)⟩
      exact Finset.Subset.antisymm hflag (Finset.insert_subset_iff.mpr
        ⟨hbot, Finset.singleton_subset_iff.mpr hatom⟩)
    · refine ⟨4, Subtype.ext (Prod.ext hs ?_)⟩
      ext b
      have hb : b ∈ flag p → b = ⊥ := by
        intro hm
        rcases Finset.mem_insert.mp (hflag hm) with h | h
        · exact h
        · exact (hatom ((Finset.mem_singleton.mp h) ▸ hm)).elim
      exact ⟨fun hm => Finset.mem_singleton.mpr (hb hm), fun hm => (Finset.mem_singleton.mp hm).symm ▸ hbot⟩
    · refine ⟨2, Subtype.ext (Prod.ext hs ?_)⟩
      ext b
      have hb : b ∈ flag p → b = a := by
        intro hm
        rcases Finset.mem_insert.mp (hflag hm) with h | h
        · exact (hbot (h ▸ hm)).elim
        · exact Finset.mem_singleton.mp h
      exact ⟨fun hm => Finset.mem_singleton.mpr (hb hm), fun hm => (Finset.mem_singleton.mp hm).symm ▸ hatom⟩
    · obtain ⟨b,hb⟩ := p.property.1.resolve_left (fun h => h hs)
      rcases Finset.mem_insert.mp (hflag hb) with he | he
      · exact (hbot (he ▸ hb)).elim
      · exact (hatom ((Finset.mem_singleton.mp he) ▸ hb)).elim
  · have hsub : flag p ⊆ {a} := by
      intro b hb
      apply Finset.mem_singleton.mpr
      exact le_antisymm (hf b hb) (hs ▸ p.property.2.2 b hb)
    by_cases h : a ∈ flag p
    · exact ⟨1, Subtype.ext (Prod.ext hs (Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr h)))⟩
    · refine ⟨0, Subtype.ext (Prod.ext hs (Finset.eq_empty_iff_forall_notMem.mpr ?_))⟩
      intro b hb
      exact h ((Finset.mem_singleton.mp (hsub hb)) ▸ hb)

private def literalSize (p : ConeFace A) : ℕ := rank (old p) + (flag p).card

include strictRank in
private theorem literalSize_strict : StrictMono (literalSize rank : ConeFace A → ℕ) := by
  intro p q h
  have hp : rank (old p) ≤ rank (old q) := strictRank.monotone h.le.1
  have hq : (flag p).card ≤ (flag q).card := Finset.card_le_card h.le.2
  by_contra! hh
  have e₁ : old p = old q := by
    by_contra he
    have hlt : rank (old p) < rank (old q) := strictRank (lt_of_le_of_ne h.le.1 he)
    unfold literalSize at hh
    omega
  have e₂ : flag p = flag q := Finset.eq_of_subset_of_card_le h.le.2 (by unfold literalSize at hh; omega)
  exact h.ne (Subtype.ext (Prod.ext e₁ e₂))

include strictRank bottomRank in
private theorem low_size {p : ConeFace A} (hp : rank (carrier p) = 1) :
    literalSize rank p ∈ ({1, 2} : Finset ℕ) := by
  obtain ⟨i, hi⟩ := pathPoint_exists rank strictRank bottomRank (carrier p) hp p le_rfl
  have hz : carrier p ≠ ⊥ := by intro he; rw [he, bottomRank] at hp; omega
  have hh : ¬ i = 4 := by
    intro he
    have h := congrArg carrier hi
    rw [pathPoint_carrier, if_pos he] at h
    exact hz h
  rw [hi]
  fin_cases i
  · change rank (carrier p) + 0 ∈ _
    simp [hp]
  · change rank (carrier p) + ({carrier p} : Finset A).card ∈ _
    simp [hp]
  · change rank (⊥ : A) + ({carrier p} : Finset A).card ∈ _
    simp [bottomRank]
  · change rank (⊥ : A) + ({⊥, carrier p} : Finset A).card ∈ _
    simp [bottomRank, Finset.card_insert_of_notMem, hz, Ne.symm hz]
  · exact (hh rfl).elim

include strictRank bottomRank in
/-- The trimmed range, ordered by inclusion in the actual first subdivision, has height at most two. -/
theorem singletonRegion_height : ∀ ⦃C D E : singletonRegion rank⦄, C < D → D < E → False := by
  intro C D E hCD hDE
  have hc : 0 < C.val.finset.card := Finset.card_pos.mpr C.val.nonempty
  have hd : C.val.finset.card < D.val.finset.card := Finset.card_lt_card hCD
  have he : D.val.finset.card < E.val.finset.card := Finset.card_lt_card hDE
  have hb : E.val.finset.card ≤ 2 := by
    calc
      _ ≤ ({1, 2} : Finset ℕ).card := by
        apply Finset.card_le_card_of_injOn (literalSize rank)
        · intro p hp
          exact low_size rank strictRank bottomRank (E.property p hp)
        · intro p hp q hq h
          rcases E.val.comparable ⟨p,hp⟩ ⟨q,hq⟩ with hl | hl
          · by_contra he
            exact (ne_of_lt (literalSize_strict rank strictRank (lt_of_le_of_ne hl he))) h
          · by_contra he
            exact (ne_of_lt (literalSize_strict rank strictRank (lt_of_le_of_ne hl (Ne.symm he)))) h.symm
      _ = 2 := by decide
  omega

private theorem pathPoint_injective (a : A) (ha : a ≠ ⊥) :
    Function.Injective (pathPoint a ha) := by
  intro i j h
  have h₁ := (pathPoint_le a ha i j).mp h.le
  have h₂ := (pathPoint_le a ha j i).mp h.ge
  fin_cases i <;> fin_cases j <;> simp_all [pathLE]

private def foldIndex (n i : Fin 5) : Fin 5 := max n i

private theorem foldIndex_mono (n i j : Fin 5) (h : pathLE i j) :
    pathLE (foldIndex n i) (foldIndex n j) := by
  fin_cases n <;> fin_cases i <;> fin_cases j <;> simp_all [pathLE, foldIndex, max_def]

private theorem foldIndex_step (n : Fin 4) (i : Fin 5) :
    if n.val % 2 = 0 then pathLE (foldIndex n.castSucc i) (foldIndex n.succ i)
    else pathLE (foldIndex n.succ i) (foldIndex n.castSucc i) := by
  fin_cases n <;> fin_cases i <;> simp [pathLE, foldIndex, max_def]

private def foldFun (n : Fin 5) (p : ConeFace A) (hp : rank (carrier p) ≤ 1) : ConeFace A :=
  if h : rank (carrier p) = 1 then
    pathPoint (carrier p) (by intro he; rw [he, bottomRank] at h; omega)
      (foldIndex n (pathPoint_exists rank strictRank bottomRank _ h p le_rfl).choose)
  else apexFace

private theorem foldFun_path (n i : Fin 5) (a : A) (ha : rank a = 1)
    (hz : a ≠ ⊥) (p : ConeFace A) (hp : rank (carrier p) ≤ 1)
    (he : p = pathPoint a hz i) :
    foldFun rank strictRank bottomRank n p hp = pathPoint a hz (foldIndex n i) := by
  have hc := congrArg carrier he
  rw [pathPoint_carrier] at hc
  by_cases hi : i = 4
  · subst i
    have hc' : carrier p = ⊥ := by simpa using hc
    have hn : rank (carrier p) ≠ 1 := by rw [hc', bottomRank]; decide
    rw [foldFun, dif_neg hn]
    have ht : foldIndex n (4 : Fin 5) = 4 := by fin_cases n <;> decide
    rw [ht]
    rfl
  · rw [if_neg hi] at hc
    have hr : rank (carrier p) = 1 := hc.symm ▸ ha
    rw [foldFun, dif_pos hr]
    have hs := (pathPoint_exists rank strictRank bottomRank _ hr p le_rfl).choose_spec
    generalize hj : (pathPoint_exists rank strictRank bottomRank (carrier p) hr p le_rfl).choose = j at hs ⊢
    subst a
    have he' : pathPoint (carrier p) hz j = pathPoint (carrier p) hz i := hs.symm.trans he
    rw [pathPoint_injective _ hz he']

private def lowFold (n : Fin 5) : lowPoints rank →o ConeFace A where
  toFun p := foldFun rank strictRank bottomRank n p.val p.property
  monotone' := by
    intro p q h
    change foldFun rank strictRank bottomRank n p.val p.property ≤
      foldFun rank strictRank bottomRank n q.val q.property
    by_cases hq : rank (carrier q.val) = 1
    · have hz : carrier q.val ≠ ⊥ := by intro he; rw [he, bottomRank] at hq; omega
      obtain ⟨i, hi⟩ := pathPoint_exists rank strictRank bottomRank _ hq p.val (carrier_mono h)
      obtain ⟨j, hj⟩ := pathPoint_exists rank strictRank bottomRank _ hq q.val le_rfl
      rw [foldFun_path rank strictRank bottomRank n i _ hq hz _ _ hi,
        foldFun_path rank strictRank bottomRank n j _ hq hz _ _ hj, pathPoint_le]
      exact foldIndex_mono n i j ((pathPoint_le _ hz i j).mp (hi ▸ hj ▸ h))
    · have hqr : rank (carrier q.val) = 0 := by have hq' : rank (carrier q.val) ≤ 1 := q.property; omega
      have hp : rank (carrier p.val) ≠ 1 := by
        have hm := strictRank.monotone (carrier_mono h)
        omega
      simp [foldFun, hq, hp]

private theorem lowFold_zero : lowFold rank strictRank bottomRank 0 = inclusion (lowPoints rank) := by
  apply OrderHom.ext
  funext p
  by_cases h : rank (carrier p.val) = 1
  · obtain ⟨i, hi⟩ := pathPoint_exists rank strictRank bottomRank _ h p.val le_rfl
    have hz : carrier p.val ≠ ⊥ := by intro he; rw [he, bottomRank] at h; omega
    change foldFun rank strictRank bottomRank 0 p.val p.property = p.val
    rw [foldFun_path rank strictRank bottomRank 0 i _ h hz _ _ hi]
    have e : foldIndex 0 i = i := by fin_cases i <;> decide
    rw [e, ← hi]
  · have hr : rank (carrier p.val) = 0 := by have hp' : rank (carrier p.val) ≤ 1 := p.property; omega
    change foldFun rank strictRank bottomRank 0 p.val p.property = p.val
    rw [foldFun, dif_neg h]
    exact (carrier_eq_bot _ (rank_zero rank strictRank bottomRank hr)).symm

private theorem lowFold_last : lowFold rank strictRank bottomRank 4 =
    OrderHom.const _ (apexFace : ConeFace A) := by
  apply OrderHom.ext
  funext p
  by_cases h : rank (carrier p.val) = 1
  · obtain ⟨i, hi⟩ := pathPoint_exists rank strictRank bottomRank _ h p.val le_rfl
    have hz : carrier p.val ≠ ⊥ := by intro he; rw [he, bottomRank] at h; omega
    change foldFun rank strictRank bottomRank 4 p.val p.property = apexFace
    rw [foldFun_path rank strictRank bottomRank 4 i _ h hz _ _ hi]
    have e : foldIndex 4 i = 4 := by fin_cases i <;> decide
    rw [e]
    rfl
  · exact dif_neg h

private theorem lowFold_fixed (n : Fin 5) (p : lowPoints rank)
    (h : p.val ∈ highPoints rank) : lowFold rank strictRank bottomRank n p = p.val := by
  have hr : rank (carrier p.val) = 0 := by have hp' : rank (carrier p.val) ≤ 1 := p.property; change rank (carrier p.val) ≠ 1 at h; omega
  change foldFun rank strictRank bottomRank n p.val p.property = p.val
  rw [foldFun, dif_neg h]
  exact (carrier_eq_bot _ (rank_zero rank strictRank bottomRank hr)).symm

private theorem lowFold_step (n : Fin 4) :
    if n.val % 2 = 0 then lowFold rank strictRank bottomRank n.castSucc ≤ lowFold rank strictRank bottomRank n.succ
    else lowFold rank strictRank bottomRank n.succ ≤ lowFold rank strictRank bottomRank n.castSucc := by
  have hpoint (p : lowPoints rank) :
      if n.val % 2 = 0 then lowFold rank strictRank bottomRank n.castSucc p ≤ lowFold rank strictRank bottomRank n.succ p
      else lowFold rank strictRank bottomRank n.succ p ≤ lowFold rank strictRank bottomRank n.castSucc p := by
    by_cases h : rank (carrier p.val) = 1
    · obtain ⟨i, hi⟩ := pathPoint_exists rank strictRank bottomRank _ h p.val le_rfl
      have hz : carrier p.val ≠ ⊥ := by intro he; rw [he, bottomRank] at h; omega
      let f (j : Fin 5) := foldFun rank strictRank bottomRank j p.val p.property
      change (if n.val % 2 = 0 then f n.castSucc ≤ f n.succ else f n.succ ≤ f n.castSucc)
      unfold f
      simp only [foldFun_path rank strictRank bottomRank _ i _ h hz _ _ hi, pathPoint_le]
      exact foldIndex_step n i
    · simp [lowFold, foldFun, h]
  split <;> rename_i h <;> intro p <;> simpa [h] using hpoint p

/-- High label augmentation, retaining bottom and every rank-at-least-two element. -/
abbrev HighAug (rank : A → ℕ) := {a : A // rank a ≠ 1}

def highFaceRegion : Set (ConeFace A) :=
  {p | rank (old p) ≠ 1 ∧ ∀ a ∈ flag p, rank a ≠ 1}

private def eraseSupport (p : ConeFace A) : A :=
  if rank (old p) = 1 then ⊥ else old p

private theorem eraseSupport_le (p : ConeFace A) : eraseSupport rank p ≤ old p := by
  unfold eraseSupport
  split <;> simp

def cut : highPoints rank →o ConeFace A where
  toFun p := ⟨(eraseSupport rank p.val, (flag p.val).filter (fun a => rank a ≠ 1)), by
    have h := carrier_mem p.val
    rcases Finset.mem_insert.mp h with he | hm
    · have hr : rank (old p.val) ≠ 1 := he ▸ p.property
      by_cases hz : old p.val = ⊥
      · right
        obtain ⟨a, ha⟩ := p.val.property.1.resolve_left (fun h => h hz)
        have hc := (carrier_le_iff p.val _).mp le_rfl
        have e : a = ⊥ := le_antisymm ((hc.2 a ha).trans (he.trans hz).le) bot_le
        exact ⟨a, Finset.mem_filter.mpr ⟨ha, by rw [e, bottomRank]; decide⟩⟩
      · exact Or.inl (by simpa [eraseSupport, hr] using hz)
    · exact Or.inr ⟨_, Finset.mem_filter.mpr ⟨hm, p.property⟩⟩,
    fun _ ha _ hb hne => p.val.property.2.1 (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hne,
    fun _ ha => (eraseSupport_le rank p.val).trans (p.val.property.2.2 _ (Finset.mem_filter.mp ha).1)⟩
  monotone' := by
    intro p q h
    refine ⟨?_, Finset.filter_subset_filter _ h.2⟩
    change eraseSupport rank p.val ≤ eraseSupport rank q.val
    unfold eraseSupport
    split
    · exact bot_le
    · rename_i hp
      split
      · rename_i hq
        rcases rank_one_interval rank strictRank bottomRank hq h.1 with he | he
        · exact he.le
        · change old p.val = old q.val at he
          exact (hp (by rw [he]; exact hq)).elim
      · exact h.1

private theorem cut_le : cut rank strictRank bottomRank ≤ inclusion (highPoints rank) :=
  fun p => ⟨eraseSupport_le rank _, Finset.filter_subset _ _⟩

/-- The descending cut retains the greatest label, hence the original carrier. -/
theorem cut_carrier (p : highPoints rank) :
    carrier (cut rank strictRank bottomRank p) = carrier p.val := by
  apply le_antisymm (carrier_mono (cut_le rank strictRank bottomRank p))
  change carrier p.val ≤ carrier (cut rank strictRank bottomRank p)
  have hc := (carrier_le_iff (cut rank strictRank bottomRank p) _).mp le_rfl
  rcases Finset.mem_insert.mp (carrier_mem p.val) with he | hm
  · have hn : rank (old p.val) ≠ 1 := he ▸ p.property
    have h : carrier p.val = old (cut rank strictRank bottomRank p) := by
      change carrier p.val = eraseSupport rank p.val
      rw [eraseSupport, if_neg hn, he]
    rw [h]
    exact hc.1
  · exact hc.2 _ (Finset.mem_filter.mpr ⟨hm, p.property⟩)


private theorem cut_lands (p : highPoints rank) : cut rank strictRank bottomRank p ∈ highFaceRegion rank := by
  change rank (eraseSupport rank p.val) ≠ 1 ∧ _
  refine ⟨?_, fun _ h => (Finset.mem_filter.mp h).2⟩
  unfold eraseSupport
  split
  · rw [bottomRank]; decide
  · assumption

private theorem cut_fixed (p : highPoints rank) (h : p.val ∈ highFaceRegion rank) :
    cut rank strictRank bottomRank p = p.val := by
  apply Subtype.ext
  exact Prod.ext (if_neg h.1) (Finset.filter_eq_self.mpr h.2)

/-- Every image point remains in the carrier of some point of the source chain. -/
def BlockPreserving {D : Set (S (ConeFace A))} (f : D →o S (ConeFace A)) : Prop :=
  ∀ C : D, ∀ p ∈ (f C).finset, ∃ q ∈ C.val.finset, carrier p ≤ carrier q

/-- Fences with carrier control and a fixed subregion at every intermediate row. -/
abbrev BlockRows (D E : Set (S (ConeFace A))) :=
  {f : FixedOrderMaps D E // BlockPreserving f.val}

abbrev BlockFence {D E : Set (S (ConeFace A))} (f g : BlockRows D E) : Prop :=
  EqvGen (fun f g => f.val.val ≤ g.val.val) f g

def blockIdentity (D E : Set (S (ConeFace A))) : BlockRows D E :=
  ⟨FixedOrderMaps.inclusion D E, fun _ p hp => ⟨p, hp, le_rfl⟩⟩

private def pointLift {U E : Set (ConeFace A)} (f : U →o ConeFace A)
    (hfix : ∀ p : U, p.val ∈ E → f p = p.val)
    (hbound : ∀ p : U, carrier (f p) ≤ carrier p.val) : BlockRows (SB U) (SB E) :=
  ⟨⟨liftMap f, liftMap_fixed f hfix⟩, by
    intro C p hp
    obtain ⟨q, hq, rfl⟩ := (mem_liftMap f C p).mp hp
    exact ⟨q.val, hq, hbound q⟩⟩

private theorem pointLift_identity (U E : Set (ConeFace A)) :
    pointLift (inclusion U) (E := E) (fun _ _ => rfl) (fun _ => le_rfl) =
      blockIdentity (SB U) (SB E) := by
  apply Subtype.ext
  apply Subtype.ext
  apply OrderHom.ext
  funext C
  exact liftMap_fixed (E := U) (inclusion U) (fun _ _ => rfl) C C.property

open private stage stage_mono adjacent_cross adjacent_same from D5.S3.Topology.DescendingClosureContiguity
open private unionMap from D5.S3.Topology.SubdivisionCategoricalCover

include strictRank in
/-- Endpoint-controlled version of the inherited comparison lift. The same
literal-size thresholds and union rows also bound every row by its old carrier. -/
private theorem bounded_comparison {U E : Set (ConeFace A)}
    {f g : U →o ConeFace A} (hfg : f ≤ g)
    (ff : ∀ p : U, p.val ∈ E → f p = p.val) (gf : ∀ p : U, p.val ∈ E → g p = p.val)
    (gb : ∀ p : U, carrier (g p) ≤ carrier p.val)
    (bound : ℕ) (hb : ∀ p : U, literalSize rank p.val ≤ bound) :
    BlockFence (pointLift g gf gb)
      (pointLift f ff (fun p => (carrier_mono (hfg p)).trans (gb p))) := by
  let r : U → ℕ := fun p => literalSize rank p.val
  have hr : StrictMono r := fun _ _ h => literalSize_strict rank strictRank h
  let F (k : ℕ) : U →o ConeFace A :=
    ⟨stage r g f k, stage_mono r hr g f (fun p => hfg p) k⟩
  have Ffix (k : ℕ) (p : U) (hp : p.val ∈ E) : F k p = p.val := by
    change stage r g f k p = p.val
    simp [stage, ff p hp, gf p hp]
  have Fb (k : ℕ) (p : U) : carrier (F k p) ≤ carrier p.val := by
    change carrier (stage r g f k p) ≤ carrier p.val
    unfold stage
    split
    · exact (carrier_mono (hfg p)).trans (gb p)
    · exact gb p
  have hchain (k : ℕ) (C : Set U) (hc : IsChain (· ≤ ·) C) :
      IsChain (· ≤ ·) (F k '' C ∪ F (k + 1) '' C) := by
    have cross (p q : U) (hp : p ∈ C) (hq : q ∈ C) :
        F k p ≤ F (k + 1) q ∨ F (k + 1) q ≤ F k p := by
      by_cases he : p = q
      · subst q
        exact Or.inr (adjacent_same r g f (fun p => hfg p) k p)
      · rcases hc hp hq he with h | h
        · exact Or.inl (adjacent_cross r hr g f (fun p => hfg p) k (lt_of_le_of_ne h he)).1
        · exact Or.inr (adjacent_cross r hr g f (fun p => hfg p) k (lt_of_le_of_ne h (Ne.symm he))).2
    intro x hx y hy _
    rcases hx with ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩ <;>
      rcases hy with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩
    · by_cases he : p = q
      · exact Or.inl (he ▸ le_rfl)
      · exact (hc hp hq he).imp (fun h => (F k).monotone h) (fun h => (F k).monotone h)
    · exact cross p q hp hq
    · exact (cross q p hq hp).symm
    · by_cases he : p = q
      · exact Or.inl (he ▸ le_rfl)
      · exact (hc hp hq he).imp (fun h => (F (k+1)).monotone h) (fun h => (F (k+1)).monotone h)
  let R (k : ℕ) : BlockRows (SB U) (SB E) := pointLift (F k) (Ffix k) (Fb k)
  let M (k : ℕ) : BlockRows (SB U) (SB E) := ⟨
    ⟨(unionMap (F k) (F (k+1)) (hchain k)).comp (onRegion U), by
      intro C hC
      apply NonemptyFiniteChains.ext
      change ((onRegion U C).map (F k)).finset ∪
        ((onRegion U C).map (F (k+1))).finset = C.val.finset
      have e₁ : (onRegion U C).map (F k) = C.val := liftMap_fixed _ (Ffix k) C hC
      have e₂ : (onRegion U C).map (F (k+1)) = C.val := liftMap_fixed _ (Ffix (k+1)) C hC
      rw [e₁, e₂, Finset.union_idempotent]⟩,
    by
      intro C p hp
      change p ∈ ((onRegion U C).map (F k)).finset ∪
        ((onRegion U C).map (F (k+1))).finset at hp
      rcases Finset.mem_union.mp hp with h | h
      · exact (R k).property C p h
      · exact (R (k+1)).property C p h⟩
  have H (k : ℕ) : BlockFence (R 0) (R k) := by
    induction k with
    | zero => exact .refl _
    | succ k ih =>
      have h₁ : (R k).val.val ≤ (M k).val.val := fun _ => Finset.subset_union_left
      have h₂ : (R (k+1)).val.val ≤ (M k).val.val := fun _ => Finset.subset_union_right
      exact .trans _ _ _ ih (.trans _ _ _ (.rel _ _ h₁) (.symm _ _ (.rel _ _ h₂)))
  have hstart : R 0 = pointLift g gf gb := by
    apply Subtype.ext
    apply Subtype.ext
    apply OrderHom.ext
    funext C
    have he : F 0 = g := by
      apply OrderHom.ext
      funext p
      simp [F, stage]
    simp [R, pointLift, he]
  have hend : R (bound + 1) = pointLift f ff (fun p => (carrier_mono (hfg p)).trans (gb p)) := by
    apply Subtype.ext
    apply Subtype.ext
    apply OrderHom.ext
    funext C
    have he : F (bound + 1) = f := by
      apply OrderHom.ext
      funext p
      have h := Nat.lt_succ_of_le (hb p)
      simpa [F, stage, r, h]
    simp [R, pointLift, he]
  rw [← hstart, ← hend]
  exact H (bound+1)

private theorem lowFold_bound (n : Fin 5) (p : lowPoints rank) :
    carrier (lowFold rank strictRank bottomRank n p) ≤ carrier p.val := by
  by_cases h : rank (carrier p.val) = 1
  · obtain ⟨i, hi⟩ := pathPoint_exists rank strictRank bottomRank _ h p.val le_rfl
    have hz : carrier p.val ≠ ⊥ := by intro he; rw [he, bottomRank] at h; omega
    change carrier (foldFun rank strictRank bottomRank n p.val p.property) ≤ _
    rw [foldFun_path rank strictRank bottomRank n i _ h hz _ _ hi, pathPoint_carrier]
    split <;> simp
  · change carrier (foldFun rank strictRank bottomRank n p.val p.property) ≤ _
    rw [foldFun, dif_neg h, carrier_apex]
    exact bot_le

private def lowRow (n : Fin 5) : BlockRows (SB (lowPoints rank)) (SB (highPoints rank)) :=
  pointLift (lowFold rank strictRank bottomRank n)
    (lowFold_fixed rank strictRank bottomRank n) (lowFold_bound rank strictRank bottomRank n)

private theorem lowRow_fence (bound : ℕ) (hb : ∀ p : ConeFace A, literalSize rank p ≤ bound) :
    BlockFence (lowRow rank strictRank bottomRank 0) (lowRow rank strictRank bottomRank 4) := by
  have step (n : Fin 4) :
      BlockFence (lowRow rank strictRank bottomRank n.castSucc) (lowRow rank strictRank bottomRank n.succ) := by
    have h := lowFold_step rank strictRank bottomRank n
    by_cases hn : n.val % 2 = 0
    · rw [if_pos hn] at h
      exact .symm _ _ (bounded_comparison rank strictRank h
        (lowFold_fixed rank strictRank bottomRank _) (lowFold_fixed rank strictRank bottomRank _)
        (lowFold_bound rank strictRank bottomRank _) bound (fun p => hb p.val))
    · rw [if_neg hn] at h
      exact bounded_comparison rank strictRank h
        (lowFold_fixed rank strictRank bottomRank _) (lowFold_fixed rank strictRank bottomRank _)
        (lowFold_bound rank strictRank bottomRank _) bound (fun p => hb p.val)
  exact .trans _ _ _ (step 0) (.trans _ _ _ (step 1) (.trans _ _ _ (step 2) (step 3)))

private theorem regionLower (U : Set (ConeFace A)) : IsLowerSet (SB U) :=
  fun _ _ h hs p hp => hs p (h hp)

def W0 : Set (S (ConeFace A)) := SB (highPoints rank) ∪ SB (lowPoints rank)

private def glueLowMap (f : FixedOrderMaps (SB (lowPoints rank)) (SB (highPoints rank))) :
    FixedOrderMaps (W0 rank) (SB (highPoints rank)) :=
  glueInclusion (regionLower (highPoints rank)) (regionLower (lowPoints rank))
    (E := SB (highPoints rank)) (fun _ h => h) (fun _ h => h.1) f

private theorem glueLowMap_left (f : FixedOrderMaps (SB (lowPoints rank)) (SB (highPoints rank)))
    (C : W0 rank) (h : C.val ∈ SB (highPoints rank)) :
    (glueLowMap rank f).val C = C.val :=
  glue_on_left (hA := regionLower (highPoints rank)) (hB := regionLower (lowPoints rank))
    (hE := fun _ h => h) (hF := fun _ h => h.1) f C h

private theorem glueLowMap_right (f : FixedOrderMaps (SB (lowPoints rank)) (SB (highPoints rank)))
    (C : W0 rank) (h : C.val ∈ SB (lowPoints rank)) :
    (glueLowMap rank f).val C = f.val ⟨C.val, h⟩ :=
  glue_on_right (hA := regionLower (highPoints rank)) (hB := regionLower (lowPoints rank))
    (hE := fun _ h => h) (hF := fun _ h => h.1) f C h

private def glueLow (f : BlockRows (SB (lowPoints rank)) (SB (highPoints rank))) :
    BlockRows (W0 rank) (SB (highPoints rank)) :=
  ⟨glueLowMap rank f.val, by
    intro C p hp
    change p ∈ ((glueLowMap rank f.val).val C).finset at hp
    rcases C.property with h | h
    · rw [glueLowMap_left rank f.val C h] at hp
      exact ⟨p, hp, le_rfl⟩
    · rw [glueLowMap_right rank f.val C h] at hp
      exact f.property ⟨C.val,h⟩ p hp⟩

private theorem glueLow_mono {f g : BlockRows (SB (lowPoints rank)) (SB (highPoints rank))}
    (h : f.val.val ≤ g.val.val) : (glueLow rank f).val.val ≤ (glueLow rank g).val.val := by
  intro C
  change (glueLowMap rank f.val).val C ≤ (glueLowMap rank g.val).val C
  rcases C.property with hC | hC
  · rw [glueLowMap_left rank f.val C hC, glueLowMap_left rank g.val C hC]
  · rw [glueLowMap_right rank f.val C hC, glueLowMap_right rank g.val C hC]
    exact h ⟨C.val,hC⟩

private theorem glueLow_first :
    glueLow rank (lowRow rank strictRank bottomRank 0) =
      blockIdentity (W0 rank) (SB (highPoints rank)) := by
  have he : lowRow rank strictRank bottomRank 0 =
      blockIdentity (SB (lowPoints rank)) (SB (highPoints rank)) := by
    apply Subtype.ext
    apply Subtype.ext
    apply OrderHom.ext
    funext C
    change liftMap (lowFold rank strictRank bottomRank 0) C = C.val
    rw [lowFold_zero]
    exact liftMap_fixed (E := lowPoints rank) (inclusion _) (fun _ _ => rfl) C C.property
  rw [he]
  apply Subtype.ext
  exact glue_inclusion (regionLower (highPoints rank)) (regionLower (lowPoints rank))
    (fun _ h => h) (fun _ h => h.1)

private def collapseLow : BlockRows (W0 rank) (SB (highPoints rank)) :=
  glueLow rank (lowRow rank strictRank bottomRank 4)

private theorem collapseLow_lands (C : W0 rank) :
    (collapseLow rank strictRank bottomRank).val.val C ∈ SB (highPoints rank) := by
  rcases C.property with h | h
  · change (glueLowMap rank (lowRow rank strictRank bottomRank 4).val).val C ∈ _
    rw [glueLowMap_left rank _ C h]
    exact h
  · change (glueLowMap rank (lowRow rank strictRank bottomRank 4).val).val C ∈ _
    rw [glueLowMap_right rank _ C h]
    change liftMap (lowFold rank strictRank bottomRank 4) ⟨C.val,h⟩ ∈ SB (highPoints rank)
    rw [lowFold_last]
    apply liftMap_lands
    intro p
    change rank (carrier (apexFace : ConeFace A)) ≠ 1
    rw [carrier_apex, bottomRank]
    decide

private theorem collapseLow_fence (bound : ℕ) (hb : ∀ p : ConeFace A, literalSize rank p ≤ bound) :
    BlockFence (blockIdentity (W0 rank) (SB (highPoints rank))) (collapseLow rank strictRank bottomRank) := by
  rw [← glueLow_first rank strictRank bottomRank]
  exact map_fence (glueLow rank) (fun _ _ h => .rel _ _ (glueLow_mono rank h))
    (lowRow_fence rank strictRank bottomRank bound hb)

private def collapsedIntoHigh : W0 rank →o SB (highPoints rank) :=
  ⟨fun C => ⟨(collapseLow rank strictRank bottomRank).val.val C,
      collapseLow_lands rank strictRank bottomRank C⟩, (collapseLow rank strictRank bottomRank).val.val.monotone⟩

include strictRank bottomRank in
/-- The singleton trim is a descending fence through a genuine graph parameter. -/
theorem mixedRegion_graph :
    ∃ pre : mixedRegion rank →o singletonRegion rank,
      (∀ C, (pre C).val ≤ C.val) ∧
      (∀ C p, p ∈ (pre C).val.finset ↔ p ∈ C.val.finset ∧ rank (carrier p) = 1) ∧
      (∀ ⦃C D E : singletonRegion rank⦄, C < D → D < E → False) := by
  exact ⟨trim rank, trim_le rank, fun _ _ => Finset.mem_filter,
    singletonRegion_height rank strictRank bottomRank⟩

include strictRank bottomRank in
/-- All chains of the complementary colour can reach the high carriers in the
ambient first subdivision, fixing the high-carrier chain subposet throughout. -/
theorem complementary_collapse (bound : ℕ) (hb : ∀ p : ConeFace A, literalSize rank p ≤ bound) :
    ∃ f : BlockRows (W0 rank) (SB (highPoints rank)),
      BlockFence (blockIdentity (W0 rank) (SB (highPoints rank))) f ∧
      ∀ C, f.val.val C ∈ SB (highPoints rank) :=
  ⟨collapseLow rank strictRank bottomRank, collapseLow_fence rank strictRank bottomRank bound hb,
    collapseLow_lands rank strictRank bottomRank⟩

private theorem highFacePoints_subset : highFaceRegion rank ⊆ highPoints rank := by
  intro p hp
  rcases Finset.mem_insert.mp (carrier_mem p) with he | he
  · change rank (carrier p) ≠ 1
    rw [he]
    exact hp.1
  · exact hp.2 _ he

private def precomposeHigh (f : BlockRows (SB (highPoints rank)) (SB (highFaceRegion rank))) :
    BlockRows (W0 rank) (SB (highFaceRegion rank)) :=
  ⟨⟨f.val.val.comp (collapsedIntoHigh rank strictRank bottomRank), by
    intro C hC
    have hQ : C.val ∈ SB (highPoints rank) := fun p hp => highFacePoints_subset rank (hC p hp)
    have he := (collapseLow rank strictRank bottomRank).val.property C hQ
    have he' : (collapsedIntoHigh rank strictRank bottomRank C).val = C.val := he
    exact (f.val.property _ (he'.symm ▸ hC)).trans he'⟩,
    by
      intro C p hp
      obtain ⟨q,hq,hpq⟩ := f.property (collapsedIntoHigh rank strictRank bottomRank C) p hp
      obtain ⟨t,ht,hqt⟩ := (collapseLow rank strictRank bottomRank).property C q hq
      exact ⟨t, ht, hpq.trans hqt⟩⟩

private def relaxFixed (f : BlockRows (W0 rank) (SB (highPoints rank))) :
    BlockRows (W0 rank) (SB (highFaceRegion rank)) :=
  ⟨⟨f.val.val, fun C hC => f.val.property C (fun p hp => highFacePoints_subset rank (hC p hp))⟩, f.property⟩

private def cutRow : BlockRows (SB (highPoints rank)) (SB (highFaceRegion rank)) :=
  pointLift (cut rank strictRank bottomRank) (cut_fixed rank strictRank bottomRank)
    (fun p => carrier_mono (cut_le rank strictRank bottomRank p))

private theorem cutFence (bound : ℕ) (hb : ∀ p : ConeFace A, literalSize rank p ≤ bound) :
    BlockFence (blockIdentity (SB (highPoints rank)) (SB (highFaceRegion rank)))
      (cutRow rank strictRank bottomRank) := by
  rw [← pointLift_identity]
  exact bounded_comparison rank strictRank (cut_le rank strictRank bottomRank)
    (cut_fixed rank strictRank bottomRank) (fun _ _ => rfl) (fun _ => le_rfl)
    bound (fun p => hb p.val)

include strictRank bottomRank in
/-- The prescribed colour partition removes every rank-one old support and
exterior label from the complementary colour. The entire fence lives in the
actual chain poset, preserves carriers, and fixes all chains in the residual. -/
theorem complementary_high_reduction (bound : ℕ) (hb : ∀ p : ConeFace A, literalSize rank p ≤ bound) :
    ∃ f : BlockRows (W0 rank) (SB (highFaceRegion rank)),
      BlockFence (blockIdentity (W0 rank) (SB (highFaceRegion rank))) f ∧
      ∀ C, f.val.val C ∈ SB (highFaceRegion rank) := by
  let F := precomposeHigh rank strictRank bottomRank (cutRow rank strictRank bottomRank)
  refine ⟨F, ?_, ?_⟩
  · have first := map_fence (relaxFixed rank) (fun _ _ h => .rel _ _ h)
      (collapseLow_fence rank strictRank bottomRank bound hb)
    have second : BlockFence
        (precomposeHigh rank strictRank bottomRank (blockIdentity (SB (highPoints rank)) (SB (highFaceRegion rank))))
        F := map_fence (precomposeHigh rank strictRank bottomRank)
      (fun f g (h : f.val.val ≤ g.val.val) => .rel _ _
        (fun C => h (collapsedIntoHigh rank strictRank bottomRank C)))
      (cutFence rank strictRank bottomRank bound hb)
    exact .trans _ _ _ first second
  · intro C
    exact liftMap_lands _ (cut_lands rank strictRank bottomRank) (collapsedIntoHigh rank strictRank bottomRank C)

include strictRank bottomRank in
/-- In the complementary colour every chain wholly supported on a singleton
block reaches the actual apex at any carrier-preserving high-label endpoint. -/
theorem high_endpoint_on_singleton_block
    (f : BlockRows (W0 rank) (SB (highFaceRegion rank)))
    (lands : ∀ C, f.val.val C ∈ SB (highFaceRegion rank))
    (C : W0 rank) (hC : C.val ∈ SB (lowPoints rank)) :
    f.val.val C = singletonChain (apexFace : ConeFace A) := by
  have onlyApex (p : ConeFace A) (hp : p ∈ (f.val.val C).finset) : p = apexFace := by
    obtain ⟨q, hq, hle⟩ := f.property C p hp
    have hr : rank (carrier p) ≤ 1 := (strictRank.monotone hle).trans (hC q hq)
    have hn : rank (carrier p) ≠ 1 := highFacePoints_subset rank (lands C p hp)
    exact carrier_eq_bot _ (rank_zero rank strictRank bottomRank (by omega))
  apply NonemptyFiniteChains.ext
  change (f.val.val C).finset = {apexFace}
  apply Finset.Subset.antisymm
  · intro p hp
    exact Finset.mem_singleton.mpr (onlyApex p hp)
  · obtain ⟨p, hp⟩ := (f.val.val C).nonempty
    exact Finset.singleton_subset_iff.mpr (onlyApex p hp ▸ hp)


def highAugBot : OrderBot (HighAug rank) :=
  Subtype.orderBot (show rank (⊥ : A) ≠ 1 from by rw [bottomRank]; decide)

/-- The high-face region is exactly the cone of the original augmentation with
its rank-one labels removed, with the same old support and exterior flag. -/
def highConeIso : letI := highAugBot rank bottomRank; ConeFace (HighAug rank) ≃o highFaceRegion rank := by
  letI := highAugBot rank bottomRank
  exact {
  toFun p := by
    let f : Finset A := (flag p).map (Function.Embedding.subtype _)
    refine ⟨⟨((old p).val, f), ?_, ?_, ?_⟩, (old p).property, ?_⟩
    · rcases p.property.1 with h | h
      · exact Or.inl (fun he => h (Subtype.ext he))
      · exact Or.inr h.map
    · intro a ha b hb hne
      obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
      exact p.property.2.1 ha' hb' (fun h => hne (congrArg Subtype.val h))
    · intro a ha
      obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
      exact p.property.2.2 _ ha'
    · intro a ha
      obtain ⟨a', _, rfl⟩ := Finset.mem_map.mp ha
      exact a'.property
  invFun p := by
    let f := (flag p.val).subtype (fun a => rank a ≠ 1)
    refine ⟨(⟨old p.val, p.property.1⟩, f), ?_, ?_, ?_⟩
    · rcases p.val.property.1 with h | h
      · exact Or.inl (fun he => h (congrArg Subtype.val he))
      · obtain ⟨a, ha⟩ := h
        exact Or.inr ⟨⟨a, p.property.2 a ha⟩, Finset.mem_subtype.mpr ha⟩
    · intro a ha b hb hne
      exact p.val.property.2.1 (Finset.mem_subtype.mp ha) (Finset.mem_subtype.mp hb)
        (fun he => hne (Subtype.ext he))
    · intro a ha
      exact p.val.property.2.2 _ (Finset.mem_subtype.mp ha)
  left_inv p := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    ext a
    change a ∈ ((flag p).map (Function.Embedding.subtype _)).subtype (fun a => rank a ≠ 1) ↔ a ∈ flag p
    rw [Finset.mem_subtype]
    constructor
    · intro ha
      obtain ⟨b, hb, he⟩ := Finset.mem_map.mp ha
      exact (Subtype.ext he : b = a) ▸ hb
    · intro ha
      exact Finset.mem_map.mpr ⟨a, ha, rfl⟩
  right_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext rfl ?_
    ext a
    constructor
    · intro ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
      exact Finset.mem_subtype.mp hb
    · intro ha
      exact Finset.mem_map.mpr ⟨⟨a, p.property.2 a ha⟩, Finset.mem_subtype.mpr ha, rfl⟩
  map_rel_iff' := by
    intro p q
    change ((old p).val ≤ (old q).val ∧
      (flag p).map (Function.Embedding.subtype _) ⊆ (flag q).map (Function.Embedding.subtype _)) ↔
      (old p ≤ old q ∧ flag p ⊆ flag q)
    rw [Finset.map_subset_map]
    rfl }

open private regionChains from D5.S3.Topology.StableCategory.InheritedDepthConeAttachment
open private chainsCongr from D5.S3.Topology.StableCategory.OrdinarySubdivisionTransfer

def highSubdivisionIso : letI := highAugBot rank bottomRank; S (ConeFace (HighAug rank)) ≃o SB (highFaceRegion rank) :=
  (chainsCongr (highConeIso rank bottomRank)).trans (regionChains _).symm

section Simplicial

open D5.S3.Geometry.FiniteRelativeSimplicialCollapse (AugmentedFace Fresh cone)
open RelativeDerivedContiguity (relativeDerived)
open BarycentricGraphDistance (Face)

variable {V : Type} [Fintype V] (J : PreAbstractSimplicialComplex V)

local instance augBot : OrderBot (AugFace J) :=
  Subtype.orderBot (show AugmentedFace J (∅ : Finset V) from Or.inl rfl)

def augRank (a : AugFace J) : ℕ := a.val.card

private theorem augRank_mono : StrictMono (augRank J) := fun _ _ h => Finset.card_lt_card h

private theorem augRank_bot : augRank J ⊥ = 0 := rfl

private theorem augSize_bound (p : ConeFace (AugFace J)) :
    literalSize (augRank J) p ≤ Fintype.card V + Fintype.card (Finset V) := by
  have h₁ := Finset.card_le_univ (old p).val
  have h₂ := Finset.card_le_card_of_injOn (fun a : AugFace J => a.val)
    (show Set.MapsTo (fun a : AugFace J => a.val) (flag p : Set (AugFace J)) (Finset.univ : Finset (Finset V))
      from fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Subtype.ext h)
  simpa [literalSize, augRank] using Nat.add_le_add h₁ h₂

/-- First ordinary subdivision of the literal relative derived cone. The
mixed chains factor through a height-two parameter by deleting everything
except singleton-carrier points; the other chains fence to the high cone. -/
theorem relativeCone_depth_one_redistribution :
    let rank := augRank J
    (mixedRegion rank)ᶜ = W0 rank ∧
    (∃ pre : mixedRegion rank →o singletonRegion rank,
      (∀ C, (pre C).val ≤ C.val) ∧
      (∀ C p, p ∈ (pre C).val.finset ↔ p ∈ C.val.finset ∧ rank (carrier p) = 1) ∧
      (∀ ⦃C D E : singletonRegion rank⦄, C < D → D < E → False)) ∧
    (∃ f : BlockRows (W0 rank) (SB (highFaceRegion rank)),
      BlockFence (blockIdentity (W0 rank) (SB (highFaceRegion rank))) f ∧
      (∀ C, f.val.val C ∈ SB (highFaceRegion rank)) ∧
      (∀ C : W0 rank, C.val ∈ SB (lowPoints rank) →
        f.val.val C = singletonChain (apexFace : ConeFace (AugFace J)))) := by
  obtain ⟨f, hf, lands⟩ := complementary_high_reduction _ (augRank_mono J)
    (augRank_bot J) _ (augSize_bound J)
  exact ⟨complement_eq _, mixedRegion_graph _ (augRank_mono J) (augRank_bot J),
    f, hf, lands, high_endpoint_on_singleton_block _ (augRank_mono J) (augRank_bot J) f lands⟩

open BarycentricBaseRigidity (sd)
open D5.S3.Geometry.FiniteSimplicialJoin (Space)
open ConnectedCategoryGraft (HasCategoricalCover)
open OrdinarySubdivisionTransfer (finiteSpaceSubdivision)
open MarkedNerveGraphAbsorption (hasCategoricalCover_of_height_two_factors)
open D5.S3.Topology.RelativeSubdivision.RelativeDerivedRealization (contractibleSpace_relativeCone)
open private subdivisionFace from D5.S3.Topology.StableCategory.OrdinarySubdivisionTransfer
open private transportContractibility from
  D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeFacePartition

/-- The chart on the actual ordinary subdivision of the relative derived cone. -/
def relativeConeSubdivisionIso {o : V} (fresh : Fresh o J) :
    Face (sd (relativeDerived (cone o J) J)) ≃o S (ConeFace (AugFace J)) :=
  (subdivisionFace _).trans (chainsCongr (coneFaceIso fresh))

/-- A graph-factor fence on the residual high cone suffices for a stable
categorical two-cover of the actual first subdivision. -/
theorem two_cover_of_high_residual {o : V} (fresh : Fresh o J)
    {R : Type} [Finite R] [PartialOrder R]
    (pre : SB (highFaceRegion (augRank J)) →o R)
    (post : R →o S (ConeFace (AugFace J)))
    (fence : EqvGen (· ≤ ·) (inclusion (SB (highFaceRegion (augRank J)))) (post.comp pre))
    (height : ∀ ⦃a b c : R⦄, a < b → b < c → False) :
    let K := sd (relativeDerived (cone o J) J)
    ∃ depth : ℕ, @HasCategoricalCover (finiteSpaceSubdivision (Face K) (depth + 2)).1
      (finiteSpaceSubdivision (Face K) (depth + 2)).2 2 := by
  let K := sd (relativeDerived (cone o J) J)
  let e := relativeConeSubdivisionIso J fresh
  let r := augRank J
  let colour : Face K → Bool := fun x => decide (e x ∈ mixedRegion r)
  let intoMixed : {x : Face K // colour x = true} →o mixedRegion r :=
    ⟨fun x => ⟨e x.val, of_decide_eq_true x.property⟩, fun _ _ h => e.monotone h⟩
  let intoOther : {x : Face K // (!colour x) = true} →o W0 r :=
    ⟨fun x => ⟨e x.val, by
      apply (congrArg (fun U => e x.val ∈ U) (complement_eq r)).mp
      intro hx
      have hc : colour x.val = true := decide_eq_true hx
      simpa only [hc, Bool.not_true, Bool.false_eq_true] using x.property⟩,
      fun _ _ h => e.monotone h⟩
  let back : S (ConeFace (AugFace J)) →o Face K := ⟨e.symm, e.symm.monotone⟩
  obtain ⟨_, _, f, hf, lands, _⟩ := relativeCone_depth_one_redistribution J
  let residual : W0 r →o SB (highFaceRegion r) :=
    ⟨fun C => ⟨f.val.val C, lands C⟩, f.val.val.monotone⟩
  let Q := singletonRegion r
  let qpre : {x : Face K // colour x = true} →o Q := (trim r).comp intoMixed
  let qpost : Q →o Face K := back.comp (inclusion Q)
  let rpre : {x : Face K // (!colour x) = true} →o R := pre.comp (residual.comp intoOther)
  let rpost : R →o Face K := back.comp post
  have qfence : EqvGen (· ≤ ·) (inclusion {x : Face K | colour x = true}) (qpost.comp qpre) := by
    apply EqvGen.symm
    apply EqvGen.rel
    intro x
    apply e.le_iff_le.mp
    change e (e.symm ((trim r (intoMixed x)).val)) ≤ e x.val
    rw [e.apply_symm_apply]
    exact trim_le r (intoMixed x)
  have first : EqvGen (· ≤ ·) (inclusion (W0 r)) f.val.val :=
    map_fence (fun g : BlockRows (W0 r) (SB (highFaceRegion r)) => g.val.val)
      (fun g k (h : g.val.val ≤ k.val.val) => .rel _ _ h) hf
  have second : EqvGen (· ≤ ·) f.val.val (post.comp (pre.comp residual)) :=
    map_fence (fun g : SB (highFaceRegion r) →o S (ConeFace (AugFace J)) => g.comp residual)
      (fun g k (h : g ≤ k) => .rel _ _ (fun C => OrderHom.le_def.mp h (residual C))) fence
  have rfence : EqvGen (· ≤ ·) (inclusion {x : Face K | (!colour x) = true}) (rpost.comp rpre) := by
    let T := fun g : W0 r →o S (ConeFace (AugFace J)) => back.comp (g.comp intoOther)
    have hfirst : T (inclusion (W0 r)) = inclusion {x : Face K | (!colour x) = true} := by
      apply OrderHom.ext
      funext x
      exact e.symm_apply_apply x.val
    have hlast : T (post.comp (pre.comp residual)) = rpost.comp rpre := rfl
    have h : EqvGen (· ≤ ·) (T (inclusion (W0 r))) (T (post.comp (pre.comp residual))) :=
      map_fence T (fun g k (h : g ≤ k) => .rel _ _
        (fun x => e.symm.monotone (OrderHom.le_def.mp h (intoOther x))))
        (.trans _ _ _ first second)
    rwa [hfirst, hlast] at h
  letI : Finite (ConeFace (AugFace J)) := Finite.of_injective Subtype.val Subtype.val_injective
  letI : Finite (S (ConeFace (AugFace J))) :=
    Finite.of_injective NonemptyFiniteChains.finset (fun _ _ h => NonemptyFiniteChains.ext h)
  letI : Finite Q := inferInstance
  letI : Fintype (V ⊕ RelativeDerivedContiguity.OutsideFace (cone o J) J) := Fintype.ofFinite _
  letI : ContractibleSpace (Space (relativeDerived (cone o J) J)) :=
    transportContractibility _ _ _ (contractibleSpace_relativeCone o J)
  have hK : ContractibleSpace (Space K) :=
    (BarycentricRealization.realizationHomeomorph _).contractibleSpace
  letI : ContractibleSpace (@Space _ (Classical.decEq _) K) :=
    transportContractibility K _ _ hK
  exact hasCategoricalCover_of_height_two_factors K colour qpre qpost rpre rpost qfence rfence
    (singletonRegion_height r (augRank_mono J) (augRank_bot J)) height


end Simplicial

end D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeSingletonRedistribution
