/- GID: D5/S3/Combinatorics/Graph/CutVertexChains/Gadgets
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: End gadgets, path extensions and their counts. -/

import D5.S3.Combinatorics.Graph.CutVertexChains.AttachmentCounts
import D5.S3.Combinatorics.Graph.Brooks.General
import D5.S3.Combinatorics.Graph.UnicyclicMinimization.CycleCount

/-! # End gadgets, path extensions and their counts -/

namespace D5.S3.Combinatorics.Graph.CutVertexChains

open Finset SimpleGraph
open UnicyclicMinimization

universe u

namespace Implementation

private theorem connected_cycle_compl {m : ℕ} {S : Set (Fin (m + 3))}
    (hS : ((cycleGraph (m + 3)).induce S).Connected) (hproper : S ≠ Set.univ) :
    ((cycleGraph (m + 3)).induce Sᶜ).Connected := by
  classical
  let e : Finset (Fin (m + 3)) ≃ Set (Fin (m + 3)) := Fintype.finsetEquivSet
  let s := e.symm S
  have hs : (s : Set (Fin (m + 3))) = S := by
    change e s = S
    exact e.apply_symm_apply S
  have hm : s ∈ Score.cyclicSupports m := by
    rw [← Score.connectedSupports_eq_cyclicSupports, Score.mem_connectedSupports, hs]
    exact hS
  rw [Score.cyclicSupports, Finset.mem_insert] at hm
  rcases hm with hm | hm
  · exact (hproper (by rw [← hs, hm]; exact coe_univ)).elim
  · obtain ⟨⟨a, b⟩, _, he⟩ := Finset.mem_image.mp hm
    have hb := b.isLt
    let length : Fin (m + 3) := ⟨b.val + 1, by omega⟩
    let newLast : Fin (m + 2) := ⟨m + 1 - b.val, by omega⟩
    have heq : (Score.cyclicInterval (length + a) newLast : Set (Fin (m + 3))) = Sᶜ := by
      rw [← hs, ← he]
      ext v
      simp only [Finset.mem_coe, Set.mem_compl_iff, Score.mem_cyclicInterval]
      rw [add_comm length a, ← sub_sub]
      have hz := (v - a).isLt
      by_cases hle : length ≤ v - a
      · have hlev : b.val + 1 ≤ (v - a).val := hle
        rw [Fin.coe_sub_iff_le.mpr hle]
        change (v - a).val - (b.val + 1) ≤ m + 1 - b.val ↔ _
        omega
      · have hlt : (v - a).val < b.val + 1 := lt_of_not_ge hle
        have hsum : m + 3 - length.val + (v - a).val < m + 3 := by
          change m + 3 - (b.val + 1) + (v - a).val < m + 3
          omega
        rw [Fin.val_sub, Nat.mod_eq_of_lt hsum]
        change m + 3 - (b.val + 1) + (v - a).val ≤ m + 1 - b.val ↔ _
        omega
    rw [← heq, ← Score.mem_connectedSupports, Score.connectedSupports_eq_cyclicSupports]
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(length + a, newLast), mem_univ _, rfl⟩)

private theorem count_cycle_hasArmCounts (m : ℕ) :
    HasArmCounts (cycleGraph (m + 4)) 0 0 (m + 3) := by
  let G := cycleGraph (m + 4)
  let r : Fin (m + 4) := 0
  let Strict := ConnectedSets G (fun S => r ∈ S ∧ S ≠ Set.univ)
  let Avoid := ConnectedSets G (fun S => r ∉ S)
  have e : Strict ≃ Avoid :=
    { toFun := fun S => ⟨S.valᶜ, connected_cycle_compl S.property.1 S.property.2.2,
        by simpa only [Set.mem_compl_iff, not_not] using S.property.2.1⟩
      invFun := fun S => ⟨S.valᶜ,
        connected_cycle_compl S.property.1 (fun he => S.property.2 (he ▸ Set.mem_univ r)), by
          refine ⟨S.property.2, fun he => ?_⟩
          obtain ⟨v, hv⟩ := Set.nonempty_coe_sort.mp S.property.1.nonempty
          have hv' : v ∈ S.valᶜ := by rw [he]; trivial
          exact hv' hv⟩
      left_inv := fun S => Subtype.ext (compl_compl S.val)
      right_inv := fun S => Subtype.ext (compl_compl S.val) }
  have hequal : connectedSetsCard G (fun S => r ∈ S ∧ S ≠ Set.univ) =
      connectedSetsCard G (fun S => r ∉ S) := Nat.card_congr e
  have hwhole : connectedSetsCard G (fun S => r ∈ S ∧ ¬ S ≠ Set.univ) = 1 := by
    have : Nonempty (ConnectedSets G (fun S => r ∈ S ∧ ¬ S ≠ Set.univ)) :=
      ⟨⟨Set.univ, G.induceUnivIso.connected_iff.mpr connected_cycleGraph_add_one, by simp⟩⟩
    have : Subsingleton (ConnectedSets G (fun S => r ∈ S ∧ ¬ S ≠ Set.univ)) :=
      ⟨fun S T => Subtype.ext ((not_not.mp S.property.2.2).trans
        (not_not.mp T.property.2.2).symm)⟩
    exact Nat.card_unique
  have hpartition := connectedSetsCard_partition G (fun S => r ∈ S) (fun S => S ≠ Set.univ)
  rw [hequal, hwhole, ← rootedCount] at hpartition
  have htotal : connectedSetCount G = (m + 4) * (m + 3) + 1 :=
    Score.connectedSetCount_cycle (m + 1)
  rw [connectedSetCount_split G r] at htotal
  have hpartitionQ := congrArg (fun x : ℕ => (x : ℚ)) hpartition
  have htotalQ := congrArg (fun x : ℕ => (x : ℚ)) htotal
  push_cast at hpartitionQ htotalQ
  constructor
  · change (rootedCount G r : ℚ) = _
    simp only [armRooted, Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_ofNat, triangular]
    linarith only [hpartitionQ, htotalQ]
  · change (connectedSetsCard G (fun S => r ∉ S) : ℚ) = _
    have hpen : penalty (m + 3) = 0 := by simp [penalty, show m + 3 ≠ 2 by omega]
    simp only [armAvoiding, hpen, Nat.cast_zero, zero_add, one_mul, sub_zero,
      Nat.cast_add, Nat.cast_ofNat, triangular, zero_mul, zero_div]
    linarith only [hpartitionQ, htotalQ]

def edge : SimpleGraph (Option PUnit.{1}) :=
  Score.addLeaf (⊥ : SimpleGraph PUnit.{1}) PUnit.unit

def forkGlue : OnePoint (Option PUnit.{1}) (Option PUnit.{1}) (Option Bool) where
  left := ⟨Option.map (fun _ => false), by rintro (_ | ⟨⟩) (_ | ⟨⟩) <;> simp⟩
  right := ⟨Option.map (fun _ => true), by rintro (_ | ⟨⟩) (_ | ⟨⟩) <;> simp⟩
  a := none
  b := none
  identify := by
    intro x y
    change Option.map (fun _ => false) x = Option.map (fun _ => true) y ↔
      x = none ∧ y = none
    cases x <;> cases y <;> simp
  cover := by
    rintro (_ | _ | _)
    · exact Or.inl ⟨none, rfl⟩
    · exact Or.inl ⟨some PUnit.unit, rfl⟩
    · exact Or.inr ⟨some PUnit.unit, rfl⟩

private theorem count_singleton_hasArmCounts :
    HasArmCounts (⊥ : SimpleGraph PUnit.{1}) PUnit.unit 0 0 := by
  have hsingle : ((⊥ : SimpleGraph PUnit.{1}).induce (Set.univ : Set PUnit.{1})).Connected := by
    apply (connected_iff_exists_forall_reachable (G := _)).mpr
    refine ⟨⟨PUnit.unit, trivial⟩, fun v => ?_⟩
    have : v = ⟨PUnit.unit, trivial⟩ := Subsingleton.elim _ _
    rw [this]
  have h₁ : rootedCount (⊥ : SimpleGraph PUnit.{1}) PUnit.unit = 1 := by
    let K := ConnectedSets (⊥ : SimpleGraph PUnit.{1}) (fun S => PUnit.unit ∈ S)
    have : Nonempty K := ⟨⟨Set.univ, hsingle, trivial⟩⟩
    have : Subsingleton K := ⟨fun x y => Subtype.ext (by
      ext v
      cases v
      exact ⟨fun _ => y.property.2, fun _ => x.property.2⟩)⟩
    exact Nat.card_unique
  have h₂ : connectedSetsCard (⊥ : SimpleGraph PUnit.{1}) (fun S => PUnit.unit ∉ S) = 0 := by
    let K := ConnectedSets (⊥ : SimpleGraph PUnit.{1}) (fun S => PUnit.unit ∉ S)
    have : IsEmpty K := ⟨fun S => by
      obtain ⟨⟨⟨⟩, h⟩⟩ := S.property.1.nonempty
      exact S.property.2 h⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)
  exact ⟨by rw [h₁]; norm_num [armRooted, triangular],
    by rw [h₂]; norm_num [armAvoiding, triangular, penalty]⟩

private theorem count_edge_hasArmCounts : HasArmCounts edge none 0 1 := by
  have h := extendPath_hasArmCounts count_singleton_hasArmCounts 1
  change HasArmCounts edge none 1 0 at h
  exact ⟨by simpa [armRooted, triangular] using h.rooted,
    by simpa [armAvoiding, triangular, penalty] using h.avoiding⟩

private theorem count_fork_hasArmCounts : HasArmCounts (forkGlue.graph edge edge) none 0 2 := by
  have hcount := forkGlue.connectedSetCount_graph edge edge
  have hroot := forkGlue.rootedCount_root edge edge
  have hpartition := connectedSetCount_split (forkGlue.graph edge edge) none
  change rootedCount (forkGlue.graph edge edge) none = rootedCount edge none * rootedCount edge none
    at hroot
  have hrootEdge : rootedCount edge none = 2 := by
    have h := count_edge_hasArmCounts.rooted
    norm_num [armRooted, triangular] at h
    exact_mod_cast h
  have havoidingEdge : connectedSetsCard edge (fun S => none ∉ S) = 1 := by
    exact_mod_cast (show (connectedSetsCard edge (fun S => none ∉ S) : ℚ) = 1 by
      simpa [armAvoiding, triangular, penalty] using count_edge_hasArmCounts.avoiding)
  change connectedSetCount (forkGlue.graph edge edge) =
    rootedCount edge none * rootedCount edge none +
      connectedSetsCard edge (fun S => none ∉ S) +
      connectedSetsCard edge (fun S => none ∉ S) at hcount
  rw [hrootEdge] at hroot
  rw [hrootEdge, havoidingEdge] at hcount
  have havoiding : connectedSetsCard (forkGlue.graph edge edge) (fun S => none ∉ S) = 2 := by
    omega
  exact ⟨by rw [hroot]; norm_num [armRooted, triangular],
    by rw [havoiding]; norm_num [armAvoiding, triangular, penalty]⟩

def GadgetVertex : ℕ → Type
  | 0 => PUnit.{1}
  | 1 => Option PUnit.{1}
  | 2 => Option Bool
  | n + 3 => Fin (n + 4)

private instance gadgetVertexFinite (p : ℕ) : Finite (GadgetVertex p) := by
  obtain _ | _ | _ | p := p <;> unfold GadgetVertex <;> infer_instance

def gadget : (p : ℕ) → SimpleGraph (GadgetVertex p)
  | 0 => ⊥
  | 1 => edge
  | 2 => forkGlue.graph edge edge
  | n + 3 => cycleGraph (n + 4)

def gadgetRoot : (p : ℕ) → GadgetVertex p
  | 0 => PUnit.unit
  | 1 => none
  | 2 => none
  | n + 3 => (0 : Fin (n + 4))

theorem gadget_hasArmCounts : ∀ p, HasArmCounts (gadget p) (gadgetRoot p) 0 p
  | 0 => count_singleton_hasArmCounts
  | 1 => count_edge_hasArmCounts
  | 2 => count_fork_hasArmCounts
  | n + 3 => count_cycle_hasArmCounts n

theorem gadget_bundle_score (R : ℚ) (m : ℕ) :
    bundleScore R (gadgetParts m) = armAvoiding 0 m + R * armRooted 0 m := by
  by_cases h2 : m = 2
  · subst m
    norm_num [gadgetParts, bundleScore, armAvoiding, armRooted, penalty, triangular]
  · simp [gadgetParts, h2, bundleScore, armAvoiding, armRooted, penalty, triangular]

theorem gadget_path_hasArmCounts (p l : ℕ) :
    HasArmCounts (Score.extendPath (gadget p) (gadgetRoot p) l) (Score.tip (gadgetRoot p) l) l p :=
  extendPath_hasArmCounts (gadget_hasArmCounts p) l

abbrev GadgetPathVertex (p l : ℕ) := Score.Layer (GadgetVertex p) l

private instance gadgetPathFinite (p l : ℕ) : Finite (GadgetPathVertex p l) := by
  let := Fintype.ofFinite (GadgetVertex p)
  exact Finite.of_fintype (Score.Layer (GadgetVertex p) l)

def gadgetPath (p l : ℕ) : SimpleGraph (GadgetPathVertex p l) :=
  Score.extendPath (gadget p) (gadgetRoot p) l

def gadgetPathRoot (p l : ℕ) : GadgetPathVertex p l :=
  Score.tip (gadgetRoot p) l

theorem gadgetPath_card (p l : ℕ) : Nat.card (GadgetPathVertex p l) = p + l + 1 := by
  let := Fintype.ofFinite (GadgetVertex p)
  have hc : Nat.card (GadgetVertex p) = p + 1 := by
    obtain _ | _ | _ | p := p
    · change Nat.card PUnit.{1} = 1
      exact Nat.card_unique
    · change Nat.card (Option PUnit.{1}) = 2
      simp [Nat.card_eq_fintype_card]
    · change Nat.card (Option Bool) = 3
      simp [Nat.card_eq_fintype_card]
    · change Nat.card (Fin (p + 4)) = p + 1 + 1 + 1 + 1
      simp [Nat.add_assoc]
  rw [Nat.card_eq_fintype_card, Score.card_layer, ← Nat.card_eq_fintype_card, hc]
  omega

theorem onePoint_card {A B X : Type*} [Finite A] [Finite B] (p : OnePoint A B X) :
    Nat.card X + 1 = Nat.card A + Nat.card B := by
  classical
  let e : A ⊕ (({p.b}ᶜ : Set B) : Type _) → X :=
    Sum.elim p.left (fun b => p.right b.val)
  have hi : Function.Injective e := by
    intro x y h
    cases x with
    | inl a =>
      cases y with
      | inl a' => exact congrArg Sum.inl (p.left.injective h)
      | inr b => exact False.elim (b.property ((p.identify a b.val).mp h).2)
    | inr b =>
      cases y with
      | inl a => exact False.elim (b.property ((p.identify a b.val).mp h.symm).2)
      | inr b' => exact congrArg Sum.inr (Subtype.ext (p.right.injective h))
  have hs : Function.Surjective e := by
    intro x
    rcases p.cover x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨Sum.inl a, rfl⟩
    · by_cases hb : b = p.b
      · subst b
        exact ⟨Sum.inl p.a, p.root_eq⟩
      · exact ⟨Sum.inr ⟨b, hb⟩, rfl⟩
  have h := Nat.card_congr (Equiv.ofBijective e ⟨hi, hs⟩)
  rw [Nat.card_sum, Nat.card_coe_set_eq] at h
  have hcomp := Set.ncard_compl_add_ncard ({p.b} : Set B)
  rw [Set.ncard_singleton] at hcomp
  omega

abbrev CutAway {V : Type*} (G : SimpleGraph V) (r : V) :=
  {v : V // Score.IsCut G v ∧ v ≠ r}

private theorem card_cut_or_root {V : Type*} [Finite V] (G : SimpleGraph V) (r : V) :
    Nat.card {v // Score.IsCut G v ∨ v = r} = Nat.card (CutAway G r) + 1 := by
  classical
  let f : CutAway G r ⊕ PUnit.{1} → {v // Score.IsCut G v ∨ v = r}
    | Sum.inl v => ⟨v.val, Or.inl v.property.1⟩
    | Sum.inr _ => ⟨r, Or.inr rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have hv := congrArg Subtype.val h
      rcases x with x | ⟨⟩ <;> rcases y with y | ⟨⟩
      · exact congrArg Sum.inl (Subtype.ext hv)
      · exact False.elim (x.property.2 hv)
      · exact False.elim (y.property.2 hv.symm)
      · rfl
    · intro x
      by_cases hr : x.val = r
      · exact ⟨Sum.inr PUnit.unit, Subtype.ext hr.symm⟩
      · exact ⟨Sum.inl ⟨x.val, x.property.resolve_right hr, hr⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sum, Nat.card_unique (α := PUnit.{1})]

theorem cutCount_eq_away_add_one {V : Type*} [Finite V] (G : SimpleGraph V) (r : V)
    (hr : Score.IsCut G r) : cutCount G = Nat.card (CutAway G r) + 1 := by
  rw [← card_cut_or_root G r]
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (Equiv.refl _)
  intro v
  change Score.IsCut G v ↔ Score.IsCut G v ∨ v = r
  exact ⟨Or.inl, fun hv => hv.elim id fun he => he ▸ hr⟩

theorem onePoint_cutAway {A B X : Type*} [Finite A] [Finite B]
    [Nontrivial A] [Nontrivial B]
    (p : OnePoint A B X) {G : SimpleGraph A} {H : SimpleGraph B}
    (hG : G.Connected) (hH : H.Connected) :
    Nat.card (CutAway (p.graph G H) (p.left p.a)) =
      Nat.card (CutAway G p.a) + Nat.card (CutAway H p.b) := by
  have leftCut (a : A) (ha : a ≠ p.a) :
      Score.IsCut (p.graph G H) (p.left a) ↔ Score.IsCut G a := by
    simpa only [Score.IsCut, ha, or_false] using p.cut_left_iff G H hH a
  have rightCut (b : B) (hb : b ≠ p.b) :
      Score.IsCut (p.graph G H) (p.right b) ↔ Score.IsCut H b := by
    have h := p.swap.cut_left_iff H G hG b
    rw [p.swap_graph] at h
    simpa only [Score.IsCut, OnePoint.swap, hb, or_false] using h
  let f : CutAway G p.a ⊕ CutAway H p.b → CutAway (p.graph G H) (p.left p.a)
    | Sum.inl a => ⟨p.left a.val, (leftCut a.val a.property.2).mpr a.property.1,
        fun he => a.property.2 (p.left.injective he)⟩
    | Sum.inr b => ⟨p.right b.val, (rightCut b.val b.property.2).mpr b.property.1,
        fun he => b.property.2 ((p.identify p.a b.val).mp he.symm).2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have hh := congrArg Subtype.val h
      rcases x with x | x <;> rcases y with y | y
      · exact congrArg Sum.inl (Subtype.ext (p.left.injective hh))
      · exact False.elim (y.property.2 ((p.identify x.val y.val).mp hh).2)
      · exact False.elim (x.property.2 ((p.identify y.val x.val).mp hh.symm).2)
      · exact congrArg Sum.inr (Subtype.ext (p.right.injective hh))
    · rintro ⟨x, hx, hne⟩
      rcases p.cover x with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · have ha : a ≠ p.a := fun h => hne (congrArg p.left h)
        exact ⟨Sum.inl ⟨a, (leftCut a ha).mp hx, ha⟩, rfl⟩
      · have hb : b ≠ p.b := fun h => hne ((congrArg p.right h).trans p.root_eq.symm)
        exact ⟨Sum.inr ⟨b, (rightCut b hb).mp hx, hb⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sum]

theorem gadgetPath_nontrivial {p : ℕ} (hp : 1 ≤ p) (l : ℕ) :
    Nontrivial (GadgetPathVertex p l) := by
  classical
  let := Fintype.ofFinite (GadgetPathVertex p l)
  apply Fintype.one_lt_card_iff_nontrivial.mp
  rw [← Nat.card_eq_fintype_card, gadgetPath_card]
  omega

private theorem singleton_connected {V : Type*} [Subsingleton V] (G : SimpleGraph V) (r : V) :
    G.Connected := by
  apply (connected_iff_exists_forall_reachable (G := _)).mpr
  exact ⟨r, fun v => (Subsingleton.elim r v) ▸ Reachable.rfl⟩

private theorem edge_connected : edge.Connected :=
  Score.addLeaf_connected _ _ (singleton_connected _ PUnit.unit)

private theorem edge_not_cut (v : Option PUnit.{1}) : ¬ Score.IsCut edge v := by
  cases v with
  | none => exact Score.addLeaf_isCut_none _ _ (singleton_connected _ PUnit.unit)
  | some v =>
    cases v
    apply not_not_intro
    apply (connected_iff_exists_forall_reachable (G := _)).mpr
    refine ⟨⟨none, by simp⟩, ?_⟩
    rintro ⟨_ | ⟨⟩, h⟩
    · exact Reachable.rfl
    · exact (h rfl).elim

theorem gadget_connected : ∀ p, (gadget p).Connected
  | 0 => show (⊥ : SimpleGraph PUnit.{1}).Connected from singleton_connected _ PUnit.unit
  | 1 => edge_connected
  | 2 => forkGlue.connected edge edge edge_connected edge_connected
  | _ + 3 => connected_cycleGraph_add_one

private theorem gadget_not_cut_away (p : ℕ) (v : GadgetVertex p) (hv : v ≠ gadgetRoot p) :
    ¬ Score.IsCut (gadget p) v := by
  obtain _ | _ | _ | p := p
  · change PUnit.{1} at v
    cases v
    exact (hv rfl).elim
  · exact edge_not_cut v
  · change Option Bool at v
    match v with
    | none => exact (hv rfl).elim
    | some false =>
      have h := forkGlue.cut_left_iff edge edge edge_connected (some PUnit.unit)
      exact fun hc => (h.mp hc).elim (edge_not_cut _) (by simp [forkGlue])
    | some true =>
      have h := forkGlue.swap.cut_left_iff edge edge edge_connected (some PUnit.unit)
      rw [forkGlue.swap_graph] at h
      exact fun hc => (h.mp hc).elim (edge_not_cut _) (by simp [OnePoint.swap, forkGlue])
  · exact Score.cycle_not_cut (p + 1) v

theorem gadgetPath_cutAway {p : ℕ} (hp : 1 ≤ p) (l : ℕ) :
    Nat.card (CutAway (gadgetPath p l) (gadgetPathRoot p l)) = l := by
  induction l with
  | zero =>
    have : IsEmpty (CutAway (gadgetPath p 0) (gadgetPathRoot p 0)) :=
      ⟨fun ⟨v, hc, hv⟩ => gadget_not_cut_away p v hv hc⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)
  | succ l ih =>
    have : Nontrivial (GadgetPathVertex p l) := gadgetPath_nontrivial hp l
    let f : {v : GadgetPathVertex p l //
        Score.IsCut (gadgetPath p l) v ∨ v = gadgetPathRoot p l} →
        CutAway (gadgetPath p (l + 1)) (gadgetPathRoot p (l + 1)) :=
      fun v => ⟨some v.val, (Score.addLeaf_isCut_some (gadgetPath p l)
        (gadgetPathRoot p l) v.val).mpr v.property, by simp [gadgetPathRoot, Score.tip]⟩
    have hf : Function.Bijective f := by
      constructor
      · intro x y h
        exact Subtype.ext (Option.some.inj (congrArg Subtype.val h))
      · rintro ⟨_ | v, hcut, hne⟩
        · exact (hne rfl).elim
        · exact ⟨⟨v, (Score.addLeaf_isCut_some (gadgetPath p l)
            (gadgetPathRoot p l) v).mp hcut⟩, rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hf), card_cut_or_root, ih]

/-- The chain arm formed by merging two arms, or moving a gadget at the seam,
preserves order and cut count and has fewer connected sets after gluing. -/
theorem replace_gadget_paths_at_cut
    {W X Y X' : Type*} [Finite W] [Finite X] [Finite Y] [Finite X'] [Nontrivial W]
    (outside : SimpleGraph W) (hOutside : outside.Connected) {u v p q : ℕ}
    (inner : OnePoint W (GadgetPathVertex p u) Y)
    (old : OnePoint Y (GadgetPathVertex q v) X)
    (new : OnePoint W (GadgetPathVertex (p + q) (u + v)) X')
    (hOld : old.a = inner.left inner.a) (hNew : new.a = inner.a)
    (hFirst : inner.b = gadgetPathRoot p u) (hSecond : old.b = gadgetPathRoot q v)
    (hReplacement : new.b = gadgetPathRoot (p + q) (u + v))
    (hu : 1 ≤ u) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hR : 3 ≤ (rootedCount outside inner.a : ℚ))
    (hRp : triangular (p : ℚ) ≤ (rootedCount outside inner.a : ℚ) - 1)
    (hRq : v ≠ 0 → triangular (q : ℚ) ≤ (rootedCount outside inner.a : ℚ) - 1) :
    Nat.card X' = Nat.card X ∧
      cutCount (new.graph outside (gadgetPath (p + q) (u + v))) =
        cutCount (old.graph (inner.graph outside (gadgetPath p u)) (gadgetPath q v)) ∧
      connectedSetCount (new.graph outside (gadgetPath (p + q) (u + v))) <
        connectedSetCount (old.graph (inner.graph outside (gadgetPath p u)) (gadgetPath q v)) := by
  constructor
  · have h₁ := onePoint_card inner
    have h₂ := onePoint_card old
    have h₃ := onePoint_card new
    simp only [gadgetPath_card] at h₁ h₂ h₃
    omega
  · refine And.intro ?_ ?_
    · have : Nontrivial (GadgetPathVertex p u) := gadgetPath_nontrivial hp u
      have : Nontrivial (GadgetPathVertex q v) := gadgetPath_nontrivial hq v
      have : Nontrivial (GadgetPathVertex (p + q) (u + v)) :=
        gadgetPath_nontrivial (by omega) (u + v)
      have : Nontrivial Y := inner.left.injective.nontrivial
      have hFirstC : (gadgetPath p u).Connected :=
        Score.extendPath_connected (gadget_connected p) _ _
      have hSecondC : (gadgetPath q v).Connected :=
        Score.extendPath_connected (gadget_connected q) _ _
      have hNewC : (gadgetPath (p + q) (u + v)).Connected :=
        Score.extendPath_connected (gadget_connected (p + q)) _ _
      rw [cutCount_eq_away_add_one _ _ (new.not_connected_delete_root _ _),
        cutCount_eq_away_add_one _ _ (old.not_connected_delete_root _ _),
        onePoint_cutAway new hOutside hNewC,
        onePoint_cutAway old (inner.connected _ _ hOutside hFirstC) hSecondC,
        hOld, onePoint_cutAway inner hOutside hFirstC, hNew, hFirst, hSecond, hReplacement,
        gadgetPath_cutAway hp, gadgetPath_cutAway hq, gadgetPath_cutAway (by omega : 1 ≤ p + q)]
      omega
    · exact cut_replacement_count outside (gadgetPath p u) (gadgetPath q v)
        (gadgetPath (p + q) (u + v)) inner old new hOld hNew hu hp hq
        (hFirst.symm ▸ gadget_path_hasArmCounts p u)
        (hSecond.symm ▸ gadget_path_hasArmCounts q v)
        (hReplacement.symm ▸ gadget_path_hasArmCounts (p + q) (u + v)) hR hRp hRq

noncomputable def joinAt {A B : Type*} (a : A) (b : B) :
    OnePoint A B (A ⊕ {v : B // v ≠ b}) := by
  classical
  let f (v : B) : A ⊕ {v : B // v ≠ b} :=
    if h : v = b then Sum.inl a else Sum.inr ⟨v, h⟩
  refine ⟨⟨Sum.inl, Sum.inl_injective⟩, ⟨f, ?_⟩, a, b, ?_, ?_⟩
  · intro x y h
    by_cases hx : x = b
    · by_cases hy : y = b
      · exact hx.trans hy.symm
      · exact False.elim (by simpa [f, hx, hy] using h)
    · by_cases hy : y = b
      · exact False.elim (by simpa [f, hx, hy] using h)
      · simpa only [f, dif_neg hx, dif_neg hy, Sum.inr.injEq, Subtype.mk.injEq] using h
  · intro x y
    change Sum.inl x = f y ↔ x = a ∧ y = b
    by_cases hy : y = b <;> simp [f, hy]
  · rintro (x | ⟨y, hy⟩)
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨y, by simp [f, hy]⟩

end Implementation

end D5.S3.Combinatorics.Graph.CutVertexChains
