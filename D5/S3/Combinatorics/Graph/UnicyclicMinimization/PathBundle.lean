/- GID: D5/S3/Combinatorics/Graph/UnicyclicMinimization/PathBundle
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Counts connected sets and structural parameters of an attachment with two leaf bundles. -/

import D5.S3.Combinatorics.Graph.UnicyclicMinimization.ConstructionParameters

open Finset SimpleGraph

namespace D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score

/-- At a vertex in the base graph, multiply its weight by a local factor. -/
def mulAt {V : Type*} [DecidableEq V] (w : V → ℕ) (r : V) (h : ℕ) : V → ℕ :=
  fun v => w v * if v = r then h else 1

def rootFactor (x p q : ℕ) : ℕ := 2 ^ p * (x + 2 ^ q)

def offCycle (x p q : ℕ) : ℕ := p + q + x.choose 2 + x * 2 ^ q

private theorem layerWeights_mul {V : Type*} (w u : V → ℕ) (n : ℕ) :
    layerWeights (fun v => w v * u v) n = fun v => layerWeights w n v * layerWeights u n v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext v
    change Option (Layer V n) at v
    cases v with
    | none => simp [layerWeights, extend]
    | some v => exact congrFun ih v

private theorem layerWeights_one {V : Type*} (n : ℕ) : layerWeights (1 : V → ℕ) n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext v
    change Option (Layer V n) at v
    cases v with
    | none => rfl
    | some v => exact congrFun ih v

private theorem weighted_mulAt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℕ) (r : V) (b : ℕ) :
    weighted G (mulAt w r (1 + b)) = weighted G w + b * rooted G w r :=
  weighted_mul_at G w r b

section
variable {V : Type*} [Fintype V] [DecidableEq V]

def rootLeaves (r : V) (p : ℕ) (v : V) : ℕ := if v = r then p else 0

abbrev BundleVertex (r : V) (x p q : ℕ) :=
  Layer (Layer V x) (leafSites r x (rootLeaves r p) q).length

noncomputable def bundle (G : SimpleGraph V) (r : V) (x p q : ℕ) :
    SimpleGraph (BundleVertex r x p q) :=
  pathAndLeaves G r x (rootLeaves r p) q

noncomputable def bundleOld (r : V) (x p q : ℕ) : V ↪ BundleVertex r x p q :=
  ⟨fun v => old (leafSites r x (rootLeaves r p) q).length (old x v),
    (old_injective _).comp (old_injective _)⟩

noncomputable def bundleWeights (r : V) (x p q : ℕ) (w : V → ℕ) : BundleVertex r x p q → ℕ :=
  layerWeights (layerWeights w x) (leafSites r x (rootLeaves r p) q).length

@[simp] theorem bundleWeights_one (r : V) (x p q : ℕ) :
    bundleWeights r x p q (1 : V → ℕ) = 1 := by
  simp only [bundleWeights, layerWeights_one]

private theorem layerWeights_mulAt {V : Type*} [DecidableEq V]
    (w : V → ℕ) (u : V) (h n : ℕ) :
    layerWeights (mulAt w u h) n = mulAt (layerWeights w n) (old n u) h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext v
    change Option (Layer V n) at v
    cases v with
    | none => simp [layerWeights, extend, mulAt, old]
    | some v =>
      simpa only [layerWeights, extend, Option.elim_some, mulAt, old, Option.some.injEq] using congrFun ih v

theorem bundleWeights_mulAt (r u : V) (x p q h : ℕ) (w : V → ℕ) :
    bundleWeights r x p q (mulAt w u h) =
      mulAt (bundleWeights r x p q w) (bundleOld r x p q u) h := by
  simp only [bundleWeights, layerWeights_mulAt, bundleOld, Function.Embedding.coeFn_mk]

@[simp] private theorem sum_rootLeaves (r : V) (p : ℕ) : ∑ v, rootLeaves r p v = p := by
  simp [rootLeaves]

theorem bundle_weighted (G : SimpleGraph V) (r : V) (x p q : ℕ) (w : V → ℕ) :
    weighted (bundle G r x p q) (bundleWeights r x p q w) =
      offCycle x p q + weighted G (mulAt w r (rootFactor x p q)) := by
  unfold bundle pathAndLeaves bundleWeights
  rw [weighted_attachLeaves, leafSites_length, sum_rootLeaves]
  simp only [pow_leafSites_count]
  let u := mulAt w r (2 ^ p)
  have hu : (fun v => w v * 2 ^ rootLeaves r p v) = u := by
    funext v
    by_cases h : v = r <;> simp [u, mulAt, rootLeaves, h]
  have hb : 1 + (2 ^ q - 1 : ℕ) = 2 ^ q := by
    have : 0 < (2 : ℕ) ^ q := pow_pos (by decide) _
    omega
  have hweights :
      (fun v => layerWeights w x v *
        (layerWeights (fun i => 2 ^ rootLeaves r p i) x v *
          if v = tip r x then 2 ^ q else 1)) =
        mulAt (layerWeights u x) (tip r x) (1 + (2 ^ q - 1)) := by
    funext v
    simp only [← hu, layerWeights_mul, mulAt, hb, mul_assoc]
  rw [hweights, weighted_mulAt, weighted_extendPath, rooted_extendPath,
    Finset.sum_range_id, ← Nat.choose_two_right]
  have hmul : mulAt w r (rootFactor x p q) = mulAt u r (1 + (x + (2 ^ q - 1))) := by
    funext v
    by_cases h : v = r
    · have hx : 1 + (x + (2 ^ q - 1)) = x + 2 ^ q := by omega
      simp [mulAt, rootFactor, u, h, hx, mul_assoc]
    · simp [mulAt, u, h]
  rw [hmul, weighted_mulAt, offCycle]
  generalize rooted G u r = R
  generalize weighted G u = W
  generalize x.choose 2 = T
  generalize (2 ^ q - 1 : ℕ) = B at hb ⊢
  rw [← hb]
  ring

theorem bundle_order (r : V) (x p q : ℕ) :
    Nat.card (BundleVertex r x p q) = Nat.card V + (x + p + q) := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_layer, card_layer,
    leafSites_length, sum_rootLeaves]
  omega

theorem bundle_connected {G : SimpleGraph V} (hG : G.Connected) (r : V) (x p q : ℕ) :
    (bundle G r x p q).Connected :=
  attachLeaves_connected (extendPath_connected hG r x) _

theorem bundle_edges (G : SimpleGraph V) (r : V) (x p q : ℕ) :
    Nat.card (bundle G r x p q).edgeSet = Nat.card G.edgeSet + (x + p + q) := by
  unfold bundle pathAndLeaves
  rw [edgeCount_attachLeaves, edgeCount_extendPath, leafSites_length, sum_rootLeaves]
  omega

private instance [Nontrivial V] (n : ℕ) : Nontrivial (Layer V n) :=
  (old_injective n).nontrivial

private theorem bundle_cut_iff [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (r : V) (x p q : ℕ) (hq : 0 < q) (v : BundleVertex r x p q) :
    IsCut (bundle G r x p q) v ↔
      ∃ w, old (leafSites r x (rootLeaves r p) q).length w = v ∧
        ((¬ ∃ i, old x i = w) ∨ ∃ i, old x i = w ∧ (IsCut G i ∨ i = r)) := by
  unfold bundle pathAndLeaves
  rw [attachLeaves_isCut_iff (extendPath_connected hG r x)]
  apply exists_congr
  intro w
  apply and_congr_right
  intro _
  rw [mem_leafSites]
  simp only [hq, and_true]
  have hr : (∃ i, old x i = w ∧ 0 < rootLeaves r p i) →
      IsCut (extendPath G r x) w ∨ w = tip r x := by
    rw [extendPath_cut_or_tip]
    rintro ⟨i, hi, hp⟩
    have hi' : i = r := (by simpa [rootLeaves, apply_ite (0 < ·)] using hp : i = r ∧ 0 < p).1
    exact Or.inr ⟨i, hi, Or.inr hi'⟩
  rw [← extendPath_cut_or_tip]
  constructor
  · rintro (hc | hl | ht)
    · exact Or.inl hc
    · exact hr hl
    · exact Or.inr ht
  · rintro (hc | ht)
    · exact Or.inl hc
    · exact Or.inr (Or.inr ht)

theorem bundle_cut_old [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (r : V) (x p q : ℕ) (hq : 0 < q) (v : V) :
    IsCut (bundle G r x p q) (bundleOld r x p q v) ↔ IsCut G v ∨ v = r := by
  rw [bundle_cut_iff hG _ _ _ _ hq]
  simp [bundleOld, (old_injective _).eq_iff]

theorem bundle_cutCount [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (r : V) (x p q : ℕ) (hq : 0 < q) (hr : ¬ IsCut G r) :
    cutCount (bundle G r x p q) = cutCount G + (x + 1) := by
  classical
  let rs := leafSites r x (rootLeaves r p) q
  let inactive (v : V) : Prop := ¬ IsCut G v ∧ v ≠ r
  let excluded (w : Layer V x) : Prop := ∃ v, old x v = w ∧ inactive v
  have hc (w : Layer V x) :
      ((¬ ∃ i, old x i = w) ∨ ∃ i, old x i = w ∧ (IsCut G i ∨ i = r)) ↔
        ¬ excluded w := by
    by_cases he : ∃ v, old x v = w
    · obtain ⟨v, rfl⟩ := he
      simp [(old_injective x).eq_iff, excluded, inactive]
      tauto
    · have hn (v : V) : old x v ≠ w := fun h => he ⟨v, h⟩
      simp [hn, excluded]
  have hv (v : BundleVertex r x p q) :
      IsCut (bundle G r x p q) v ↔ ∃ w, old rs.length w = v ∧ ¬ excluded w := by
    rw [bundle_cut_iff hG _ _ _ _ hq]
    simp only [hc, rs]
  let embed (w : {w // ¬ excluded w}) :
      {v // IsCut (bundle G r x p q) v} :=
    ⟨old rs.length w.val, (hv _).2 ⟨_, rfl, w.property⟩⟩
  have he : Nat.card {v // IsCut (bundle G r x p q) v} = Nat.card {w // ¬ excluded w} := by
    symm
    apply Nat.card_congr (Equiv.ofBijective embed ⟨?_, ?_⟩)
    · intro a b h
      exact Subtype.ext ((old_injective _).eq_iff.mp (congrArg Subtype.val h))
    · intro v
      obtain ⟨w, he, hw⟩ := (hv v).mp v.property
      exact ⟨⟨w, hw⟩, Subtype.ext he⟩
  let embedExcluded (v : {v // inactive v}) : {w // excluded w} :=
    ⟨old x v.val, ⟨v.val, rfl, v.property⟩⟩
  have hex : Fintype.card {w // excluded w} = Fintype.card {v // inactive v} := by
    symm
    apply Fintype.card_congr (Equiv.ofBijective embedExcluded ⟨?_, ?_⟩)
    · intro a b h
      exact Subtype.ext ((old_injective _).eq_iff.mp (congrArg Subtype.val h))
    · intro w
      obtain ⟨v, he, hh⟩ := w.property
      exact ⟨⟨v, hh⟩, Subtype.ext he⟩
  let isExtra (v : V) : Prop := IsCut G v ∨ v = r
  have hcomp : Fintype.card {v // inactive v} = Fintype.card {v // ¬ isExtra v} :=
    Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => by simp [inactive, isExtra]))
  have hpart : Fintype.card {v // isExtra v} = cutCount G + 1 := by
    let e : {v // isExtra v} ≃ {v // IsCut G v} ⊕ Unit :=
      { toFun := fun v => if h : IsCut G v then Sum.inl ⟨v, h⟩ else Sum.inr ()
        invFun := fun v => Sum.elim (fun (a : {v // IsCut G v}) => ⟨a.val, Or.inl a.property⟩)
          (fun _ => ⟨r, Or.inr rfl⟩) v
        left_inv := by
          intro v
          by_cases h : IsCut G v
          · simp [h]
          · have hv : v.val = r := v.property.resolve_left h
            simpa [h] using (Subtype.ext hv.symm : (⟨r, Or.inr rfl⟩ : {v // isExtra v}) = v)
        right_inv := by
          rintro (v | ⟨⟩)
          · simp [v.property]
          · simp [hr] }
    change Fintype.card {v // isExtra v} = Nat.card {v // IsCut G v} + 1
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_unit,
      Nat.card_eq_fintype_card]
  have hle : Fintype.card {v // isExtra v} ≤ Fintype.card V := Fintype.card_subtype_le _
  change Nat.card {v // IsCut (bundle G r x p q) v} = _
  rw [he, Nat.card_eq_fintype_card, Fintype.card_subtype_compl excluded, hex,
    hcomp, Fintype.card_subtype_compl isExtra, card_layer, hpart]
  omega

end
end D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score
