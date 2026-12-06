/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Scaled
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Scaled
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: none
   digest: Scaled cycles attain the universal three-arcs-per-site bound at multiples of three. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.Threshold
import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic.Linarith

/-! An eventual arc minimum for the original unshifted join in Question 1.11
of arXiv:2611.10196v1. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.Scaled
open Finset AceskaLortRippergerSparsest14
open DDMOGThreeNodeOrnaments (edgeless_ddm group_card_ge_three magnitudes)
open DDMOGThreeNodeOrnaments.WeightedSum (UnshiftedAttachment unshiftedAttachment_iff)
open DDMOGWeightedTwoSites.AttachmentBalance (balances)
open OrderBounds (active active_card_sum card_magnitudes highLabelEquiv outNeighbors sum_outDegrees)
open Threshold.ActiveVertices (active_has_arcs)
open Threshold.CoreData (arcs label_bijOn)

private theorem edgeCount_ge_three_mul_sites {V W : Type} [Fintype V] [Fintype W]
    {s : ℕ} {G : Digraph V} {g : V → ℤ} {H : Digraph W} {h : W → ℤ}
    (hg : IsDDMLabeling G g) (ha : UnshiftedAttachment s G g H h) :
    3 * s ≤ edgeCount H := by
  classical
  let w := weight H h
  obtain ⟨hh, _, _, hfit, hbal, hs⟩ := (unshiftedAttachment_iff hg).mp ha
  obtain ⟨e, he⟩ := highLabelEquiv rfl hh
  obtain ⟨bal, fit⟩ := balances hg hfit hbal e he
  have high (x : W) : (Fintype.card V : ℤ) < h x := by
    have := (hh.mapsTo (Set.mem_univ x)).1
    omega
  have bounded (x : W) : |w x| ≤ (Fintype.card V : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast fit x
  have hactive : 3 * s ≤ (active w).card := by
    have hsites := (card_magnitudes w).trans hs
    rw [active_card_sum]
    calc
      3 * s = ∑ _a ∈ (magnitudes w).erase 0, (3 : ℕ) := by simp [hsites, Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun a ha => group_card_ge_three e w bal (mem_erase.mp ha).2
        (Nat.pos_of_ne_zero (mem_erase.mp ha).1)
  have outgoing (x : W) (hx : x ∈ active w) : (outNeighbors H x).Nonempty := by
    obtain ⟨y, hy⟩ := (active_has_arcs high bounded hx).2
    exact ⟨y, by simp [outNeighbors, hy]⟩
  refine hactive.trans ?_
  rw [← sum_outDegrees H, card_eq_sum_ones]
  exact (sum_le_sum fun x hx => card_pos.mpr (outgoing x hx)).trans
    (sum_le_sum_of_subset (subset_univ _))

private def scale {r : ℕ} (i : Fin r) : ℤ := 15 * ((r : ℤ) - 1) + 1 + i.val

private theorem scale_bounds {r : ℕ} (i : Fin r) :
    let B : ℤ := (16 * r - 15 : ℕ)
    0 < scale i ∧ 15 * (B - scale i) < scale i ∧ scale i ≤ B := by
  dsimp [scale]
  have := i.isLt
  omega

private theorem scaled_injective {r : ℕ} {m : ℕ} {a : Fin m → ℤ}
    (ha : Function.Injective a) (bounds : ∀ x, 1 ≤ a x ∧ a x ≤ 16) :
    Function.Injective (fun p : Fin r × Fin m => scale p.1 * a p.2) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ e
  have separate (i j : Fin r) (x y : Fin m) (h : a x < a y) :
      scale i * a x < scale j * a y := by
    obtain ⟨hip, _, hib⟩ := scale_bounds i
    obtain ⟨hjp, hgap, hjb⟩ := scale_bounds j
    have ax := bounds x
    have ay := bounds y
    have hm := mul_nonneg (show 0 ≤ (16 * r - 15 : ℕ) - scale j by omega)
      (show 0 ≤ 15 - a x by omega)
    calc
      scale i * a x ≤ (16 * r - 15 : ℕ) * a x :=
        mul_le_mul_of_nonneg_right hib (by omega)
      _ < scale j * (a x + 1) := by nlinarith
      _ ≤ scale j * a y := mul_le_mul_of_nonneg_left (by omega) hjp.le
  change scale i * a x = scale j * a y at e
  have hxy : a x = a y := le_antisymm
    (le_of_not_gt fun h => (separate j i y x h).ne e.symm)
    (le_of_not_gt fun h => (separate i j x y h).ne e)
  have he := ha hxy
  subst y
  have hi := (mul_left_inj' (show a x ≠ 0 by have := bounds x; omega)).mp e
  have hij : i = j := Fin.ext (by dsimp [scale] at hi; omega)
  rw [hij]

/-- The active offsets in the thirteen-vertex core. -/
private def coreIndex : Fin 9 → Fin 13 := ![0, 1, 3, 4, 11, 5, 9, 7, 12]

private def coreLabel (x : Fin 9) : ℤ := Threshold.CoreData.label 3 (coreIndex x)

private def coreNext : Equiv.Perm (Fin 9) where
  toFun x := ((List.finRange 9).find? fun y => decide ((coreIndex x, coreIndex y) ∈ arcs)).getD x
  invFun x := ((List.finRange 9).find? fun y => decide ((coreIndex y, coreIndex x) ∈ arcs)).getD x
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def coreWeight (x : Fin 9) : ℤ := coreLabel (coreNext.symm x) - coreLabel (coreNext x)

private theorem coreLabel_bounds : ∀ x, 4 ≤ coreLabel x ∧ coreLabel x ≤ 16 := by decide +kernel
private theorem coreLabel_injective : Function.Injective coreLabel := by decide +kernel
private theorem coreNext_no_reverse : ∀ x, coreNext (coreNext x) ≠ x := by decide +kernel

private def coreSite (x : Fin 9) : Fin 3 := ⟨(coreWeight x).natAbs - 1, by
  have h : ∀ y : Fin 9, (coreWeight y).natAbs - 1 < 3 := by decide +kernel
  exact h x⟩

private theorem coreSite_surjective : Function.Surjective coreSite := by decide +kernel

private theorem coreSite_abs : ∀ x, |coreWeight x| = (coreSite x).val + (1 : ℤ) := by
  decide +kernel

private theorem core_balance (d a : ℤ) (hd : 0 < d) (ha : 0 < a) :
    (∑ x : Fin 9, if d * coreWeight x = a then d * coreLabel x else 0) =
    ∑ x : Fin 9, if d * coreWeight x = -a then d * coreLabel x else 0 := by
  have hw : coreWeight = ![2, -3, 1, 1, -1, 2, -2, -3, 3] := by
    funext x
    fin_cases x <;> decide +kernel
  rw [hw]
  simp [Fin.sum_univ_succ, coreLabel, coreIndex, Threshold.CoreData.label, mul_neg, neg_inj]
  split_ifs <;> omega

/-- Use the given permutation in each copy, with the other vertices isolated. -/
private def ornament {r : ℕ} (Z : Type) : Digraph ((Fin r × Fin 9) ⊕ Z) where
  Adj
    | .inl x, .inl y => (x.1, coreNext x.2) = y
    | _, _ => False

private theorem ornament_asymm (r : ℕ) (Z : Type) :
    Std.Asymm (ornament (r := r) Z).Adj := by
  refine asymm_def.mpr ?_
  rintro (⟨i, x⟩ | z) (⟨j, y⟩ | w) hxy hyx
  · change (i, coreNext x) = (j, y) at hxy
    change (j, coreNext y) = (i, x) at hyx
    exact coreNext_no_reverse x ((congrArg coreNext (congrArg Prod.snd hxy)).trans
      (congrArg Prod.snd hyx))
  all_goals contradiction

private theorem ornament_weight {r : ℕ} {Z : Type} [Fintype Z]
    (h : (Fin r × Fin 9) ⊕ Z → ℤ) (hl : ∀ x, h (.inl x) = scale x.1 * coreLabel x.2) :
    (∀ x : Fin r × Fin 9, weight (ornament Z) h (.inl x) = scale x.1 * coreWeight x.2) ∧
    (∀ z : Z, weight (ornament Z) h (.inr z) = 0) := by
  classical
  constructor
  · rintro ⟨i, x⟩
    have incoming (y : (Fin r × Fin 9) ⊕ Z) :
        (ornament Z).Adj y (.inl (i, x)) ↔ y = .inl (i, coreNext.symm x) := by
      cases y with
      | inl p =>
        rcases p with ⟨j, y⟩
        change (j, coreNext y) = (i, x) ↔ _
        simp [Equiv.eq_symm_apply]
      | inr z => simp [ornament]
    have outgoing (y : (Fin r × Fin 9) ⊕ Z) :
        (ornament Z).Adj (.inl (i, x)) y ↔ y = .inl (i, coreNext x) := by
      cases y <;> simp [ornament, eq_comm]
    simp only [weight, Set.mem_ofPred_eq, incoming, outgoing, sum_ite_eq', mem_univ,
      ite_true, hl, coreWeight]
    rw [mul_sub]
  · intro z
    simp [weight, ornament]

private theorem ornament_count (r : ℕ) (Z : Type) [Fintype Z] :
    edgeCount (ornament (r := r) Z) = 9 * r := by
  classical
  let A := Fin r × Fin 9
  let e : A ≃ {p : (A ⊕ Z) × (A ⊕ Z) // (ornament Z).Adj p.1 p.2} :=
    { toFun := fun x => ⟨(.inl x, .inl (x.1, coreNext x.2)), rfl⟩
      invFun := fun p => match p with
        | ⟨(.inl x, .inl _), _⟩ => x
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨x | z, y | w⟩, h⟩
        · change (x.1, coreNext x.2) = y at h
          subst y
          rfl
        all_goals contradiction }
  change Fintype.card _ = _
  rw [← Fintype.card_congr e]
  simp [A, Nat.mul_comm]

private theorem ornament_attachment {r n k : ℕ} {Z : Type} [Fintype Z]
    (hsites : 3 * (16 * r - 15) ≤ n)
    (e : ((Fin r × Fin 9) ⊕ Z) ≃ Fin k)
    (hl : ∀ x : Fin r × Fin 9,
      (n : ℤ) + (e (.inl x)).val + 1 = scale x.1 * coreLabel x.2) :
    UnshiftedAttachment (3 * r) (⊥ : Digraph (Fin n)) (fun v => (v.val : ℤ) + 1)
      (ornament Z) (fun x => (n : ℤ) + (e x).val + 1) := by
  classical
  let h (x : (Fin r × Fin 9) ⊕ Z) : ℤ := (n : ℤ) + (e x).val + 1
  let site (p : Fin r × Fin 3) : ℤ := scale p.1 * ((p.2.val : ℤ) + 1)
  have hs (p : Fin r × Fin 3) : 1 ≤ site p ∧ site p ≤ n := by
    obtain ⟨hp, _, hb⟩ := scale_bounds p.1
    have := p.2.isLt
    dsimp [site]
    constructor
    · exact hp.trans_le (le_mul_of_one_le_right hp.le (by omega))
    · calc
        scale p.1 * ((p.2.val : ℤ) + 1) ≤ scale p.1 * 3 :=
          mul_le_mul_of_nonneg_left (by omega) hp.le
        _ ≤ (3 * (16 * r - 15 : ℕ) : ℕ) := by
          push_cast
          linarith
        _ ≤ n := by exact_mod_cast hsites
  obtain ⟨hw, hz⟩ := ornament_weight h hl
  have hmag (x : Fin r × Fin 9) :
      |weight (ornament Z) h (.inl x)| = site (x.1, coreSite x.2) := by
    rw [hw, abs_mul, abs_of_pos (scale_bounds x.1).1, coreSite_abs]
  apply (unshiftedAttachment_iff (edgeless_ddm n)).mpr
  refine ⟨?_, asymm_def.mpr (by simp), ornament_asymm r Z, ?_, ?_, ?_⟩
  · rw [Fintype.card_fin, Fintype.card_congr e, Fintype.card_fin]
    have hcomp : Threshold.CoreData.label n ∘ e = h := by
      funext x
      change ((e x).val : ℤ) + ((n : ℤ) + 1) = (n : ℤ) + (e x).val + 1
      omega
    change Set.BijOn h Set.univ (Set.Icc ((n : ℤ) + 1) ((n : ℤ) + k))
    rw [← hcomp]
    exact (label_bijOn n k).comp e.bijective.bijOn_univ
  · intro x
    cases x with
    | inr z => exact Or.inl (hz z)
    | inl x =>
      right
      have hsx := hs (x.1, coreSite x.2)
      refine ⟨⟨(site (x.1, coreSite x.2) - 1).toNat, by omega⟩, ?_⟩
      rw [hmag]
      dsimp only
      omega
  · intro v
    let a : ℤ := v.val + 1
    have ha : 0 < a := by dsimp [a]; omega
    change (∑ x, if weight (ornament Z) h x = a then h x else 0) =
      ∑ x, if weight (ornament Z) h x = -a then h x else 0
    have hlabel (x : Fin r × Fin 9) : h (.inl x) = scale x.1 * coreLabel x.2 := hl x
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, hw, hz, hlabel,
      show (0 : ℤ) ≠ a by omega, show (0 : ℤ) ≠ -a by omega, ite_false, sum_const_zero, add_zero]
    exact sum_congr rfl (fun i _ => core_balance _ _ (scale_bounds i).1 ha)
  · have himage : ((univ.image fun x => |weight (ornament Z) h x|).erase 0) =
        univ.image site := by
      ext a
      simp only [mem_image, mem_univ, mem_erase, true_and]
      constructor
      · rintro ⟨ha, x, rfl⟩
        cases x with
        | inl x => exact ⟨(x.1, coreSite x.2), (hmag x).symm⟩
        | inr z => exact (ha (by simp [hz])).elim
      · rintro ⟨⟨i, b⟩, rfl⟩
        obtain ⟨x, hx⟩ := coreSite_surjective b
        exact ⟨by have := (hs (i, b)).1; omega, .inl (i, x), by simpa [hx] using hmag (i, x)⟩
    rw [himage, card_image_of_injective]
    · simp [Nat.mul_comm]
    · exact scaled_injective (a := fun x : Fin 3 => (x.val : ℤ) + 1)
        (fun x y h => Fin.ext (by
          change (x.val : ℤ) + 1 = (y.val : ℤ) + 1 at h
          omega)) (fun x => by have := x.isLt; omega)

open Classical in
private theorem exists_scaled_attachment (r n k : ℕ) (hsites : 3 * (16 * r - 15) ≤ n)
    (hbase : n < 4 * (15 * r - 14)) (htotal : 16 * (16 * r - 15) ≤ n + k) :
    ∃ (W : Type) (_fW : Fintype W) (H : Digraph W) (h : W → ℤ),
      Fintype.card W = k ∧
      UnshiftedAttachment (3*r) (⊥ : Digraph (Fin n)) (fun v => (v.val : ℤ) + 1) H h ∧
      edgeCount H = 9*r := by
  let B := 16 * r - 15
  have bounds (x : Fin r × Fin 9) :
      (n : ℤ) < scale x.1 * coreLabel x.2 ∧ scale x.1 * coreLabel x.2 ≤ (n : ℤ) + k := by
    obtain ⟨hp, hgap, hb⟩ := scale_bounds x.1
    obtain ⟨hlo, hhi⟩ := coreLabel_bounds x.2
    constructor
    · calc
        (n : ℤ) < scale x.1 * 4 := by
          have := x.1.isLt
          dsimp [scale]
          omega
        _ ≤ _ := mul_le_mul_of_nonneg_left hlo hp.le
    · calc
        scale x.1 * coreLabel x.2 ≤ scale x.1 * 16 := mul_le_mul_of_nonneg_left hhi hp.le
        _ ≤ (16 : ℤ) * B := by dsimp [B]; nlinarith
        _ ≤ _ := by dsimp [B]; omega
  let f (x : Fin r × Fin 9) : Fin k := ⟨(scale x.1 * coreLabel x.2 - n - 1).toNat, by
    have := bounds x
    omega⟩
  have hf (x : Fin r × Fin 9) : (n : ℤ) + (f x).val + 1 = scale x.1 * coreLabel x.2 := by
    have := bounds x
    dsimp [f]
    omega
  have hi : Function.Injective f := fun x y h => scaled_injective coreLabel_injective
    (fun x => ⟨by have := (coreLabel_bounds x).1; omega, (coreLabel_bounds x).2⟩)
    ((hf x).symm.trans ((congrArg (fun v : Fin k => (n : ℤ) + v.val + 1) h).trans (hf y)))
  let Z := (Set.range f)ᶜ
  let e : ((Fin r × Fin 9) ⊕ Z) ≃ Fin k :=
    (Equiv.sumCongr (Equiv.ofInjective f hi) (Equiv.refl Z)).trans
      (Equiv.Set.sumCompl (Set.range f))
  refine ⟨_, inferInstance, ornament Z, (fun x => (n : ℤ) + (e x).val + 1),
    (Fintype.card_congr e).trans (Fintype.card_fin k), ornament_attachment hsites e ?_,
    ornament_count r Z⟩
  intro x
  have he : e (.inl x) = f x := by
    change (Equiv.Set.sumCompl (Set.range f)) (.inl (Equiv.ofInjective f hi x)) = f x
    rw [Equiv.Set.sumCompl_apply_inl]
    rfl
  rw [he]
  exact hf x

/-- Every occupied site of an original unshifted attachment costs at least three internal
arcs. Dilations of the same core attain this bound for positive multiples of three
whenever the base covers all sites and the ornament label interval covers all active labels.
Edgeless ornaments attain the zero-site minimum at every pair of orders. -/
theorem scaled_site_counts :
    (∀ {V W : Type} [Fintype V] [Fintype W] {s : ℕ}
        {G : Digraph V} {g : V → ℤ} {H : Digraph W} {h : W → ℤ},
      IsDDMLabeling G g → UnshiftedAttachment s G g H h → 3 * s ≤ edgeCount H) ∧
    (∀ r n k : ℕ, 1 ≤ r → 3 * (16 * r - 15) ≤ n → n < 4 * (15 * r - 14) →
      16 * (16 * r - 15) ≤ n + k →
      ∃ (W : Type) (_fW : Fintype W) (H : Digraph W) (h : W → ℤ),
        Fintype.card W = k ∧
        UnshiftedAttachment (3 * r) (⊥ : Digraph (Fin n)) (fun v => (v.val : ℤ) + 1) H h ∧
        edgeCount H = 9 * r) ∧
    (∀ n k : ℕ,
      UnshiftedAttachment 0 (⊥ : Digraph (Fin n)) (fun v => (v.val : ℤ) + 1)
        (⊥ : Digraph (Fin k)) (fun v => (v.val : ℤ) + ((n : ℤ) + 1)) ∧
      edgeCount (⊥ : Digraph (Fin k)) = 0) := by
  refine ⟨fun hg ha => edgeCount_ge_three_mul_sites hg ha,
    fun r n k _ => exists_scaled_attachment r n k, ?_⟩
  intro n k
  constructor
  · change UnshiftedAttachment 0 (⊥ : Digraph (Fin n)) (fun v => (v.val : ℤ) + 1)
      (⊥ : Digraph (Fin k)) (Threshold.CoreData.label n)
    apply (unshiftedAttachment_iff (edgeless_ddm n)).mpr
    have hz (x : Fin k) : weight (⊥ : Digraph (Fin k)) (Threshold.CoreData.label n) x = 0 := by
      simp [weight]
    refine ⟨?_, asymm_def.mpr (by simp), asymm_def.mpr (by simp), ?_, ?_, ?_⟩
    · change Set.BijOn (Threshold.CoreData.label n) Set.univ _
      rw [Fintype.card_fin, Fintype.card_fin]
      exact label_bijOn n k
    · exact fun x => Or.inl (hz x)
    · intro v
      have hp : (0 : ℤ) ≠ (v.val : ℤ) + 1 := by omega
      have hn : (0 : ℤ) ≠ -((v.val : ℤ) + 1) := by omega
      simp only [hz, hp, hn, ite_false]
    · rw [card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨hne, hmem⟩ := mem_erase.mp ha
      obtain ⟨x, _, rfl⟩ := mem_image.mp hmem
      exact hne (by rw [hz, abs_zero])
  · classical
    simp [edgeCount]

#print axioms scaled_site_counts

end D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.Scaled
