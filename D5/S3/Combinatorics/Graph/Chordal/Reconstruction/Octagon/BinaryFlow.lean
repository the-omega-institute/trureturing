/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/BinaryFlow
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Conserved octagonal binary flow and its sharp limiting lower bound. -/

import D5.S3.Combinatorics.Graph.Chordal.CliqueTreeBanachPotential
import D5.S3.Combinatorics.Graph.Chordal.GainPotential
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.BinaryGain
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.PinnedCrossings.PinnedWordTransfer
import Mathlib.Data.List.Induction

/-! # The conserved flow in the binary prefix graph -/

namespace OctagonReconstruction.BinaryTree

open scoped BigOperators
open Classical
open SimpleGraph.ChordalResidualExtension (Skew holonomy residual)
open SimpleGraph.PinnedFlow

noncomputable section

private def multiplier : Bool → ℝ
  | false => 1
  | true => Real.sqrt 2

private def weight (p : List Bool) : ℝ := (p.map multiplier).prod

@[simp] private theorem weight_nil : weight [] = 1 := rfl

@[simp] private theorem weight_cons (b : Bool) (p : List Bool) :
    weight (b :: p) = multiplier b * weight p := rfl

@[simp] private theorem weight_append_bit (p : List Bool) (b : Bool) :
    weight (p ++ [b]) = weight p * multiplier b := by
  simp [weight, List.prod_append]

private theorem weight_pos (p : List Bool) : 0 < weight p := by
  induction p with
  | nil => simp
  | cons b p h =>
    rw [weight_cons]
    exact mul_pos (by cases b <;> simp [multiplier]) h

private def root {d : ℕ} (hd : 0 < d) : Fresh d := ⟨[], hd⟩

private def rootLeaf (d : ℕ) : Leaf d := ⟨List.replicate d false, by simp⟩

instance (d : ℕ) : Nonempty (Leaf d) := ⟨rootLeaf d⟩

private def child {d : ℕ} (p : Fresh d) (b : Bool) : Vertex d :=
  if h : (p.val ++ [b]).length < d then .inr ⟨p.val ++ [b], h⟩
  else .inl ⟨p.val ++ [b], by have := p.property; simp at h ⊢; omega⟩

private theorem inr_eq_child {d : ℕ} (p q : Fresh d) (b : Bool) :
    (Sum.inr q : Vertex d) = child p b ↔ q.val = p.val ++ [b] := by
  unfold child
  split_ifs with h
  · simp [Subtype.ext_iff]
  · exact iff_of_false (by simp) (fun e => h (e ▸ q.property))

private theorem child_adj {d : ℕ} (p : Fresh d) (b : Bool) :
    (graph d).Adj (.inr p) (child p b) := by
  unfold child
  split_ifs
  · exact fresh_adj.mpr (Or.inl ⟨b, rfl⟩)
  · exact spoke_adj.mpr ⟨[b], rfl⟩

private theorem child_gain {d : ℕ} (p : Fresh d) (b : Bool) :
    gain d (.inr p) (child p b) = linkGain d p.val b := by
  unfold child
  split_ifs
  · exact gain_fresh_child p _ b rfl
  · exact gain_terminal_child p _ b rfl

private def childPath {d : ℕ} : Vertex d → List Bool
  | .inl a => a.toList
  | .inr p => p.val

private theorem childPath_child {d : ℕ} (p : Fresh d) (b : Bool) :
    childPath (child p b) = p.val ++ [b] := by
  unfold child
  split_ifs <;> rfl

private abbrev Occurrence (d : ℕ) := Unit ⊕ (Fresh d × Bool)

private def source {d : ℕ} : Occurrence d → Vertex d
  | .inl _ => .inl (rootLeaf d)
  | .inr (p, _) => .inr p

private def target {d : ℕ} (hd : 0 < d) : Occurrence d → Vertex d
  | .inl _ => .inr (root hd)
  | .inr (p, b) => child p b

private def ray {d : ℕ} : Occurrence d → Dual OctagonPlane
  | .inl _ => signedFacet 0
  | .inr (p, b) =>
    weight (p.val ++ [b]) • signedFacet (heading (p.val ++ [b]))

private def flow {d : ℕ} (hd : 0 < d) : Vertex d → Vertex d → Dual OctagonPlane :=
  ofOccurrences source (target hd) ray

private theorem occurrence_adj {d : ℕ} (hd : 0 < d) (k : Occurrence d) :
    (graph d).Adj (source k) (target hd k) := by
  rcases k with ⟨⟩ | ⟨p, b⟩
  · exact (spoke_adj.mpr List.nil_prefix).symm
  · exact child_adj p b

private theorem flow_old_zero {d : ℕ} (hd : 0 < d) (a b : Leaf d) :
    flow hd (.inl a) (.inl b) = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases k with ⟨⟩ | ⟨p, c⟩
  · simp [elementary, source, target]
  · simp [elementary, source]

private theorem ray_child_sum {d : ℕ} (p : Fresh d) :
    (∑ b : Bool, ray (.inr (p, b))) = weight p.val • signedFacet (heading p.val) := by
  have hoff (k : Fin 8) : k + turn true = k - 1 := by
    change k + 7 = k - 1
    rw [sub_eq_add_neg]
    rfl
  rw [Fintype.sum_bool]
  simp only [ray, weight_append_bit, heading_append, heading, add_zero, multiplier]
  rw [hoff, mul_one, ← smul_smul, ← smul_add]
  rw [add_comm]
  exact congrArg (weight p.val • ·) (signedFacet_split (heading p.val)).symm

private theorem fresh_outgoing {d : ℕ} (q : Fresh d) :
    (∑ k : Occurrence d, if (Sum.inr q : Vertex d) = source k then ray k else 0) =
      weight q.val • signedFacet (heading q.val) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [source, reduceCtorEq, ite_false, Finset.sum_const_zero, zero_add, Sum.inr.injEq]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact ray_child_sum q

private theorem fresh_incoming {d : ℕ} (hd : 0 < d) (q : Fresh d) :
    (∑ k : Occurrence d, if (Sum.inr q : Vertex d) = target hd k then ray k else 0) =
      weight q.val • signedFacet (heading q.val) := by
  rcases List.eq_nil_or_concat' q.val with hroot | ⟨p, b, hq⟩
  · have eqroot : q = root hd := Subtype.ext hroot
    rw [eqroot, Fintype.sum_sum_type]
    have hz : (∑ k : Fresh d × Bool,
        if (Sum.inr (root hd) : Vertex d) = target hd (.inr k) then ray (.inr k) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hn : (Sum.inr (root hd) : Vertex d) ≠ target hd (.inr k) := by
        change (Sum.inr (root hd) : Vertex d) ≠ child k.1 k.2
        rw [ne_eq, inr_eq_child]
        simp [root]
      simp [hn]
    rw [hz, add_zero]
    simp [target, ray, root, heading]
  · have hlt : p.length < d := by
      have h := q.property
      rw [hq, List.length_append] at h
      simp at h
      omega
    let v : Fresh d := ⟨p, hlt⟩
    let e : Occurrence d := .inr (v, b)
    have huniq (k : Occurrence d) : (Sum.inr q : Vertex d) = target hd k ↔ k = e := by
      rcases k with ⟨⟩ | ⟨r, c⟩
      · simp only [target, Sum.inr.injEq, e, reduceCtorEq, iff_false]
        intro he
        have ht : q.val = [] := congrArg Subtype.val he
        simp [ht] at hq
      · rw [target, inr_eq_child, hq]
        constructor
        · intro he
          obtain ⟨hp, hb⟩ := append_bit_injective he
          have hr : r = v := Subtype.ext hp.symm
          simp [e, hr, hb]
        · intro he
          have hparts := Prod.mk.inj (Sum.inr.inj he)
          rw [hparts.1, hparts.2]
    simp_rw [huniq]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [e, v, ray, hq]

private theorem flow_balance {d : ℕ} (hd : 0 < d) (p : Fresh d) :
    divergence (flow hd) (.inr p) = 0 := by
  rw [flow, ofOccurrences_divergence, Finset.sum_sub_distrib,
    fresh_outgoing, fresh_incoming, sub_self]

private theorem occurrence_mass {d : ℕ} (k : Occurrence d) :
    ‖ray k‖ = match k with
      | .inl _ => 1
      | .inr (p, b) => weight (p.val ++ [b]) := by
  rcases k with ⟨⟩ | ⟨p, b⟩
  · exact norm_signedFacet 0
  · rw [ray, norm_smul, norm_signedFacet, Real.norm_eq_abs,
      abs_of_pos (weight_pos _), mul_one]

private theorem occurrence_pair {d : ℕ} (p : Fresh d) (b : Bool) :
    ray (.inr (p, b)) (gain d (.inr p) (child p b)) =
      lambda * weight (p.val ++ [b]) := by
  have he : heading (p.val ++ [b]) = heading p.val + turn b := by simp [heading]
  rw [child_gain, ray, smul_apply, smul_eq_mul, signedFacet_apply, he,
    linkGain, ← rotate_normal, dot_rotate, link_contact, mul_comm]

private def inputPair {d : ℕ} (hd : 0 < d) : ℝ :=
  signedFacet 0 (gain d (.inl (rootLeaf d)) (.inr (root hd)))

private theorem inputPair_ge {d : ℕ} (hd : 0 < d) : -2 ≤ inputPair hd := by
  have hf := (signedFacet 0).le_opNorm (gain d (.inl (rootLeaf d)) (.inr (root hd)))
  rw [norm_signedFacet, one_mul, Real.norm_eq_abs] at hf
  exact (abs_le.mp (hf.trans (gain_spoke_cap _ _))).1

private def weightSum (d : ℕ) : ℝ := ∑ k : Occurrence d, ‖ray k‖

private theorem weightSum_eq (d : ℕ) :
    weightSum d = 1 + (1 + Real.sqrt 2) * ∑ p : Fresh d, weight p.val := by
  unfold weightSum
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [occurrence_mass, Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_nsmul,
    Fintype.sum_bool, weight_append_bit, multiplier, mul_one]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

private def freshConsEquiv (d : ℕ) : Option (Bool × Fresh d) ≃ Fresh (d + 1) where
  toFun
    | none => ⟨[], by simp⟩
    | some (b, p) => ⟨b :: p.val, by simp [p.property]⟩
  invFun
    | ⟨[], _⟩ => none
    | ⟨b :: p, hp⟩ => some (b, ⟨p, by simpa using hp⟩)
  left_inv := by rintro (_ | ⟨b, p⟩) <;> rfl
  right_inv := by
    rintro ⟨p, hp⟩
    cases p <;> rfl

private theorem sumFresh_succ (d : ℕ) :
    (∑ p : Fresh (d + 1), weight p.val) =
      1 + (1 + Real.sqrt 2) * ∑ p : Fresh d, weight p.val := by
  rw [← (freshConsEquiv d).sum_comp, Fintype.sum_option, Fintype.sum_prod_type,
    Fintype.sum_bool]
  have hnone : ((freshConsEquiv d) none).val = [] := rfl
  have hsome (b : Bool) (p : Fresh d) :
      ((freshConsEquiv d) (some (b, p))).val = b :: p.val := rfl
  simp only [hnone, hsome, weight_cons, weight_nil, multiplier, one_mul, ← Finset.mul_sum]
  ring

private theorem weightSum_geom (d : ℕ) :
    weightSum d = ∑ i ∈ Finset.range (d + 1), (1 + Real.sqrt 2) ^ i := by
  induction d with
  | zero =>
    rw [weightSum_eq]
    have : IsEmpty (Fresh 0) := ⟨fun p => Nat.not_lt_zero _ p.property⟩
    simp
  | succ d ih =>
    have hs : (∑ i ∈ Finset.range (d + 1 + 1), (1 + Real.sqrt 2) ^ i) =
        1 + (1 + Real.sqrt 2) * ∑ i ∈ Finset.range (d + 1), (1 + Real.sqrt 2) ^ i := by
      rw [Finset.sum_range_succ']
      simp only [pow_succ, pow_zero, ← Finset.sum_mul]
      ring
    rw [weightSum_eq, sumFresh_succ, ← weightSum_eq, ih, hs]

private theorem pairing_eq {d : ℕ} (hd : 0 < d) :
    pairing (flow hd) (gain d) = lambda * weightSum d - (lambda - inputPair hd) := by
  rw [flow, ofOccurrences_pairing _ _ _ _ (gain_skew d), Fintype.sum_sum_type,
    Fintype.sum_prod_type, weightSum_eq]
  simp only [source, target]
  simp only [occurrence_pair]
  simp only [ray, inputPair, Fintype.sum_bool, weight_append_bit, multiplier, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_nsmul]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hh : ∑ p : Fresh d, weight p.val * Real.sqrt 2 =
      Real.sqrt 2 * ∑ p : Fresh d, weight p.val := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  rw [hh]
  ring

private theorem occurrence_unique {d : ℕ} (hd : 0 < d) (htwo : 2 ≤ d)
    (k l : Occurrence d)
    (h : (source k = source l ∧ target hd k = target hd l) ∨
      (source k = target hd l ∧ target hd k = source l)) : k = l := by
  have hcross (p : Fresh d) (b : Bool)
      (hstart : (Sum.inl (rootLeaf d) : Vertex d) = child p b)
      (hend : root hd = p) : False := by
    subst p
    have hz : ((root hd).val ++ [b]).length < d := by simp [root]; omega
    unfold child at hstart
    rw [dite_eq_left hz] at hstart
    cases hstart
  rcases k with ⟨⟩ | ⟨p, b⟩ <;> rcases l with ⟨⟩ | ⟨q, c⟩
  · rfl
  · rcases h with ⟨he, _⟩ | ⟨hs, ht⟩
    · cases he
    · exact (hcross q c hs (Sum.inr.inj ht)).elim
  · rcases h with ⟨he, _⟩ | ⟨hs, ht⟩
    · cases he
    · exact (hcross p b ht.symm (Sum.inr.inj hs.symm)).elim
  · rcases h with ⟨_, ht⟩ | ⟨hs, ht⟩
    · have he : p.val ++ [b] = q.val ++ [c] := by
        simpa only [target, childPath_child] using congrArg childPath ht
      obtain ⟨hp, hb⟩ := append_bit_injective he
      exact congrArg Sum.inr (Prod.ext (Subtype.ext hp) hb)
    · have hp : p.val = q.val ++ [c] := (inr_eq_child q p c).mp hs
      have hq : q.val = p.val ++ [b] := (inr_eq_child p q b).mp ht.symm
      have hp' := congrArg List.length hp
      have hq' := congrArg List.length hq
      simp at hp' hq'
      omega

private theorem flow_mass_eq {d : ℕ} (hd : 0 < d) (htwo : 2 ≤ d) :
    mass (flow hd) = weightSum d := by
  let E (k : Occurrence d) := elementary (source k) (target hd k) (ray k)
  have hst (k : Occurrence d) : source k ≠ target hd k := (occurrence_adj hd k).ne
  have hs (k : Occurrence d) (i j : Vertex d) (hne : E k i j ≠ 0) :
      (i = source k ∧ j = target hd k) ∨ (i = target hd k ∧ j = source k) := by
    by_contra h
    have ha : ¬(i = source k ∧ j = target hd k) := fun ha => h (Or.inl ha)
    have hb : ¬(i = target hd k ∧ j = source k) := fun hb => h (Or.inr hb)
    exact hne (by simp only [E, elementary, ← ite_and, ha, hb, ite_false, sub_zero])
  have huniq (i j : Vertex d) (k l : Occurrence d)
      (hk : E k i j ≠ 0) (hl : E l i j ≠ 0) : k = l := by
    apply occurrence_unique hd htwo
    rcases hs k i j hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hs l _ _ hl
    · rcases hs l _ _ hl with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inr ⟨h₂, h₁⟩
      · exact Or.inl ⟨h₂, h₁⟩
  have hnorm (i j : Vertex d) :
      ‖∑ k : Occurrence d, E k i j‖ = ∑ k : Occurrence d, ‖E k i j‖ := by
    by_cases h : ∃ k, E k i j ≠ 0
    · obtain ⟨k, hk⟩ := h
      have hz (l : Occurrence d) (_ : l ∈ Finset.univ) (hkl : l ≠ k) : E l i j = 0 := by
        by_contra hne
        exact hkl (huniq i j l k hne hk)
      rw [Finset.sum_eq_single k hz (by simp)]
      rw [Finset.sum_eq_single k (fun l hl hkl => by rw [hz l hl hkl, norm_zero]) (by simp)]
    · push Not at h
      simp [h]
  have helem (k : Occurrence d) : mass (E k) = ‖ray k‖ := by
    have he (i j : Vertex d) : ‖E k i j‖ =
        (if i = source k then if j = target hd k then ‖ray k‖ else 0 else 0) +
        (if i = target hd k then if j = source k then ‖ray k‖ else 0 else 0) := by
      by_cases ha : i = source k ∧ j = target hd k
      · obtain ⟨rfl, rfl⟩ := ha
        simp [E, elementary, hst k]
      · by_cases hb : i = target hd k ∧ j = source k
        · obtain ⟨rfl, rfl⟩ := hb
          simp [E, elementary, (hst k).symm]
        · simp only [E, elementary, ← ite_and, ha, hb, ite_false, sub_zero, norm_zero, zero_add]
    unfold mass
    simp_rw [he, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_const_zero]
    simp
  calc
    mass (flow hd) =
        (∑ i : Vertex d, ∑ j : Vertex d, ∑ k : Occurrence d, ‖E k i j‖) / 2 := by
      simp only [mass, flow, ofOccurrences, ← hnorm, E]
    _ = ∑ k : Occurrence d, mass (E k) := by
      simp only [mass, div_eq_mul_inv, Finset.sum_mul]
      calc
        _ = ∑ i : Vertex d, ∑ k : Occurrence d, ∑ j : Vertex d,
            ‖E k i j‖ * (2 : ℝ)⁻¹ := by
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = weightSum d := by simp only [helem, weightSum]

private theorem weightSum_ge (d : ℕ) : (d : ℝ) + 1 ≤ weightSum d := by
  rw [weightSum_geom]
  have ht : (1 : ℝ) ≤ 1 + Real.sqrt 2 := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  calc
    (d : ℝ) + 1 = ∑ _i ∈ Finset.range (d + 1), (1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => one_le_pow₀ ht

/-- The binary witness and coordinate-line transfer cross every nonnegative threshold
strictly below the limiting constant. -/
theorem exists_chordal_above {R : ℝ} (hR : 0 ≤ R) (h : R < lambda) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (g : V → V → OctagonPlane),
      G.IsChordal ∧ Skew g ∧
      (∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z → ‖holonomy g x y z‖ ≤ 1) ∧
      ∀ u : V → OctagonPlane, ∃ x y, G.Adj x y ∧ R < ‖residual g u x y‖ := by
  obtain ⟨a, ha⟩ := exists_nat_gt ((lambda + 2) / (lambda - R))
  let d := a + 2
  have htwo : 2 ≤ d := by omega
  have hd : 0 < d := by omega
  have hmass := flow_mass_eq hd htwo
  have hscale : lambda + 2 < (lambda - R) * weightSum d := by
    have h₁ := (div_lt_iff₀ (sub_pos.mpr h)).mp ha
    have h₂ : (a : ℝ) ≤ weightSum d := by
      have := weightSum_ge d
      dsimp [d] at this
      push_cast at this
      linarith
    exact h₁.trans_le (by simpa only [mul_comm] using
      mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr h.le))
  have hN : R * weightSum d < pairing (flow hd) (gain d) := by
    rw [pairing_eq]
    nlinarith only [hscale, inputPair_ge hd]
  have hNM : R * mass (flow hd) < pairing (flow hd) (gain d) := by
    rwa [hmass]
  have hM : 0 < mass (flow hd) := by
    rw [hmass]
    exact (show 0 < (d : ℝ) + 1 by positivity).trans_le (weightSum_ge d)
  let T := graph d
  let g := gain d
  let phi := flow hd
  have hsk : Skew phi := ofOccurrences_skew _ _ _
  have hsupp : Supported T phi :=
    ofOccurrences_supported _ _ _ (fun k _ => occurrence_adj hd k)
  have hold : T.IsClique (Set.range (Sum.inl : Leaf d → Vertex d)) := old_clique d
  have hrat := (lt_div_iff₀ hM).mpr hNM
  obtain ⟨n, hn⟩ := SimpleGraph.PinnedWordCopy.exists_wordLength_strict
    (s := Fintype.card (Leaf d)) Fintype.card_pos hM hR hrat
  let W := SimpleGraph.PinnedWordCopy.Vertex (Leaf d) (Fresh d) n
  let H := SimpleGraph.PinnedWordCopy.graph (n := n) T
  let b := SimpleGraph.PinnedWordCopy.gain (n := n) g
  let core : SimpleGraph.PinnedWordCopy.Word (Leaf d) (n + 1) ↪ W :=
    ⟨Sum.inl, Sum.inl_injective⟩
  have hnorm := SimpleGraph.PinnedWordCopy.normalized_gain (n := n) T hold g (gain_skew d)
    (gain_old_cap (d := d)) (fun x y z hxyz => gain_triangle_cap x y z hxyz.1 hxyz.2.1 hxyz.2.2)
  refine ⟨W, inferInstance, H, b, SimpleGraph.PinnedWordCopy.isChordal_graph (graph_chordal d) hold,
    hnorm.1, fun x y z hxy hyz hxz => hnorm.2.2 x y z ⟨hxy, hyz, hxz⟩, ?_⟩
  intro u
  by_contra! hu
  apply (not_le_of_gt hn)
  apply SimpleGraph.PinnedWordCopy.residual_cap_ge_pinned_flow (T := T) (G := H) g b core
    SimpleGraph.PinnedWordCopy.copy (fun _ _ => rfl)
  · exact fun w v hwv => hwv
  · exact hnorm.2.1
  · exact hsk
  · exact flow_old_zero hd
  · exact flow_balance hd
  · intro l i j hij
    have he : T.Adj i j := by
      by_contra hno
      exact hij (hsupp i j hno)
    exact ⟨he, (SimpleGraph.PinnedWordCopy.copy_adj_iff T hold l i j).mpr he,
      SimpleGraph.PinnedWordCopy.gain_copy g (gain_skew d) l i j⟩
  · exact hM
  · exact hR
  · exact hu

end

end OctagonReconstruction.BinaryTree
