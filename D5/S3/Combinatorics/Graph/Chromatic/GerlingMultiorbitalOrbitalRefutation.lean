/- GID: D5/S3/Combinatorics/Graph/Chromatic/GerlingMultiorbitalOrbitalRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Chromatic/GerlingMultiorbitalOrbitalRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Star, mathlib/module/Mathlib.GroupTheory.SpecificGroups.Cyclic]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/Chromatic/GerlingMultiorbitalOrbitalRefutation.claim; result=D5/S3/Combinatorics/Graph/Chromatic/GerlingMultiorbitalOrbitalRefutation.result; claim=D5/S3/Combinatorics/Graph/Chromatic/GerlingMultiorbitalOrbitalRefutation.claim
   digest: Faithful C20 actions on a 56-vertex star have equal multiorbital and unequal orbital polynomials. -/

import D5.S3.Combinatorics.Graph.Chromatic.GerlingMultiorbitalCompletenessRefutation
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Fintype.Sigma

/-! Gerling's converse question for the single full-group multiorbital polynomial. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Chromatic.GerlingMultiorbitalOrbitalRefutation

open GerlingMultiorbitalCompletenessRefutation
open Finset Polynomial

/-- The orbital average over the full acting group in Gerling's Definition 3.8. -/
noncomputable def orbital {G : Type} [Group G] [Fintype G] {n : ℕ}
    (A : GraphAction G n) : Bivariate :=
  C (C ((Fintype.card G : ℚ)⁻¹)) * ∑ g : G, cyclePolynomial A.edges (A.action g)

/-- The converse in the introduction and conclusion of arXiv:2609.01866v5.
Finite vertex sets are labeled by `Fin n` and undirected edges are listed once. -/
def claim : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (n m : ℕ)
    (A : GraphAction G n) (B : GraphAction G m),
    Function.Injective A.action → Function.Injective B.action →
    multiorbital A = multiorbital B → orbital A = orbital B

private def starEdges (n : ℕ) : Finset (Edge (Fin (n + 1))) :=
  univ.image fun i : Fin n => (0, i.succ)

private theorem starEdges_ordered (n : ℕ) :
    ∀ e ∈ starEdges n, e.1 < e.2 := by
  intro e he
  obtain ⟨i, _, rfl⟩ := mem_image.mp he
  exact Fin.succ_pos i

private theorem graph_starEdges (n : ℕ) :
    graph (starEdges n) = SimpleGraph.starGraph 0 := by
  ext u v
  simp only [graph, SimpleGraph.fromRel, SimpleGraph.starGraph_adj, starEdges,
    mem_image, mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨hn, ⟨i, rfl, _⟩ | ⟨i, rfl, _⟩⟩
    · exact ⟨hn, Or.inl rfl⟩
    · exact ⟨hn, Or.inr rfl⟩
  · rintro ⟨hn, rfl | rfl⟩
    · exact ⟨hn, Or.inl ⟨v.pred (Ne.symm hn), rfl, Fin.succ_pred _ _⟩⟩
    · exact ⟨hn, Or.inr ⟨u.pred hn, rfl, Fin.succ_pred _ _⟩⟩

private theorem star_palette {n x y : ℕ} (f : Fin (n + 1) → Fin x) :
    Palette y (starEdges n) f ↔
      ∀ v, v ≠ 0 → (f 0).val < y → f v ≠ f 0 := by
  change (∀ e ∈ starEdges n, ¬ (f e.1 = f e.2 ∧ (f e.1).val < y)) ↔ _
  constructor
  · intro h v hv hc hf
    exact h (0, v) (mem_image.mpr ⟨v.pred hv, mem_univ _, by simp⟩) ⟨hf.symm, hc⟩
  · intro h e he
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    exact fun hb => h i.succ (Fin.succ_ne_zero i) hb.2 hb.1.symm

abbrev Cyclic20 := Multiplicative (ZMod 20)

private def blocks (second : Bool) : List ℕ :=
  if second then List.replicate 15 2 ++ [5, 20]
  else List.replicate 6 1 ++ List.replicate 2 2 ++ List.replicate 5 4 ++ [5, 5, 5, 10]

/-- Locate the start and length of the block containing a vertex. -/
private def blockAt (v : ℕ) (start : ℕ) : List ℕ → ℕ × ℕ
  | [] => (v, 1)
  | len :: rest =>
      if v < start + len then (start, len) else blockAt v (start + len) rest

private def block (second : Bool) (v : Fin 56) : ℕ × ℕ :=
  blockAt v.val 0 (1 :: blocks second)

private def rotate (second : Bool) (k : ℕ) (v : Fin 56) : Fin 56 :=
  let (start, len) := block second v
  ⟨(start + (v.val - start + k) % len) % 56, Nat.mod_lt _ (by decide)⟩

private def rotation (second : Bool) (g : Cyclic20) : Fin 56 → Fin 56 :=
  rotate second (Multiplicative.toAdd g).val

set_option maxRecDepth 8192 in
private theorem rotate_zero (second : Bool) : ∀ v : Fin 56, rotate second 0 v = v := by
  cases second <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rotation_mul (second : Bool) (a b : Cyclic20) (v : Fin 56) :
    rotation second (a * b) v = rotation second a (rotation second b v) := by
  have cert (s : Bool) (i : Fin 20) :
      ∀ j : Fin 20, ∀ w : Fin 56,
        rotate s ((i.val + j.val) % 20) w = rotate s i.val (rotate s j.val w) := by
    cases s <;> fin_cases i <;> decide +kernel
  exact cert second (Multiplicative.toAdd a) (Multiplicative.toAdd b) v

private def representation (second : Bool) : Cyclic20 →* Equiv.Perm (Fin 56) where
  toFun g :=
    { toFun := rotation second g
      invFun := rotation second g⁻¹
      left_inv := fun v => by rw [← rotation_mul, inv_mul_cancel]; exact rotate_zero second v
      right_inv := fun v => by rw [← rotation_mul, mul_inv_cancel]; exact rotate_zero second v }
  map_one' := Equiv.ext (rotate_zero second)
  map_mul' a b := Equiv.ext (rotation_mul second a b)

private theorem rotation_center (second : Bool) (g : Cyclic20) :
    representation second g 0 = 0 := by
  change rotate second (Multiplicative.toAdd g).val 0 = 0
  cases second <;> exact Fin.ext (by simp [rotate, block, blockAt, Nat.mod_one])

private def action (second : Bool) : GraphAction Cyclic20 56 where
  edges := starEdges 55
  ordered := starEdges_ordered 55
  action := representation second
  preserves g u v := by
    rw [graph_starEdges]
    have h₀ : ∀ w, representation second g w = 0 ↔ w = 0 := by
      intro w
      exact ⟨fun h => (representation second g).injective (h.trans (rotation_center second g).symm),
        fun h => h ▸ rotation_center second g⟩
    simp [SimpleGraph.starGraph_adj, h₀]

set_option maxRecDepth 8192 in
private theorem faithful (second : Bool) : Function.Injective (action second).action := by
  have cert (s : Bool) : ∀ i j : Fin 20,
      (∀ v ∈ ({11, 31, 46} : Finset (Fin 56)), rotate s i.val v = rotate s j.val v) →
        i = j := by
    cases s <;> decide +kernel
  intro g h he
  exact cert second (Multiplicative.toAdd g) (Multiplicative.toAdd h)
    (fun v _ => DFunLike.congr_fun he v)

private def representative (second : Bool) (g : Cyclic20) (v : Fin 56) : Fin 56 :=
  let (start, len) := block second v
  ⟨(start + (v.val - start) % Nat.gcd len (Multiplicative.toAdd g).val) % 56,
    Nat.mod_lt _ (by decide)⟩

private abbrev LeafCycles (second : Bool) (g : Cyclic20) :=
  {v : Fin 56 // representative second g v = v ∧ v ≠ 0}

private def leafCycleCount (second : Bool) (g : Cyclic20) : ℕ :=
  match 20 / Nat.gcd 20 (Multiplicative.toAdd g).val with
  | 1 => 55
  | 2 => 45
  | 4 => if second then 25 else 33
  | 5 => 35
  | 10 => if second then 33 else 25
  | _ => 17

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem representative_cert (second : Bool) (k : Fin 20) :
    (∀ v : Fin 56,
      (representative second k v = 0 ↔ v = 0) ∧
      representative second k (rotate second k.val v) = representative second k v ∧
      representative second k (representative second k v) = representative second k v ∧
      ∃ j : Fin 20, rotate second ((k.val * j.val) % 20) v = representative second k v) ∧
    Fintype.card (LeafCycles second k) = leafCycleCount second k := by
  cases second <;> fin_cases k <;> decide +kernel

private theorem power_rotate (second : Bool) (g : Cyclic20) (j : ℕ) (v : Fin 56) :
    (representation second g ^ j) v =
      rotate second (((Multiplicative.toAdd g).val * j) % 20) v := by
  rw [← map_pow]
  change rotate second (Multiplicative.toAdd (g ^ j)).val v = _
  rw [toAdd_pow, nsmul_eq_mul, ZMod.val_mul]
  simp [Nat.mul_comm, Nat.mod_mul_mod]

private noncomputable def starPolynomial (m : ℕ) : Bivariate :=
  (X - C X) * X ^ m + C X * (X - 1) ^ m

private abbrev LeafColor {x : ℕ} (y : ℕ) (c : Fin x) :=
  {a : Fin x // c.val < y → a ≠ c}

private theorem leaf_color_card {x y : ℕ} (c : Fin x) :
    Fintype.card (LeafColor y c) = if c.val < y then x - 1 else x := by
  classical
  split_ifs with h
  · have eq : (fun a : Fin x => c.val < y → a ≠ c) = (fun a => ¬ a = c) := by
      funext a
      simp [h]
    change Fintype.card {a : Fin x // c.val < y → a ≠ c} = _
    rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun a => iff_of_eq (congrFun eq a))),
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  · have eq : (fun a : Fin x => c.val < y → a ≠ c) = (fun _ => True) := by
      funext a
      simp [h]
    change Fintype.card {a : Fin x // c.val < y → a ≠ c} = _
    rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun a => iff_of_eq (congrFun eq a))),
      Fintype.card_subtype_true, Fintype.card_fin]

private theorem leafColors_heq {L : Type} {x y : ℕ} {c d : Fin x} (h : c = d)
    (f : L → LeafColor y c) (g : L → LeafColor y d)
    (hfg : ∀ v, (f v).val = (g v).val) : HEq f g := by
  subst d
  exact heq_of_eq (funext fun v => Subtype.ext (hfg v))

private noncomputable def coloringEquiv (second : Bool) (g : Cyclic20) (x y : ℕ) :
    {f : Fin 56 → Fin x // Palette y (starEdges 55) f ∧
      ∀ v, f (representation second g v) = f v} ≃
    (Σ c : Fin x, LeafCycles second g → LeafColor y c) := by
  let q := representative second g
  have cert := (representative_cert second (Multiplicative.toAdd g)).1
  have fixed (f : Fin 56 → Fin x) (hf : ∀ v, f (representation second g v) = f v)
      (v : Fin 56) : f (q v) = f v := by
    obtain ⟨j, hj⟩ := (cert v).2.2.2
    have hr : (representation second g ^ j.val) v = q v :=
      (power_rotate second g j.val v).trans hj
    rw [← hr]
    generalize j.val = t
    induction t with
    | zero => rfl
    | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, hf, ih]
  have intoLeaf (v : Fin 56) (hv : v ≠ 0) : q v ∈
      {w : Fin 56 | q w = w ∧ w ≠ 0} :=
    ⟨(cert v).2.2.1, fun h => hv ((cert v).1.mp h)⟩
  let expand (c : Fin x) (f : LeafCycles second g → LeafColor y c) (v : Fin 56) : Fin x :=
    if h : v = 0 then c else (f ⟨q v, intoLeaf v h⟩).val
  have expand_center (c : Fin x) (f : LeafCycles second g → LeafColor y c) :
      expand c f 0 = c := by simp [expand]
  let restrict (f : {f : Fin 56 → Fin x // Palette y (starEdges 55) f ∧
      ∀ v, f (representation second g v) = f v}) (v : LeafCycles second g) :
      LeafColor y (f.val 0) :=
    ⟨f.val v, star_palette f.val |>.mp f.property.1 v v.property.2⟩
  refine
    { toFun := fun f => ⟨f.val 0, restrict f⟩
      invFun := fun ⟨c, f⟩ => ⟨expand c f, star_palette _ |>.mpr ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro v hv
    rw [expand_center, show expand c f v = (f ⟨q v, intoLeaf v hv⟩).val by simp [expand, hv]]
    exact (f _).property
  · intro v
    by_cases hv : v = 0
    · subst v
      rw [rotation_center]
    · have hg : representation second g v ≠ 0 := fun h =>
        hv ((representation second g).injective (h.trans (rotation_center second g).symm))
      have he : q (representation second g v) = q v := (cert v).2.1
      simp only [expand, dite_eq_right hg, dite_eq_right hv]
      exact congrArg (fun r : LeafCycles second g => (f r).val) (Subtype.ext he)
  · intro f
    apply Subtype.ext
    funext v
    by_cases hv : v = 0
    · subst v
      exact expand_center (f.val 0) (restrict f)
    · simpa [expand, restrict, hv] using fixed f.val f.property.2 v
  · rintro ⟨c, f⟩
    apply Sigma.ext (expand_center c f)
    apply leafColors_heq (expand_center c f)
    intro v
    change expand c f v = (f v).val
    simp [expand, v.property.2, q, v.property.1]

private theorem count_fixed (second : Bool) (g : Cyclic20) (x y : ℕ) (hxy : y ≤ x) :
    fixedCount (starEdges 55) (representation second g) x y =
      (x - y) * x ^ leafCycleCount second g + y * (x - 1) ^ leafCycleCount second g := by
  classical
  have proper : Fintype.card {c : Fin x // c.val < y} = y := by
    let e : {c : Fin x // c.val < y} ≃ Fin y :=
      ⟨fun c => ⟨c.val.val, c.property⟩, fun c => ⟨Fin.castLE hxy c, c.isLt⟩,
        fun _ => rfl, fun _ => rfl⟩
    simpa only [Fintype.card_fin] using Fintype.card_congr e
  have improper : Fintype.card {c : Fin x // ¬ c.val < y} = x - y := by
    rw [Fintype.card_subtype_compl, proper, Fintype.card_fin]
  unfold fixedCount
  rw [← Fintype.card_subtype, Fintype.card_congr (coloringEquiv second g x y),
    Fintype.card_sigma]
  have card : Fintype.card (LeafCycles second g) = leafCycleCount second g :=
    (representative_cert second (Multiplicative.toAdd g)).2
  simp_rw [Fintype.card_fun, leaf_color_card, card, ite_pow]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    ← Fintype.card_subtype, ← Fintype.card_subtype, proper, improper]
  exact add_comm _ _

private theorem eval_starPolynomial (m x y : ℕ) :
    evaluate x y (starPolynomial m) =
      ((x : ℚ) - y) * (x : ℚ) ^ m + y * ((x : ℚ) - 1) ^ m := by
  simp [starPolynomial, evaluate]

private theorem quotient_polynomial (second : Bool) (g : Cyclic20) :
    cyclePolynomial (action second).edges ((action second).action g) =
      starPolynomial (leafCycleCount second g) := by
  apply evaluate_ext
  intro x y hxy
  change evaluate x y (cyclePolynomial (starEdges 55) (representation second g)) = _
  rw [evaluate_cyclePolynomial _ _ hxy, count_fixed _ _ _ _ hxy, eval_starPolynomial]
  by_cases hx : x = 0
  · subst x
    have : y = 0 := by omega
    subst y
    simp
  · simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hxy,
      Nat.cast_sub (show 1 ≤ x by omega), Nat.cast_one]

private def steps : Fin 6 → ℕ := ![20, 10, 5, 4, 2, 1]

private def member (h : Fin 6) (g : Cyclic20) : Prop :=
  steps h ∣ (Multiplicative.toAdd g).val

private instance (h : Fin 6) (g : Cyclic20) : Decidable (member h g) :=
  inferInstanceAs (Decidable (_ ∣ _))

private theorem member_mul (h : Fin 6) (a b : Cyclic20) :
    member h a → member h b → member h (a * b) := by
  change steps h ∣ (Multiplicative.toAdd a).val → steps h ∣ (Multiplicative.toAdd b).val → _
  intro ha hb
  change steps h ∣ ((Multiplicative.toAdd a + Multiplicative.toAdd b).val)
  rw [ZMod.val_add]
  exact (Nat.dvd_mod_iff (show steps h ∣ 20 by fin_cases h <;> decide)).mpr (Nat.dvd_add ha hb)

private theorem member_inv (h : Fin 6) (g : Cyclic20) : member h g → member h g⁻¹ := by
  intro hg
  change steps h ∣ (-Multiplicative.toAdd g).val
  rw [ZMod.neg_val']
  have hd : steps h ∣ 20 := by fin_cases h <;> decide
  exact (Nat.dvd_mod_iff hd).mpr (Nat.dvd_sub hd hg)

private def subgroup (h : Fin 6) : Subgroup Cyclic20 where
  carrier := {g | member h g}
  one_mem' := Nat.dvd_zero _
  mul_mem' := member_mul h _ _
  inv_mem' := member_inv h _

private instance (h : Fin 6) (g : Cyclic20) : Decidable (g ∈ subgroup h) :=
  inferInstanceAs (Decidable (member h g))

private def subgroupSize : Fin 6 → ℕ := ![1, 2, 4, 5, 10, 20]

set_option maxRecDepth 8192 in
private theorem subgroup_card (h : Fin 6) : Nat.card (subgroup h) = subgroupSize h := by
  rw [Nat.card_eq_fintype_card]
  fin_cases h <;> decide +kernel

private noncomputable def subgroupEquiv : Fin 6 ≃ Subgroup Cyclic20 :=
  Equiv.ofBijective subgroup ⟨by
    intro a b he
    have h := congrArg (fun H : Subgroup Cyclic20 => Nat.card H) he
    rw [subgroup_card, subgroup_card] at h
    exact (show ∀ i j : Fin 6, subgroupSize i = subgroupSize j → i = j by decide) a b h,
    by
      intro H
      have hd := H.card_subgroup_dvd_card
      rw [show Nat.card Cyclic20 = 20 from Nat.card_zmod 20] at hd
      have hle := Nat.le_of_dvd (by decide : 0 < 20) hd
      have cert : ∀ d : Fin 21, d.val ∣ 20 → ∃ h : Fin 6, subgroupSize h = d.val := by decide
      obtain ⟨h, hh⟩ := cert ⟨Nat.card H, by omega⟩ hd
      exact ⟨h, IsCyclic.subgroup_eq_iff_card_eq.mpr ((subgroup_card h).trans hh)⟩⟩

private def weight (g : Cyclic20) : ℚ :=
  ∑ h : Fin 6, if member h g then (subgroupSize h : ℚ)⁻¹ else 0

private noncomputable def scalar : ℚ →+* Bivariate :=
  (C : Polynomial ℚ →+* Bivariate).comp C

private theorem multiorbital_expansion (second : Bool) :
    multiorbital (action second) =
      ∑ g : Cyclic20, scalar (weight g) * starPolynomial (leafCycleCount second g) := by
  classical
  let : Fintype (Subgroup Cyclic20) := Fintype.ofInjective SetLike.coe SetLike.coe_injective
  unfold multiorbital
  rw [← Fintype.sum_equiv subgroupEquiv _ _ (fun _ => rfl)]
  simp_rw [show ∀ h : Fin 6, subgroupEquiv h = subgroup h from fun _ => rfl,
    subgroup_card, quotient_polynomial, Finset.mul_sum]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  simp only [weight, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro h _
  show (if member h g then _ else _) = _
  split_ifs <;> simp [scalar, *]

private theorem order_weight_collision :
    ∀ m : Fin 56,
      (∑ g : Cyclic20, if leafCycleCount false g = m.val then weight g else 0) =
        ∑ g : Cyclic20, if leafCycleCount true g = m.val then weight g else 0 := by
  decide +kernel

private theorem count_lt (second : Bool) (g : Cyclic20) : leafCycleCount second g < 56 := by
  unfold leafCycleCount
  split <;> first | decide | (split <;> decide)

private theorem multiorbital_eq : multiorbital (action false) = multiorbital (action true) := by
  have groupBy (second : Bool) : multiorbital (action second) =
      ∑ m : Fin 56, scalar (∑ g : Cyclic20,
        if leafCycleCount second g = m.val then weight g else 0) * starPolynomial m.val := by
    rw [multiorbital_expansion]
    simp_rw [map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    rw [Finset.sum_eq_single (⟨leafCycleCount second g, count_lt second g⟩ : Fin 56)]
    · simp
    · intro m _ hm
      have hn : leafCycleCount second g ≠ m.val := fun h => hm (Fin.ext h.symm)
      simp [hn]
    · simp
  rw [groupBy false, groupBy true]
  simp_rw [order_weight_collision]

private theorem evaluated_orbital (second : Bool) :
    evaluate 2 0 (orbital (action second)) =
      (20 : ℚ)⁻¹ * ∑ g : Cyclic20, 2 ^ (leafCycleCount second g + 1) := by
  have scalar_eval (r : ℚ) : evaluate 2 0 (C (C r)) = r := by
    simp [evaluate]
  have star_eval (m : ℕ) : evaluate 2 0 (starPolynomial m) = (2 : ℚ) ^ (m + 1) := by
    rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by rfl,
      show (0 : ℚ) = ((0 : ℕ) : ℚ) by rfl, eval_starPolynomial]
    simp [pow_succ']
  simp only [orbital, map_mul, scalar_eval, map_sum, quotient_polynomial, star_eval]
  rfl

private theorem orbital_gap :
    evaluate 2 0 (orbital (action false)) - evaluate 2 0 (orbital (action true)) =
      -1711276032 := by
  rw [evaluated_orbital, evaluated_orbital]
  decide +kernel

private theorem actions_nonisomorphic : ¬ ActionIso (action false) (action true) := by
  rintro ⟨e, he⟩
  let g : Cyclic20 := Multiplicative.ofAdd 1
  let eFix : {v : Fin 56 // rotation false g v = v} ≃
      {v : Fin 56 // rotation true g v = v} :=
    e.toEquiv.subtypeEquiv fun v => by
      change (action false).action g v = v ↔ (action true).action g (e v) = e v
      rw [← he]
      exact e.toEquiv.injective.eq_iff.symm
  have h := Fintype.card_congr eFix
  have hA : Fintype.card {v : Fin 56 // rotation false g v = v} = 7 := by decide +kernel
  have hB : Fintype.card {v : Fin 56 // rotation true g v = v} = 1 := by decide +kernel
  rw [hA, hB] at h
  omega

/-- A checkable collision on a common 56-vertex star, including its orbital readout. -/
structure StarCounterexample where
  first : GraphAction Cyclic20 56
  second : GraphAction Cyclic20 56
  first_star : graph first.edges = SimpleGraph.starGraph 0
  second_star : graph second.edges = SimpleGraph.starGraph 0
  first_faithful : Function.Injective first.action
  second_faithful : Function.Injective second.action
  multiorbital_eq : multiorbital first = multiorbital second
  orbital_gap : evaluate 2 0 (orbital first) - evaluate 2 0 (orbital second) = -1711276032
  nonisomorphic : ¬ ActionIso first second

/-- The two actions obtained by rotating the specified leaf blocks. -/
def counterexample : StarCounterexample where
  first := action false
  second := action true
  first_star := graph_starEdges 55
  second_star := graph_starEdges 55
  first_faithful := faithful false
  second_faithful := faithful true
  multiorbital_eq := multiorbital_eq
  orbital_gap := orbital_gap
  nonisomorphic := actions_nonisomorphic

/-- The named implication fails for the two faithful actions on the same star. -/
theorem result : ¬ claim := by
  intro h
  let w := counterexample
  have he := h Cyclic20 56 56 w.first w.second
    w.first_faithful w.second_faithful w.multiorbital_eq
  have gap := w.orbital_gap
  rw [he, sub_self] at gap
  norm_num at gap

end D5.S3.Combinatorics.Graph.Chromatic.GerlingMultiorbitalOrbitalRefutation
