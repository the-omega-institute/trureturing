/- GID: D5/S3/Combinatorics/Graph/ZeroForcing/GreatestTreeObstruction
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/ZeroForcing/GreatestTreeObstruction
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Algebra.Polynomial.BigOperators]
   utility: none
   digest: Coefficientwise domination among trees with a fixed order and leaf count. -/

import D5.S3.Combinatorics.Graph.LinearForests.TreePathCuts
import D5.S3.Combinatorics.Graph.ZeroForcing.CrossingSmallestOrder
import D5.S3.Combinatorics.Graph.ZeroForcing.SpiderConnectedForcing
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import OmegaBuild.Commands

/-! Coefficientwise domination for the connected zero forcing polynomial of a tree. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.ZeroForcing.GreatestTreeObstruction

open SimpleGraph Finset Polynomial
open ConnectedForcingCrossingRefutation
open D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThree

/-- At the stated threshold, every tree admits a competitor with a larger coefficient. -/
def claim : Prop :=
  ∀ (p n : ℕ), 5 ≤ p → p * p.choose 2 + 1 ≤ n →
    ∀ (V : Type) [Fintype V] (T : SimpleGraph V),
      T.IsTree → Fintype.card V = n → leafCount T = p →
      ∃ (W : Type) (_ : Fintype W) (U : SimpleGraph W),
        U.IsTree ∧ Fintype.card W = n ∧ leafCount U = p ∧
          ∃ i : ℕ, coefficient T i < coefficient U i

private theorem spider_coefficient_at_leaves {p : ℕ} (h : Fin p → ℕ)
    (hp : 3 ≤ p) (hpos : ∀ j, 0 < h j) :
    coefficient (SpiderConnectedForcing.spider h) p = p := by
  rw [SpiderConnectedForcing.result hp hpos, coeff_X_pow_mul', Nat.sub_self,
    ite_eq_left (show p ≤ p from le_rfl), coeff_add, coeff_X_mul_zero, zero_add, finsetSum_coeff]
  have hgeom (t : Fin p) :
      (∑ e ∈ Finset.range (h t), (X : ℕ[X]) ^ e).coeff 0 = 1 := by
    rw [finsetSum_coeff, Finset.sum_eq_single 0]
    · simp
    · intro e _ he
      simp [coeff_X_pow, Ne.symm he]
    · intro hzero
      exact (hzero (Finset.mem_range.mpr (hpos t))).elim
  simp [coeff_zero_prod, hgeom]

private theorem sum_split_two {p : ℕ} (a : Fin p → ℕ) {i j : Fin p} (hij : i ≠ j) :
    (∑ t, a t) = a i + a j + ∑ t ∈ (univ.erase i).erase j, a t := by
  rw [add_assoc, add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩),
    add_sum_erase _ _ (mem_univ i)]

private theorem prod_split_two {p : ℕ} (a : Fin p → ℕ) {i j : Fin p} (hij : i ≠ j) :
    (∏ t, a t) = a i * a j * ∏ t ∈ (univ.erase i).erase j, a t := by
  rw [mul_assoc, mul_prod_erase _ _ (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩),
    mul_prod_erase _ _ (mem_univ i)]

/-- A maximal positive integer product under a sum budget uses the full budget,
and its factors differ by at most one. -/
private theorem exists_balanced_product {p L : ℕ} (hp : 0 < p) (hL : p ≤ L) :
    ∃ a : Fin p → ℕ, (∀ i, 0 < a i) ∧ (∑ i, a i) = L ∧
      (∀ i j, a i ≤ a j + 1) ∧
      ∀ b : Fin p → ℕ, (∀ i, 0 < b i) → (∑ i, b i) ≤ L → (∏ i, b i) ≤ ∏ i, a i := by
  classical
  let budget := (Fintype.piFinset fun _ : Fin p => range (L + 1)).filter
    fun a => (∀ i, 0 < a i) ∧ (∑ i, a i) ≤ L
  have hb (a : Fin p → ℕ) :
      a ∈ budget ↔ (∀ i, 0 < a i) ∧ (∑ i, a i) ≤ L := by
    simp only [budget, mem_filter, Fintype.mem_piFinset, mem_range]
    refine ⟨And.right, fun ha => ⟨fun i => ?_, ha⟩⟩
    have hi := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  have hnonempty : budget.Nonempty := ⟨fun _ => 1, (hb _).mpr ⟨by simp, by simpa⟩⟩
  obtain ⟨a, ha, hmax⟩ := exists_max_image budget (fun a => ∏ i, a i) hnonempty
  have hapos := ((hb a).mp ha).1
  have hasum := ((hb a).mp ha).2
  refine ⟨a, hapos, le_antisymm hasum ?_, ?_, fun b hbp hbs => hmax b ((hb b).mpr ⟨hbp, hbs⟩)⟩
  · by_contra! hlt
    let i : Fin p := ⟨0, hp⟩
    let b := Function.update a i (a i + 1)
    have hb0 : b i = a i + 1 := by simp [b]
    have hbrest : ∀ t ∈ univ.erase i, b t = a t := by
      intro t ht
      simp [b, (mem_erase.mp ht).1]
    have hbp (t : Fin p) : 0 < b t := by
      by_cases hti : t = i
      · subst t
        omega
      · rw [hbrest t (mem_erase.mpr ⟨hti, mem_univ t⟩)]
        exact hapos t
    have hbs : (∑ t, b t) ≤ L := by
      have hsum : (∑ t, b t) = (∑ t, a t) + 1 := by
        rw [← sum_erase_add univ b (mem_univ i), sum_congr rfl hbrest, hb0, ← add_assoc,
          sum_erase_add univ a (mem_univ i)]
      omega
    have hle := hmax b ((hb b).mpr ⟨hbp, hbs⟩)
    have hprod : 0 < ∏ t ∈ univ.erase i, a t := prod_pos fun t _ => hapos t
    rw [← mul_prod_erase univ b (mem_univ i), ← mul_prod_erase univ a (mem_univ i),
      prod_congr rfl hbrest, hb0] at hle
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (a i)) hprod)) hle
  · intro i j
    by_contra! hgap
    have hij : i ≠ j := by rintro rfl; omega
    let b := Function.update (Function.update a i (a i - 1)) j (a j + 1)
    have hbi : b i = a i - 1 := by simp [b, hij]
    have hbj : b j = a j + 1 := by simp [b]
    have hbrest : ∀ t ∈ (univ.erase i).erase j, b t = a t := by
      intro t ht
      simp [b, (mem_erase.mp ht).1, (mem_erase.mp (mem_erase.mp ht).2).1]
    have hbp (t : Fin p) : 0 < b t := by
      by_cases hti : t = i
      · subst t
        omega
      by_cases htj : t = j
      · subst t
        omega
      rw [hbrest t (mem_erase.mpr ⟨htj, mem_erase.mpr ⟨hti, mem_univ t⟩⟩)]
      exact hapos t
    have hbs : (∑ t, b t) ≤ L := by
      calc
        (∑ t, b t) = ∑ t, a t := by
          rw [sum_split_two b hij, sum_split_two a hij, sum_congr rfl hbrest, hbi, hbj]
          have hsum : a i - 1 + (a j + 1) = a i + a j := by omega
          rw [hsum]
        _ ≤ L := hasum
    have hle := hmax b ((hb b).mpr ⟨hbp, hbs⟩)
    rw [prod_split_two b hij, prod_split_two a hij, prod_congr rfl hbrest, hbi, hbj] at hle
    have hprod : 0 < ∏ t ∈ (univ.erase i).erase j, a t := prod_pos fun t _ => hapos t
    have hmul : a i * a j < (a i - 1) * (a j + 1) := by
      have hs : a i - 1 + 1 = a i := by omega
      calc
        a i * a j = (a i - 1) * a j + a j := by
          conv_lhs => rw [← hs]
          rw [add_mul, one_mul]
        _ < (a i - 1) * a j + (a i - 1) := Nat.add_lt_add_left (by omega) _
        _ = (a i - 1) * (a j + 1) := by rw [mul_add, mul_one]
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hmul hprod)) hle

/-- Deleting a vertex of an acyclic graph separates its distinct neighbours. -/
private theorem same_deleted_component_neighbors {V : Type*} {T : SimpleGraph V}
    (hT : T.IsAcyclic) {b x y : V} (hbx : T.Adj b x) (hby : T.Adj b y)
    (hxy : (T.induce ({b} : Set V)ᶜ).Reachable
      ⟨x, hbx.ne'⟩ ⟨y, hby.ne'⟩) : x = y := by
  obtain ⟨w, hw⟩ := hxy.exists_isPath
  let incl : (T.induce ({b} : Set V)ᶜ) →g T := ⟨Subtype.val, fun h => h⟩
  let q := w.map incl
  have hq : q.IsPath := hw.map Subtype.val_injective
  have hbq : b ∉ q.support := by
    simp only [q, Walk.support_map, List.mem_map]
    rintro ⟨u, _, hu⟩
    exact u.property (show u.val = b from hu)
  have hpath : (Walk.cons hbx q).IsPath := hq.cons hbq
  have hy : y ∈ (Walk.cons hbx q).support := (Walk.cons hbx q).end_mem_support
  simpa [Walk.snd_cons] using (hT.eq_snd_of_adj_start hpath hby hy).symm

/-- A branch vertex belongs to every connected zero forcing set in a tree. -/
private theorem branch_mem_connected_forcing {V : Type*} {T : SimpleGraph V}
    (hT : T.IsAcyclic) {S : Finset V} (hS : connectedForcing T S)
    {b : V} (hdeg : ∃ x y z : T.neighborSet b, x ≠ y ∧ x ≠ z ∧ y ≠ z) :
    b ∈ S := by
  classical
  by_contra hbs
  let C := ({b} : Set V)ᶜ
  have hincl : (S : Set V) ⊆ C := fun v hv he => hbs ((show v = b from he) ▸ hv)
  obtain ⟨seed⟩ := hS.1.nonempty
  let root : C := ⟨seed.val, hincl seed.property⟩
  let inComponent (v : V) : Prop := ∃ hv : v ∈ C, (T.induce C).Reachable root ⟨v, hv⟩
  have hstart (v : V) (hv : v ∈ S) : inComponent v :=
    ⟨hincl hv, (hS.1.preconnected seed ⟨v, hv⟩).map (T.induceHomOfLE hincl).toHom⟩
  have hstep {v w : V} (h : inComponent v) (hvw : T.Adj v w) (hw : w ≠ b) :
      inComponent w := by
    obtain ⟨hv, hr⟩ := h
    exact ⟨hw, hr.trans (show (T.induce C).Adj ⟨v, hv⟩ ⟨w, hw⟩ from hvw).reachable⟩
  have hunique {x y : T.neighborSet b} (hx : inComponent x) (hy : inComponent y) : x = y := by
    obtain ⟨_, hx⟩ := hx
    obtain ⟨_, hy⟩ := hy
    exact Subtype.ext (same_deleted_component_neighbors hT x.property y.property (hx.symm.trans hy))
  have houtside : ∃ x y : T.neighborSet b, x ≠ y ∧ ¬ inComponent x ∧ ¬ inComponent y := by
    obtain ⟨x, y, z, hxy, hxz, hyz⟩ := hdeg
    by_cases hx : inComponent x
    · exact ⟨y, z, hyz, fun hy => hxy (hunique hx hy), fun hz => hxz (hunique hx hz)⟩
    by_cases hy : inComponent y
    · exact ⟨x, z, hxz, hx, fun hz => hyz (hunique hy hz)⟩
    exact ⟨x, y, hxy, hx, hy⟩
  obtain ⟨x, y, hxy, hx, hy⟩ := houtside
  have hinvariant (v : V) (hv : Black T (S : Set V) v) : v = b ∨ inComponent v := by
    induction hv with
    | init hv => exact Or.inr (hstart _ hv)
    | @force u w hu huw hall ihu ihall =>
      by_cases hwb : w = b
      · exact Or.inl hwb
      right
      rcases ihu with rfl | hu'
      · exfalso
        have excluded (z : T.neighborSet u) (hz : ¬ inComponent z) (hzw : (z : V) ≠ w) : False :=
          (ihall z z.property hzw).elim z.property.ne' hz
        by_cases hxw : (x : V) = w
        · exact excluded y hy (fun hyw => hxy (Subtype.ext (hxw.trans hyw.symm)))
        · exact excluded x hx hxw
      · exact hstep hu' huw hwb
  exact (hinvariant x (hS.2 x)).elim x.property.ne' hx

private def PrefixLegal {p : ℕ} (f : Fin p → ℕ) : Prop :=
  ∀ i j, f i = 0 → f j = 0 → i = j

private def prefixChoices {p : ℕ} (c : Fin p → ℕ) : Finset (Fin p → ℕ) :=
  Fintype.piFinset fun i => range (c i)

open Classical in
private theorem prefix_count_bad_mul_le {p s : ℕ} (c : Fin p → ℕ)
    (hc : ∀ i, s ≤ c i) :
    s ^ 2 * ((prefixChoices c).filter fun f => ¬ PrefixLegal f).card ≤
      p.choose 2 * ∏ i, c i := by
  classical
  let pairs := (univ : Finset (Fin p)).powersetCard 2
  let fixed (J : Finset (Fin p)) :=
    Fintype.piFinset fun i => if i ∈ J then ({0} : Finset ℕ) else range (c i)
  have hsub : ((prefixChoices c).filter fun f => ¬ PrefixLegal f) ⊆ pairs.biUnion fixed := by
    intro f hf
    obtain ⟨hf, hn⟩ := mem_filter.mp hf
    unfold PrefixLegal at hn
    push Not at hn
    obtain ⟨i, j, hi, hj, hij⟩ := hn
    refine mem_biUnion.mpr ⟨{i, j}, ?_, ?_⟩
    · simp [pairs, mem_powersetCard, card_pair hij]
    · simp only [fixed, Fintype.mem_piFinset]
      intro t
      by_cases ht : t ∈ ({i, j} : Finset (Fin p))
      · rw [ite_eq_left ht, mem_singleton]
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact hi
        · exact hj
      · rw [ite_eq_right ht]
        exact Fintype.mem_piFinset.mp hf t
  have hfixed (J : Finset (Fin p)) (hJ : J ∈ pairs) :
      s ^ 2 * (fixed J).card ≤ ∏ i, c i := by
    obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hJ).2
    have hcard : (fixed {i, j}).card = ∏ t ∈ (univ.erase i).erase j, c t := by
      rw [Fintype.card_piFinset]
      let d (t : Fin p) := (if t ∈ ({i, j} : Finset (Fin p)) then ({0} : Finset ℕ)
        else range (c t)).card
      change (∏ t, d t) = _
      rw [prod_split_two d hij]
      simp only [d, mem_insert, mem_singleton, true_or, or_true, ite_true, card_singleton,
        one_mul]
      apply prod_congr rfl
      intro t ht
      have htj := (mem_erase.mp ht).1
      have hti := (mem_erase.mp (mem_erase.mp ht).2).1
      simp [hti, htj]
    rw [hcard, prod_split_two c hij, pow_two]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (hc i) (hc j))
  calc
    _ ≤ s ^ 2 * (pairs.biUnion fixed).card := Nat.mul_le_mul_left _ (card_le_card hsub)
    _ ≤ s ^ 2 * ∑ J ∈ pairs, (fixed J).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ J ∈ pairs, s ^ 2 * (fixed J).card := mul_sum _ _ _
    _ ≤ ∑ _ ∈ pairs, ∏ i, c i := sum_le_sum hfixed
    _ = _ := by simp [pairs, card_powersetCard]

open Classical in
private theorem balanced_prefix_choices_dominate {p n : ℕ} (hp : 5 ≤ p)
    (hn : p * p.choose 2 + 1 ≤ n) :
    ∃ c : Fin p → ℕ, (∀ j, 2 ≤ c j) ∧ (∑ j, c j) = n + p - 1 ∧
      (∀ i j, c i ≤ c j + 1) ∧
      ∀ a : Fin p → ℕ, (∀ j, 0 < a j) → (∑ j, a j) ≤ n + p - 2 →
        (∏ j, a j) < ((prefixChoices c).filter fun f => PrefixLegal f).card := by
  classical
  let B := p.choose 2
  let L := n + p - 2
  change p * B + 1 ≤ n at hn
  have hB : 0 < B := Nat.choose_pos (by omega)
  have hL : p ≤ L := by
    dsimp [L]
    have hBp : p ≤ p * B := Nat.le_mul_of_pos_right p hB
    omega
  obtain ⟨a, ha, hasum, habalance, hamax⟩ := exists_balanced_product (by omega) hL
  obtain ⟨i, -, hi⟩ := exists_min_image (univ : Finset (Fin p)) a
    ⟨⟨0, by omega⟩, mem_univ _⟩
  have hLlarge : p * (B + 1) ≤ L + 1 := by
    dsimp [L]
    rw [mul_add, mul_one]
    omega
  have hiB : B ≤ a i := by
    by_contra! hiB
    have hsum : (∑ j, a j) ≤ p * B := by
      calc
        _ ≤ ∑ _ : Fin p, B := sum_le_sum fun j _ => by have := habalance j i; omega
        _ = _ := by simp
    rw [hasum] at hsum
    change n + p - 2 ≤ p * B at hsum
    omega
  let c := Function.update a i (a i + 1)
  have hci : c i = a i + 1 := by simp [c]
  have hcrest (j : Fin p) (hj : j ≠ i) : c j = a j := by simp [c, hj]
  have hcsum : (∑ j, c j) = L + 1 := by
    have hrest : ∀ j ∈ univ.erase i, c j = a j :=
      fun j hj => hcrest j (mem_erase.mp hj).1
    rw [← sum_erase_add univ c (mem_univ i), sum_congr rfl hrest, hci, ← add_assoc,
      sum_erase_add univ a (mem_univ i), hasum]
  have hbnd (j : Fin p) : a i ≤ c j ∧ c j ≤ a i + 1 := by
    by_cases hj : j = i
    · subst j; omega
    · rw [hcrest j hj]
      exact ⟨hi j (mem_univ _), habalance j i⟩
  have hlarge : ∃ s, B + 1 ≤ s ∧ (∀ j, s ≤ c j) ∧ c i ≤ s + 1 := by
    by_cases hil : B + 1 ≤ a i
    · exact ⟨a i, hil, fun j => (hbnd j).1, (hbnd i).2⟩
    have hieq : a i = B := by omega
    refine ⟨B + 1, le_rfl, ?_, by omega⟩
    intro j
    by_cases hj : j = i
    · subst j; omega
    rw [hcrest j hj]
    by_contra! hjB
    have hb (t : Fin p) : a t ≤ B + 1 := by have := habalance t i; omega
    have hrest : (∑ t ∈ (univ.erase i).erase j, a t) ≤ (p - 2) * (B + 1) := by
      have hcard : ((univ.erase i).erase j).card = p - 2 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hj, mem_univ j⟩),
          card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
        omega
      calc
        _ ≤ ∑ _ ∈ (univ.erase i).erase j, (B + 1) := sum_le_sum fun t _ => hb t
        _ = _ := by simp [hcard]
    have hsplit := sum_split_two a (Ne.symm hj)
    rw [hasum] at hsplit
    have hmul : p * (B + 1) = (p - 2) * (B + 1) + 2 * (B + 1) := by
      rw [← add_mul, show p - 2 + 2 = p by omega]
    omega
  obtain ⟨s, hs, hsc, hsci⟩ := hlarge
  refine ⟨c, fun j => by have := hsc j; omega, by omega,
    fun j k => (hbnd j).2.trans (Nat.add_le_add_right (hbnd k).1 1), ?_⟩
  intro b hbp hbs
  apply (hamax b hbp hbs).trans_lt
  let R := ∏ j ∈ univ.erase i, c j
  let Q := ∏ j, c j
  let A := ((prefixChoices c).filter fun f => PrefixLegal f).card
  let D := ((prefixChoices c).filter fun f => ¬ PrefixLegal f).card
  have hQ : Q = c i * R := (mul_prod_erase univ c (mem_univ i)).symm
  have hA : A + D = Q := by
    have hcard : A + D = (prefixChoices c).card :=
      card_filter_add_card_filter_not (s := prefixChoices c) PrefixLegal
    rw [hcard]
    simp [prefixChoices, Q]
  have hR : 0 < R := prod_pos fun j _ => by have := hsc j; omega
  have hsmall : B * c i < s ^ 2 := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    calc
      _ ≤ t * (t + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ < _ := by nlinarith
  have hDR : D < R := by
    by_contra! hDR
    have hd := prefix_count_bad_mul_le c hsc
    change s ^ 2 * D ≤ B * Q at hd
    rw [hQ, ← mul_assoc] at hd
    exact (not_lt_of_ge ((Nat.mul_le_mul_left _ hDR).trans hd))
      (Nat.mul_lt_mul_of_pos_right hsmall hR)
  have haR : (∏ j, a j) = a i * R := by
    rw [← mul_prod_erase univ a (mem_univ i)]
    congr 1
    exact prod_congr rfl fun j hj => (hcrest j (mem_erase.mp hj).1).symm
  rw [hci, add_mul, one_mul, ← haR] at hQ
  change (∏ j, a j) < A
  omega

private def Branch {V : Type*} (T : SimpleGraph V) (b : V) : Prop :=
  ∃ x y z : T.neighborSet b, x ≠ y ∧ x ≠ z ∧ y ≠ z

private def branchCore {V : Type*} (T : SimpleGraph V) : Set V :=
  {v | ∃ b c, Branch T b ∧ Branch T c ∧ ∃ q : T.Path b c, v ∈ q.val.support}

private theorem mem_branchCore {V : Type*} {T : SimpleGraph V} {b : V} (hb : Branch T b) :
    b ∈ branchCore T := ⟨b, b, hb, hb, ⟨Walk.nil, by simp⟩, by simp⟩

private theorem path_support_subset_of_induce_connected {V : Type*}
    {T : SimpleGraph V} (hT : T.IsAcyclic) {S : Set V}
    (hS : (T.induce S).Connected) {b c : V} (hb : b ∈ S) (hc : c ∈ S)
    (q : T.Path b c) : ∀ v ∈ q.val.support, v ∈ S := by
  obtain ⟨w, hw⟩ := hS.exists_isPath ⟨b, hb⟩ ⟨c, hc⟩
  let incl : T.induce S →g T := ⟨Subtype.val, fun h => h⟩
  have heq : q.val = w.map incl :=
    congrArg Subtype.val ((hT.subsingleton_path b c).elim q ⟨_, hw.map Subtype.val_injective⟩)
  intro v hv
  rw [heq, Walk.support_map, List.mem_map] at hv
  obtain ⟨x, _, hx⟩ := hv
  exact (show x.val = v from hx) ▸ x.property

/-- Connected zero forcing sets contain all vertices of the paths between branch vertices. -/
private theorem branchCore_subset_connected_forcing {V : Type*} {T : SimpleGraph V}
    (hT : T.IsAcyclic) {S : Finset V} (hS : connectedForcing T S) :
    branchCore T ⊆ (S : Set V) := by
  rintro v ⟨b, c, hb, hc, q, hv⟩
  exact path_support_subset_of_induce_connected hT hS.1
    (branch_mem_connected_forcing hT hS hb) (branch_mem_connected_forcing hT hS hc) q v hv

open Classical in
/-- The coefficient sum accounts for every forcing set exactly once when the upper index
is at least the vertex count. -/
private theorem sum_coefficients {V : Type*} [Fintype V] (T : SimpleGraph V)
    {n : ℕ} (hn : Fintype.card V ≤ n) :
    (∑ k ∈ range (n + 1), coefficient T k) =
      (univ.filter fun S : Finset V => connectedForcing T S).card := by
  classical
  let F := univ.filter fun S : Finset V => connectedForcing T S
  have hcard (S : Finset V) : S.card ∈ range (n + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (S.card_le_univ.trans hn))
  calc
    _ = ∑ k ∈ range (n + 1), (F.filter fun S => S.card = k).card := by
      apply sum_congr rfl
      intro k _
      unfold coefficient
      simp only [F, filter_filter, and_comm]
    _ = _ := by
      rw [sum_card_fiberwise_eq_card_filter]
      simp [hcard, F]

open Classical in
private theorem spider_prefixChoices_card {p : ℕ} (h : Fin p → ℕ)
    (hp : 3 ≤ p) (hpos : ∀ j, 0 < h j) :
    ((prefixChoices fun j => h j + 1).filter fun f => PrefixLegal f).card =
      (univ.filter fun S : Finset (SpiderConnectedForcing.V h) =>
        connectedForcing (SpiderConnectedForcing.spider h) S).card := by
  classical
  have hlegal (f : Fin p → ℕ) : PrefixLegal f ↔ (univ.filter fun j => f j = 0).card ≤ 1 := by
    simp only [PrefixLegal, card_le_one, mem_filter, mem_univ, true_and]
    exact ⟨fun h a ha b hb => h a b ha hb, fun h a b ha hb => h a ha b hb⟩
  refine card_bij (fun f _ => SpiderConnectedForcing.body f) ?_ ?_ ?_
  · intro f hf
    obtain ⟨hf, hl⟩ := mem_filter.mp hf
    simp only [mem_filter, mem_univ, true_and]
    exact (SpiderConnectedForcing.connected_forcing_iff hp hpos _).mpr
      ⟨f, (fun j => Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hf j))),
        (hlegal f).mp hl, rfl⟩
  · intro f hf g hg heq
    obtain ⟨hf, _⟩ := mem_filter.mp hf
    obtain ⟨hg, _⟩ := mem_filter.mp hg
    ext j
    have hf' := Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hf j))
    have hg' := Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hg j))
    have restrict (k : ℕ) (hk : k < h j) : k < f j ↔ k < g j := by
      let v : SpiderConnectedForcing.V h := some ⟨j, ⟨k, hk⟩⟩
      have hv (l : Fin p → ℕ) : v ∈ SpiderConnectedForcing.body (h := h) l ↔ k < l j := by
        simp [v, SpiderConnectedForcing.body]
      rw [← hv f, ← hv g, heq]
    rcases lt_trichotomy (f j) (g j) with hlt | he | hgt
    · exact False.elim (lt_irrefl _ ((restrict (f j) (hlt.trans_le hg')).mpr hlt))
    · exact he
    · exact False.elim (lt_irrefl _ ((restrict (g j) (hgt.trans_le hf')).mp hgt))
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    obtain ⟨f, hf, hzero, heq⟩ := (SpiderConnectedForcing.connected_forcing_iff hp hpos _).mp hS
    exact ⟨f, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
      (fun j => mem_range.mpr (Nat.lt_succ_of_le (hf j))), (hlegal f).mpr hzero⟩, heq.symm⟩

/-- The pendant paths of a branch core, indexed by their terminal leaves. -/
private structure PendantPaths {V : Type*} (T : SimpleGraph V) (p : ℕ) where
  length : Fin p → ℕ
  positive : ∀ j, 0 < length j
  vertex : (Σ j, Fin (length j)) ≃ {v : V // v ∉ branchCore T}
  path : ∀ j, ∀ i k : Fin (length j), i.val ≤ k.val →
    ∃ b ∈ branchCore T, ∃ q : T.Path b (vertex ⟨j, k⟩).val,
      (vertex ⟨j, i⟩).val ∈ q.val.support

open Classical in
/-- Prefix choices bound the total number of connected forcing sets. -/
private theorem forcing_count_le_prefix_product {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsAcyclic) {p : ℕ} (P : PendantPaths T p) :
    (univ.filter fun S : Finset V => connectedForcing T S).card ≤ ∏ j, (P.length j + 1) := by
  classical
  let occupied (S : Finset V) (j : Fin p) :=
    (univ : Finset (Fin (P.length j))).filter fun i => (P.vertex ⟨j, i⟩).val ∈ S
  let size (S : Finset V) (j : Fin p) := (occupied S j).card
  have hsize (S : Finset V) (j : Fin p) : size S j ≤ P.length j :=
    (card_filter_le _ _).trans (by simp)
  have hprefix (S : Finset V) (hS : connectedForcing T S) (j : Fin p)
      (i k : Fin (P.length j)) (hik : i.val ≤ k.val)
      (hk : k ∈ occupied S j) : i ∈ occupied S j := by
    have hkS : (P.vertex ⟨j, k⟩).val ∈ S := (mem_filter.mp hk).2
    obtain ⟨b, hb, q, hq⟩ := P.path j i k hik
    have hmem := path_support_subset_of_induce_connected hT hS.1
      (branchCore_subset_connected_forcing hT hS hb) (show _ ∈ (S : Set V) from hkS) q _ hq
    exact mem_filter.mpr ⟨mem_univ _, hmem⟩
  have htotal : (prefixChoices (fun j => P.length j + 1)).card = ∏ j, (P.length j + 1) := by
    simp [prefixChoices]
  rw [← htotal]
  refine card_le_card_of_injOn size ?_ ?_
  · intro S _
    exact Fintype.mem_piFinset.mpr (fun j => mem_range.mpr (Nat.lt_succ_of_le (hsize S j)))
  · intro S hS U hU heq
    have hS' := (mem_filter.mp hS).2
    have hU' := (mem_filter.mp hU).2
    have hOcc (j : Fin p) : occupied S j = occupied U j := by
      have hsubset : occupied S j ⊆ occupied U j ∨ occupied U j ⊆ occupied S j := by
        by_cases hle : occupied S j ⊆ occupied U j
        · exact Or.inl hle
        right
        obtain ⟨i, hiS, hiU⟩ := not_subset.mp hle
        intro k hkU
        have hki : k.val ≤ i.val := by
          by_contra! hlt
          exact hiU (hprefix U hU' j i k (le_of_lt hlt) hkU)
        exact hprefix S hS' j k i hki hiS
      have hcard : (occupied S j).card = (occupied U j).card := congrFun heq j
      rcases hsubset with h | h
      · exact eq_of_subset_of_card_le h hcard.ge
      · exact (eq_of_subset_of_card_le h hcard.le).symm
    ext v
    by_cases hv : v ∈ branchCore T
    · have hs := branchCore_subset_connected_forcing hT hS' hv
      have hu := branchCore_subset_connected_forcing hT hU' hv
      exact iff_of_true hs hu
    · obtain ⟨⟨j, i⟩, hi⟩ := P.vertex.surjective ⟨v, hv⟩
      have hv' : (P.vertex ⟨j, i⟩).val = v := congrArg Subtype.val hi
      rw [← hv']
      simpa [occupied] using Finset.ext_iff.mp (hOcc j) i

open Classical in
/-- All coefficients up to the common order cannot dominate when the sum is smaller. -/
private theorem exists_larger_coefficient {V W : Type*} [Fintype V] [Fintype W]
    (T : SimpleGraph V) (U : SimpleGraph W) {n : ℕ}
    (htn : Fintype.card V ≤ n) (hun : Fintype.card W ≤ n)
    (h : (univ.filter fun S : Finset V => connectedForcing T S).card <
      (univ.filter fun S : Finset W => connectedForcing U S).card) :
    ∃ k, coefficient T k < coefficient U k := by
  by_contra! hg
  apply (not_lt_of_ge _) h
  rw [← sum_coefficients T htn, ← sum_coefficients U hun]
  exact sum_le_sum fun k _ => hg k

open scoped Sym2

/-- A finite graph with one rank-decreasing parent per nonroot vertex is a tree
when its edges are precisely the child-parent pairs. -/
private theorem isTree_of_parent {V : Type*} [Finite V] (T : SimpleGraph V)
    (r : V) (rank : V → ℕ) (parent : V → V)
    (hparent : ∀ v, v ≠ r → rank (parent v) < rank v)
    (hadj : ∀ v w, T.Adj v w ↔ (v ≠ r ∧ parent v = w) ∨ (w ≠ r ∧ parent w = v)) :
    T.IsTree := by
  classical
  let := Fintype.ofFinite V
  have hr : ∀ v, T.Reachable r v := by
    intro v
    refine (measure rank).wf.induction v ?_
    intro v ih
    by_cases hv : v = r
    · subst v; exact .rfl
    have he : T.Adj v (parent v) := (hadj _ _).mpr (Or.inl ⟨hv, rfl⟩)
    exact (ih _ (hparent v hv)).trans he.symm.reachable
  have : Nonempty V := ⟨r⟩
  refine isTree_iff_connected_and_card.mpr ⟨⟨fun u v => (hr u).symm.trans (hr v)⟩, ?_⟩
  let edge (x : {v : V // v ≠ r}) : T.edgeSet :=
    ⟨s(x.val, parent x.val),
      (SimpleGraph.mem_edgeSet (G := T)).mpr ((hadj _ _).mpr (Or.inl ⟨x.property, rfl⟩))⟩
  have hedgeInj : Function.Injective edge := by
    intro x y h
    have he : s(x.val, parent x.val) = s(y.val, parent y.val) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp he with ⟨hxy, _⟩ | ⟨hxy, hyx⟩
    · exact Subtype.ext hxy
    · have hx := hparent x.val x.property
      have hy := hparent y.val y.property
      rw [← hxy] at hy
      rw [hyx] at hx
      omega
  have hedgeSurj : Function.Surjective edge := by
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | hf v w =>
      rcases (hadj v w).mp ((SimpleGraph.mem_edgeSet (G := T)).mp he) with ⟨hv, hp⟩ | ⟨hw, hp⟩
      · exact ⟨⟨v, hv⟩, Subtype.ext (by simp [edge, hp])⟩
      · exact ⟨⟨w, hw⟩, Subtype.ext (by simp [edge, hp, Sym2.eq_swap])⟩
  have hc := Nat.card_congr (Equiv.ofBijective edge ⟨hedgeInj, hedgeSurj⟩)
  rw [← hc]
  simpa [Nat.card_eq_fintype_card, Fintype.card_subtype_compl] using
    (show Fintype.card V - 1 + 1 = Fintype.card V by
      have : Nonempty V := ⟨r⟩
      have := Fintype.card_pos (α := V)
      omega)

private def spiderRank {p : ℕ} {h : Fin p → ℕ} : SpiderConnectedForcing.V h → ℕ
  | none => 0
  | some x => x.2.val + 1

private def spiderParent {p : ℕ} {h : Fin p → ℕ} :
    SpiderConnectedForcing.V h → SpiderConnectedForcing.V h
  | none => none
  | some ⟨j, i⟩ => if hi : i.val = 0 then none else some ⟨j, ⟨i.val - 1, by omega⟩⟩

private theorem spider_parent_description {p : ℕ} {h : Fin p → ℕ}
    (v w : SpiderConnectedForcing.V h) :
    (SpiderConnectedForcing.spider h).Adj v w ↔
      (v ≠ none ∧ spiderParent v = w) ∨ (w ≠ none ∧ spiderParent w = v) := by
  rcases v with _ | ⟨j, i⟩ <;> rcases w with _ | ⟨k, t⟩
  · simp [SpiderConnectedForcing.spider]
  · simp [SpiderConnectedForcing.spider, SpiderConnectedForcing.adj, spiderParent]
  · simp [SpiderConnectedForcing.spider, SpiderConnectedForcing.adj, spiderParent]
  · by_cases hji : j = k
    · subst k
      simp [SpiderConnectedForcing.spider, SpiderConnectedForcing.adj, spiderParent,
        Fin.ext_iff]
      omega
    · simp [SpiderConnectedForcing.spider, SpiderConnectedForcing.adj, spiderParent,
        hji, Ne.symm hji]

private theorem spider_isTree {p : ℕ} (h : Fin p → ℕ) :
    (SpiderConnectedForcing.spider h).IsTree := by
  apply isTree_of_parent _ none spiderRank spiderParent _ spider_parent_description
  rintro (_ | ⟨j, i⟩) hv
  · exact (hv rfl).elim
  by_cases hi : i.val = 0 <;> simp [spiderRank, spiderParent, hi]; omega

private theorem leaf_iff_unique_neighbor {V : Type*} (T : SimpleGraph V) (v : V) :
    Nat.card (T.neighborSet v) = 1 ↔
      ∃ w, T.Adj v w ∧ ∀ u, T.Adj v u → u = w := by
  rw [Nat.card_eq_one_iff_exists]
  constructor
  · rintro ⟨w, h⟩
    exact ⟨w.val, w.property, fun u hu => congrArg Subtype.val (h ⟨u, hu⟩)⟩
  · rintro ⟨w, hw, h⟩
    exact ⟨⟨w, hw⟩, fun u => Subtype.ext (h u.val u.property)⟩

private theorem leaf_iff_no_children {V : Type*} (T : SimpleGraph V)
    (r : V) (rank : V → ℕ) (parent : V → V)
    (hparent : ∀ v, v ≠ r → rank (parent v) < rank v)
    (hadj : ∀ v w, T.Adj v w ↔ (v ≠ r ∧ parent v = w) ∨ (w ≠ r ∧ parent w = v))
    {v : V} (hv : v ≠ r) :
    Nat.card (T.neighborSet v) = 1 ↔ ¬ ∃ w, w ≠ r ∧ parent w = v := by
  have hp : T.Adj v (parent v) := (hadj _ _).mpr (Or.inl ⟨hv, rfl⟩)
  rw [leaf_iff_unique_neighbor T v]
  constructor
  · rintro ⟨w, hw, hu⟩ ⟨x, hx, hxv⟩
    have he : x = parent v := (hu x ((hadj _ _).mpr (Or.inr ⟨hx, hxv⟩))).trans (hu _ hp).symm
    have hlt := hparent x hx
    rw [hxv, he] at hlt
    exact (not_lt_of_ge (hparent v hv).le) hlt
  · intro hn
    refine ⟨parent v, hp, fun u hu => ?_⟩
    exact ((hadj _ _).mp hu).elim (fun h => h.2.symm) (fun h => (hn ⟨u, h⟩).elim)

private theorem spider_leafCount {p : ℕ} (h : Fin p → ℕ) (hp : 2 ≤ p)
    (hpos : ∀ j, 0 < h j) :
    leafCount (SpiderConnectedForcing.spider h) = p := by
  classical
  let T := SpiderConnectedForcing.spider h
  have hc : Nat.card (T.neighborSet none) ≠ 1 := by
    intro h1
    obtain ⟨w, _, hw⟩ := (leaf_iff_unique_neighbor T none).mp h1
    let i : Fin p := ⟨0, by omega⟩
    let j : Fin p := ⟨1, by omega⟩
    have hbase (k : Fin p) : T.Adj none (some ⟨k, ⟨0, hpos k⟩⟩) := Eq.refl _
    have he : (some ⟨i, ⟨0, hpos i⟩⟩ : SpiderConnectedForcing.V h) =
        some ⟨j, ⟨0, hpos j⟩⟩ := (hw _ (hbase i)).trans (hw _ (hbase j)).symm
    have hij : i = j := congrArg Sigma.fst (Option.some.inj he)
    exact Nat.zero_ne_one (congrArg Fin.val hij)
  have hl (j : Fin p) (i : Fin (h j)) :
      Nat.card (T.neighborSet (some ⟨j, i⟩)) = 1 ↔ i.val + 1 = h j := by
    have hpar (v : SpiderConnectedForcing.V h) (hv : v ≠ none) :
        spiderRank (spiderParent v) < spiderRank v := by
      rcases v with _ | ⟨k, t⟩
      · exact (hv rfl).elim
      by_cases ht : t.val = 0 <;> simp [spiderRank, spiderParent, ht]; omega
    rw [leaf_iff_no_children T none spiderRank spiderParent hpar spider_parent_description
      (Option.some_ne_none _)]
    constructor
    · intro hn
      by_contra! hi
      have hz : i.val + 1 < h j := lt_of_le_of_ne i.isLt (by omega)
      apply hn
      refine ⟨some ⟨j, ⟨i.val + 1, hz⟩⟩, Option.some_ne_none _, ?_⟩
      simp [spiderParent]
    · intro hi
      rintro ⟨(_ | ⟨k, t⟩), hv, he⟩
      · exact hv rfl
      by_cases ht : t.val = 0
      · simp [spiderParent, ht] at he
      have he' := Option.some.inj (show some (⟨k, ⟨t.val - 1, by omega⟩⟩ :
        Σ j, Fin (h j)) = some ⟨j, i⟩ by simpa [spiderParent, ht] using he)
      have hkj : k = j := congrArg Sigma.fst he'
      subst k
      have hval : t.val - 1 = i.val := congrArg Fin.val (Sigma.mk.inj_iff.mp he').2.eq
      have htlt := t.isLt
      omega
  unfold leafCount
  change Nat.card {v : SpiderConnectedForcing.V h // Nat.card (T.neighborSet v) = 1} = p
  let terminal (j : Fin p) : Fin (h j) := ⟨h j - 1, by have := hpos j; omega⟩
  let f (j : Fin p) : {v : SpiderConnectedForcing.V h // Nat.card (T.neighborSet v) = 1} :=
    ⟨some ⟨j, terminal j⟩, (hl j (terminal j)).mpr (by dsimp [terminal]; have := hpos j; omega)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩), Nat.card_fin]
  · intro i j he
    exact congrArg Sigma.fst (Option.some.inj (congrArg Subtype.val he))
  · rintro ⟨(_ | ⟨j, i⟩), hv⟩
    · exact (hc hv).elim
    have he := (hl j i).mp hv
    refine ⟨j, Subtype.ext ?_⟩
    have hi : terminal j = i := Fin.ext (by dsimp [terminal]; omega)
    simp [f, hi]

private abbrev DoubleV {p : ℕ} (h : Fin p → ℕ) := Bool ⊕ (Σ j, Fin (h j))

private def owner {p : ℕ} (j : Fin p) : Bool := decide (2 ≤ j.val)

private def doubleAdj {p : ℕ} (h : Fin p → ℕ) : DoubleV h → DoubleV h → Prop
  | .inl a, .inl b => a ≠ b
  | .inl a, .inr ⟨j, i⟩ => a = owner j ∧ i.val = 0
  | .inr ⟨j, i⟩, .inl a => a = owner j ∧ i.val = 0
  | .inr ⟨j, i⟩, .inr ⟨k, t⟩ =>
    j = k ∧ (i.val + 1 = t.val ∨ t.val + 1 = i.val)

private def doubleTree {p : ℕ} (h : Fin p → ℕ) : SimpleGraph (DoubleV h) where
  Adj := doubleAdj h
  symm.symm u v huv := by
    rcases u with a | ⟨j, i⟩ <;> rcases v with b | ⟨k, t⟩ <;>
      simp only [doubleAdj] at huv ⊢
    · exact huv.symm
    · exact huv
    · exact huv
    · exact ⟨huv.1.symm, huv.2.symm⟩
  loopless.irrefl u hloop := by
    rcases u with a | ⟨j, i⟩ <;> simp [doubleAdj] at hloop

private def doubleRank {p : ℕ} {h : Fin p → ℕ} : DoubleV h → ℕ
  | .inl false => 0
  | .inl true => 1
  | .inr ⟨_, i⟩ => i.val + 2

private def doubleParent {p : ℕ} {h : Fin p → ℕ} : DoubleV h → DoubleV h
  | .inl _ => .inl false
  | .inr ⟨j, i⟩ =>
    if hi : i.val = 0 then .inl (owner j) else .inr ⟨j, ⟨i.val - 1, by omega⟩⟩

private theorem double_parent_description {p : ℕ} {h : Fin p → ℕ} (v w : DoubleV h) :
    (doubleTree h).Adj v w ↔
      (v ≠ .inl false ∧ doubleParent v = w) ∨ (w ≠ .inl false ∧ doubleParent w = v) := by
  rcases v with a | ⟨j, i⟩ <;> rcases w with b | ⟨k, t⟩
  · cases a <;> cases b <;> simp [doubleTree, doubleAdj, doubleParent]
  · cases a <;> by_cases ht : t.val = 0 <;>
      simp [doubleTree, doubleAdj, doubleParent, ht]
  · cases b <;> by_cases hi : i.val = 0 <;>
      simp [doubleTree, doubleAdj, doubleParent, hi]
  · by_cases hjk : j = k
    · subst k
      by_cases hi : i.val = 0 <;> by_cases ht : t.val = 0 <;>
        simp [doubleTree, doubleAdj, doubleParent, hi, ht, Fin.ext_iff] <;> omega
    · by_cases hi : i.val = 0 <;> by_cases ht : t.val = 0 <;>
        simp [doubleTree, doubleAdj, doubleParent, hjk, Ne.symm hjk, hi, ht]

private theorem double_parent_decreases {p : ℕ} {h : Fin p → ℕ}
    (v : DoubleV h) (hv : v ≠ .inl false) :
    doubleRank (doubleParent v) < doubleRank v := by
  rcases v with a | ⟨j, i⟩
  · cases a
    · exact (hv rfl).elim
    · simp [doubleRank, doubleParent]
  by_cases hi : i.val = 0
  · rw [show doubleParent (.inr ⟨j, i⟩ : DoubleV h) = .inl (owner j) by simp [doubleParent, hi]]
    cases owner j <;> simp [doubleRank]
  · simp [doubleParent, doubleRank, hi]
    omega

private theorem double_isTree {p : ℕ} (h : Fin p → ℕ) : (doubleTree h).IsTree :=
  isTree_of_parent _ (.inl false) doubleRank doubleParent
    double_parent_decreases double_parent_description

private def first {p : ℕ} {h : Fin p → ℕ} (hpos : ∀ j, 0 < h j) (j : Fin p) :
    DoubleV h := .inr ⟨j, ⟨0, hpos j⟩⟩

private theorem first_injective {p : ℕ} {h : Fin p → ℕ} (hpos : ∀ j, 0 < h j) :
    Function.Injective (first hpos) := by
  intro i j hij
  exact congrArg Sigma.fst (Sum.inr.inj hij)

private theorem arm_force_from_first {p : ℕ} {h : Fin p → ℕ}
    (hpos : ∀ j, 0 < h j) {S : Set (DoubleV h)} (j : Fin p)
    (hc : Black (doubleTree h) S (.inl (owner j)))
    (hfirst : Black (doubleTree h) S (first hpos j)) :
    ∀ i : Fin (h j), Black (doubleTree h) S (.inr ⟨j, i⟩) := by
  have aux (m : ℕ) : ∀ hm : m < h j,
      Black (doubleTree h) S (.inr ⟨j, ⟨m, hm⟩⟩) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      cases m with
      | zero => exact hfirst
      | succ t =>
        have ht : t < h j := by omega
        refine .force (u := .inr ⟨j, ⟨t, ht⟩⟩) (ih t (by omega) ht) ?_ ?_
        · exact ⟨rfl, Or.inl rfl⟩
        rintro (a | ⟨k, i⟩) ha hne
        · obtain ⟨rfl, _⟩ := show a = owner j ∧ t = 0 from ha
          exact hc
        obtain ⟨rfl, hi | hi⟩ := show j = k ∧ (t + 1 = i.val ∨ i.val + 1 = t) from ha
        · exact (hne (congrArg (fun i : Fin (h j) => (Sum.inr ⟨j, i⟩ : DoubleV h))
            (Fin.ext hi.symm))).elim
        · exact ih i.val (by omega) i.isLt
  exact fun i => aux i.val i.isLt

private theorem double_connected_forcing_witness {p : ℕ} {h : Fin p → ℕ}
    (hpos : ∀ j, 0 < h j) {i j : Fin p}
    (hi : owner i = false) (hj : owner j = true) :
    let S : Finset (DoubleV h) := by
      classical
      exact insert (.inl false) (insert (.inl true)
        (((univ.erase i).erase j).map ⟨first hpos, first_injective hpos⟩))
    S.card = p ∧ connectedForcing (doubleTree h) S := by
  classical
  dsimp only
  let kept := (univ.erase i).erase j
  let S := insert (.inl false) (insert (.inl true)
    (kept.map ⟨first hpos, first_injective hpos⟩))
  change S.card = p ∧ connectedForcing (doubleTree h) S
  have hij : i ≠ j := fun h => by rw [h, hj] at hi; contradiction
  have hne (a : Bool) : Sum.inl a ∉ kept.map ⟨first hpos, first_injective hpos⟩ := by
    simp [first]
  have hc (a : Bool) : Sum.inl a ∈ S := by cases a <;> simp [S]
  have hf (k : Fin p) (hki : k ≠ i) (hkj : k ≠ j) : first hpos k ∈ S := by
    apply mem_insert_of_mem
    apply mem_insert_of_mem
    exact mem_map_of_mem _ (mem_erase.mpr ⟨hkj, mem_erase.mpr ⟨hki, mem_univ _⟩⟩)
  constructor
  · rw [show S.card = kept.card + 2 by simp [S, card_insert_of_notMem, hne]]
    have hcard : kept.card = p - 2 := by
      rw [show kept = (univ.erase i).erase j from rfl,
        card_erase_of_mem (mem_erase.mpr ⟨hij.symm, mem_univ j⟩),
        card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
      omega
    have := j.isLt
    have := i.isLt
    have hp : 2 ≤ p := by
      have hj' : 2 ≤ j.val := by simpa [owner] using hj
      omega
    omega
  constructor
  · let root : (S : Set (DoubleV h)) := ⟨.inl false, hc false⟩
    have hcenter (a : Bool) : ((doubleTree h).induce (S : Set _)).Reachable
        root ⟨.inl a, hc a⟩ := by
      cases a
      · exact .rfl
      · have he : ((doubleTree h).induce (S : Set _)).Adj root ⟨.inl true, hc true⟩ :=
          Bool.false_ne_true
        exact he.reachable
    have hreach (w : (S : Set (DoubleV h))) :
        ((doubleTree h).induce (S : Set _)).Reachable root w := by
      obtain ⟨w, hw⟩ := w
      have hw' : w = Sum.inl false ∨ w = Sum.inl true ∨
          w ∈ kept.map ⟨first hpos, first_injective hpos⟩ := by simpa [S] using hw
      rcases hw' with rfl | rfl | hw'
      · exact hcenter false
      · exact hcenter true
      obtain ⟨k, hk, rfl⟩ := mem_map.mp hw'
      have he : ((doubleTree h).induce (S : Set _)).Adj
          ⟨.inl (owner k), hc _⟩ ⟨first hpos k, hw⟩ := ⟨rfl, rfl⟩
      exact (hcenter (owner k)).trans he.reachable
    have : Nonempty (S : Set (DoubleV h)) := ⟨root⟩
    exact ⟨fun u v => (hreach u).symm.trans (hreach v)⟩
  · have hb (a : Bool) : Black (doubleTree h) (S : Set _) (.inl a) := .init (hc a)
    have hout (k : Fin p) (a : Bool) (hk : owner k = a)
        (hsole : ∀ t, owner t = a → t ≠ k → t ≠ i ∧ t ≠ j) :
        Black (doubleTree h) (S : Set _) (first hpos k) := by
      have hadj : (doubleTree h).Adj (.inl a) (first hpos k) := ⟨hk.symm, rfl⟩
      refine .force (hb a) hadj ?_
      rintro (b | ⟨t, z⟩) hz hne
      · exact hb b
      obtain ⟨ha, hzero⟩ := show a = owner t ∧ z.val = 0 from hz
      have hze : (Sum.inr ⟨t, z⟩ : DoubleV h) = first hpos t := by
        congr 1
        exact congrArg (Sigma.mk t) (Fin.ext hzero)
      rw [hze] at hne ⊢
      obtain ⟨hti, htj⟩ := hsole t ha.symm (fun ht => hne (congrArg (first hpos) ht))
      exact .init (hf t hti htj)
    have hfi := hout i false hi (fun t ht hti => ⟨hti, fun h => by rw [h, hj] at ht; contradiction⟩)
    have hfj := hout j true hj (fun t ht htj => ⟨fun h => by rw [h, hi] at ht; contradiction, htj⟩)
    rintro (a | ⟨k, t⟩)
    · exact hb a
    refine arm_force_from_first hpos k (hb _) ?_ t
    rcases eq_or_ne k i with rfl | hki
    · exact hfi
    rcases eq_or_ne k j with rfl | hkj
    · exact hfj
    exact .init (hf k hki hkj)

/-- The hull of the branching vertices is already the union of the paths
from any one branching vertex to all the others. -/
private theorem branchCore_connected {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {b : V} (hb : Branch T b) : (T.induce (branchCore T)).Connected := by
  let radial : Set V :=
    {v | ∃ c, Branch T c ∧ ∃ q : T.Path b c, v ∈ q.val.support}
  let root : radial := ⟨b, b, hb, ⟨Walk.nil, Walk.IsPath.nil⟩, by simp⟩
  have hr (v : radial) : (T.induce radial).Reachable root v := by
    classical
    obtain ⟨c, hc, q, hv⟩ := v.property
    have ha : ∀ w ∈ q.val.support, w ∈ radial := fun w hw => ⟨c, hc, q, hw⟩
    let w := q.val.takeUntil v.val hv
    have hw : ∀ x ∈ w.support, x ∈ radial := fun x hx =>
      ha x (Walk.support_takeUntil_subset_support _ _ hx)
    exact ⟨w.induce radial hw⟩
  have hconn : (T.induce radial).Connected :=
    SimpleGraph.connected_iff_exists_forall_reachable (G := T.induce radial) |>.mpr ⟨root, hr⟩
  have heq : radial = branchCore T := by
    apply Set.Subset.antisymm
    · rintro v ⟨c, hc, q, hv⟩
      exact ⟨b, c, hb, hc, q, hv⟩
    rintro v ⟨x, y, hx, hy, q, hv⟩
    have hbr (w : V) (hw : Branch T w) : w ∈ radial := by
      obtain ⟨t, ht⟩ := hT.connected.exists_isPath b w
      exact ⟨w, hw, ⟨t, ht⟩, t.end_mem_support⟩
    exact path_support_subset_of_induce_connected hT.isAcyclic hconn
      (hbr x hx) (hbr y hy) q v hv
  exact heq ▸ hconn

private def crossingGraph {V : Type*} (K : Set V) : SimpleGraph V where
  Adj u v := (u ∈ K ∧ v ∉ K) ∨ (v ∈ K ∧ u ∉ K)
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := h.elim (fun h => h.2 h.1) (fun h => h.2 h.1)

private theorem walk_find_boundary {V : Type*} {T : SimpleGraph V} (K : Set V)
    {x r : V} (w : T.Walk x r) (hx : x ∉ K) (hr : r ∈ K) :
    ∃ u v, u ∉ K ∧ v ∈ K ∧ T.Adj u v ∧
      OneJoinedPathTrees.component T (crossingGraph K).edgeSet x =
        OneJoinedPathTrees.component T (crossingGraph K).edgeSet u := by
  induction w with
  | nil => exact (hx hr).elim
  | @cons a b r hab w ih =>
    by_cases hb : b ∈ K
    · exact ⟨a, b, hx, hb, hab, rfl⟩
    obtain ⟨u, v, hu, hv, huv, hcomp⟩ := ih hb hr
    have hn : s(a, b) ∉ (crossingGraph K).edgeSet := by
      intro he
      have hc : (a ∈ K ∧ b ∉ K) ∨ (b ∈ K ∧ a ∉ K) := he
      exact hc.elim (fun h => hx h.1) (fun h => hb h.1)
    exact ⟨u, v, hu, hv, huv,
      (OneJoinedPathTrees.same_component_of_uncut hab hn).trans hcomp⟩

/-- Each residual component outside a connected core attaches at one edge. -/
private theorem exists_unique_boundary {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {K : Set V} (hK : (T.induce K).Connected) {x : V} (hx : x ∉ K) :
    ∃! uv : V × V, uv.1 ∉ K ∧ uv.2 ∈ K ∧ T.Adj uv.1 uv.2 ∧
      OneJoinedPathTrees.component T (crossingGraph K).edgeSet x =
        OneJoinedPathTrees.component T (crossingGraph K).edgeSet uv.1 := by
  obtain ⟨⟨r, hr⟩⟩ := hK.nonempty
  obtain ⟨w⟩ := hT.connected x r
  obtain ⟨u, v, hu, hv, huv, hcomp⟩ := walk_find_boundary K w hx hr
  refine ⟨(u, v), ⟨hu, hv, huv, hcomp⟩, ?_⟩
  rintro ⟨u', v'⟩ ⟨hu', hv', huv', hcomp'⟩
  let incl : T.induce K →g T.deleteEdges (crossingGraph K).edgeSet :=
    ⟨Subtype.val, by
      intro a b h
      refine deleteEdges_adj.mpr ⟨h, ?_⟩
      intro hcross
      have hc : (a.val ∈ K ∧ b.val ∉ K) ∨ (b.val ∈ K ∧ a.val ∉ K) := hcross
      exact hc.elim (fun h => h.2 b.property) (fun h => h.2 a.property)⟩
  have hsame : OneJoinedPathTrees.component T (crossingGraph K).edgeSet v =
      OneJoinedPathTrees.component T (crossingGraph K).edgeSet v' :=
    ConnectedComponent.sound ((hK ⟨v, hv⟩ ⟨v', hv'⟩).map incl)
  have hcut : s(u, v) ∈ (crossingGraph K).edgeSet := Or.inr ⟨hv, hu⟩
  exact Prod.ext_iff.mpr ((OneJoinedPathTrees.cutEndpoints_unique hT.isAcyclic
    huv hcut huv' (hcomp.symm.trans hcomp') hsame).imp Eq.symm Eq.symm)

private def inArm {p : ℕ} {h : Fin p → ℕ} (j : Fin p) (v : DoubleV h) : Prop :=
  ∃ t : Fin (h j), v = .inr ⟨j, t⟩

private theorem walk_exit {V : Type*} {T : SimpleGraph V} {S R : Set V}
    {u v : S} (w : (T.induce S).Walk u v) (hu : u.val ∈ R) (hv : v.val ∉ R) :
    ∃ a b : S, a.val ∈ R ∧ b.val ∉ R ∧ T.Adj a.val b.val := by
  induction w with
  | nil => exact (hv hu).elim
  | @cons x y z h w ih =>
    by_cases hy : y.val ∈ R
    · exact ih hy hv
    exact ⟨x, y, hu, hy, h⟩

private theorem leaves_adj_exit {p : ℕ} {h : Fin p → ℕ}
    (hpos : ∀ i, 0 < h i) {j : Fin p} {u v : DoubleV h}
    (huj : inArm j u) (hvj : ¬ inArm j v) (ha : (doubleTree h).Adj u v) :
    u = first hpos j ∧ v = .inl (owner j) := by
  obtain ⟨i, rfl⟩ := huj
  rcases v with a | ⟨k, t⟩
  · obtain ⟨rfl, hi⟩ := show a = owner j ∧ i.val = 0 from ha
    exact ⟨congrArg (fun i : Fin (h j) => (Sum.inr ⟨j, i⟩ : DoubleV h)) (Fin.ext hi), rfl⟩
  obtain ⟨rfl, _⟩ := show j = k ∧ (i.val + 1 = t.val ∨ t.val + 1 = i.val) from ha
  exact (hvj ⟨t, rfl⟩).elim

private theorem no_two_missing_at_center {p : ℕ} {h : Fin p → ℕ}
    (hpos : ∀ j, 0 < h j) {S : Finset (DoubleV h)} (hS : connectedForcing (doubleTree h) S)
    (hcenter : ∀ a : Bool, Sum.inl a ∈ S) {i j : Fin p}
    (he : owner i = owner j) (hi : first hpos i ∉ S) (hj : first hpos j ∉ S) :
    i = j := by
  classical
  by_contra hij
  have hinit (k : Fin p) (hk : first hpos k ∉ S) (w : DoubleV h) (hw : w ∈ S) :
      ¬ inArm k w := by
    intro hkw
    let R : Set (DoubleV h) := {v | inArm k v}
    let root : (S : Set (DoubleV h)) := ⟨.inl false, hcenter false⟩
    obtain ⟨walk⟩ := hS.1.preconnected ⟨w, hw⟩ root
    have hroot : root.val ∉ R := by rintro ⟨t, ht⟩; cases ht
    obtain ⟨a, b, ha, hb, hab⟩ := walk_exit walk hkw hroot
    exact hk ((leaves_adj_exit hpos ha hb hab).1 ▸ a.property)
  have hinv (v : DoubleV h) (hv : Black (doubleTree h) (S : Set _) v) :
      ¬ inArm i v ∧ ¬ inArm j v := by
    induction hv with
    | init hw => exact ⟨hinit i hi _ hw, hinit j hj _ hw⟩
    | @force u w _ huw _ ihu ihall =>
      constructor
      · intro hwi
        obtain ⟨hw, hu⟩ := leaves_adj_exit hpos hwi ihu.1 huw.symm
        have he' : (doubleTree h).Adj u (first hpos j) := by
          rw [hu]
          exact ⟨he, rfl⟩
        have hne : first hpos j ≠ w :=
          fun hh => hij ((first_injective hpos) (hw.symm.trans hh.symm))
        exact (ihall (first hpos j) he' hne).2 ⟨⟨0, hpos j⟩, rfl⟩
      · intro hwj
        obtain ⟨hw, hu⟩ := leaves_adj_exit hpos hwj ihu.2 huw.symm
        have he' : (doubleTree h).Adj u (first hpos i) := by
          rw [hu]
          exact ⟨he.symm, rfl⟩
        have hne : first hpos i ≠ w :=
          fun hh => hij ((first_injective hpos) (hh.trans hw))
        exact (ihall (first hpos i) he' hne).1 ⟨⟨0, hpos i⟩, rfl⟩
  exact (hinv (first hpos i) (hS.2 _)).1 ⟨⟨0, hpos i⟩, rfl⟩

open Classical in
private def doubleWitnessSet {p : ℕ} {h : Fin p → ℕ} (hpos : ∀ j, 0 < h j)
    (i j : Fin p) : Finset (DoubleV h) :=
  insert (.inl false) (insert (.inl true)
    (((univ.erase i).erase j).map ⟨first hpos, first_injective hpos⟩))

private theorem first_mem_doubleWitnessSet {p : ℕ} {h : Fin p → ℕ} (hpos : ∀ j, 0 < h j)
    (i j k : Fin p) :
    first hpos k ∈ doubleWitnessSet hpos i j ↔ k ≠ i ∧ k ≠ j := by
  classical
  have hm : first hpos k ∈ ((univ.erase i).erase j).map
      ⟨first hpos, first_injective hpos⟩ ↔ k ≠ i ∧ k ≠ j := by
    simp [and_comm, (first_injective hpos).eq_iff]
  simpa [doubleWitnessSet, first] using hm

private theorem double_centers_are_branches {p : ℕ} (hp : 4 ≤ p) {h : Fin p → ℕ}
    (hpos : ∀ j, 0 < h j) (a : Bool) : Branch (doubleTree h) (.inl a) := by
  let i : Fin p := if a then ⟨2, by omega⟩ else ⟨0, by omega⟩
  let j : Fin p := if a then ⟨3, by omega⟩ else ⟨1, by omega⟩
  have hi : owner i = a := by cases a <;> simp [i, owner]
  have hj : owner j = a := by cases a <;> simp [j, owner]
  have hij : i ≠ j := by
    intro h
    have hv := congrArg Fin.val h
    cases a <;> simp [i, j] at hv
  refine ⟨⟨.inl (!a), ?_⟩, ⟨first hpos i, ⟨hi.symm, rfl⟩⟩,
    ⟨first hpos j, ⟨hj.symm, rfl⟩⟩, ?_, ?_, ?_⟩
  · cases a <;> simp [doubleTree, doubleAdj]
  · intro h
    cases congrArg Subtype.val h
  · intro h
    cases congrArg Subtype.val h
  · intro he
    exact hij (first_injective hpos (congrArg Subtype.val he))

private theorem omitted_pair_of_double_set {p : ℕ} (hp : 4 ≤ p) {h : Fin p → ℕ}
    (hpos : ∀ j, 0 < h j) {S : Finset (DoubleV h)} (hS : connectedForcing (doubleTree h) S)
    (hcard : S.card = p) :
    ∃ i j, owner i = false ∧ owner j = true ∧ S = doubleWitnessSet hpos i j := by
  classical
  have hcenter (a : Bool) : Sum.inl a ∈ S :=
    branch_mem_connected_forcing (double_isTree h).isAcyclic hS
      (double_centers_are_branches hp hpos a)
  let M (a : Bool) := (univ : Finset (Fin p)).filter fun j => owner j = a ∧ first hpos j ∉ S
  have hM (a : Bool) : (M a).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨ha, hi⟩ := (mem_filter.mp hi).2
    obtain ⟨hb, hj⟩ := (mem_filter.mp hj).2
    exact no_two_missing_at_center hpos hS hcenter (ha.trans hb.symm) hi hj
  let kept : Finset (Fin p) := univ.filter fun j => first hpos j ∈ S
  let B : Finset (DoubleV h) :=
    insert (.inl false) (insert (.inl true) (kept.map ⟨first hpos, first_injective hpos⟩))
  have hBm (b : Bool) : Sum.inl b ∉ kept.map ⟨first hpos, first_injective hpos⟩ := by
    simp [first]
  have hB : B ⊆ S := by
    intro v hv
    simp only [B, mem_insert] at hv
    rcases hv with rfl | rfl | hv
    · exact hcenter false
    · exact hcenter true
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hv
    exact (mem_filter.mp ha).2
  have hBcard : B.card = kept.card + 2 := by
    simp [B, card_insert_of_notMem, hBm]
  have hKept := card_le_card hB
  rw [hBcard, hcard] at hKept
  have hFull : kept.card + ((M false) ∪ (M true)).card = p := by
    have heq : M false ∪ M true = univ.filter fun j => first hpos j ∉ S := by
      ext j
      simp [M]
      cases owner j <;> simp
    rw [heq]
    simpa [kept] using
      card_filter_add_card_filter_not (s := (univ : Finset (Fin p))) (fun j => first hpos j ∈ S)
  have hUnion := card_union_le (M false) (M true)
  have hf := hM false
  have ht := hM true
  have hfpos : 0 < (M false).card := by omega
  have htpos : 0 < (M true).card := by omega
  obtain ⟨i, hi⟩ := card_pos.mp hfpos
  obtain ⟨j, hj⟩ := card_pos.mp htpos
  have hi' := (mem_filter.mp hi).2
  have hj' := (mem_filter.mp hj).2
  have hcert := double_connected_forcing_witness hpos hi'.1 hj'.1
  change (doubleWitnessSet hpos i j).card = p ∧ _ at hcert
  refine ⟨i, j, hi'.1, hj'.1, (eq_of_subset_of_card_le ?_ (by rw [hcard, hcert.1])).symm⟩
  intro v hv
  simp only [doubleWitnessSet, mem_insert] at hv
  rcases hv with rfl | rfl | hv
  · exact hcenter false
  · exact hcenter true
  obtain ⟨k, hk, rfl⟩ := mem_map.mp hv
  have hkj := (mem_erase.mp hk).1
  have hki := (mem_erase.mp (mem_erase.mp hk).2).1
  by_contra hk'
  cases ha : owner k
  · exact hki (no_two_missing_at_center hpos hS hcenter (ha.trans hi'.1.symm) hk' hi'.2)
  · exact hkj (no_two_missing_at_center hpos hS hcenter (ha.trans hj'.1.symm) hk' hj'.2)

private theorem double_coefficient_at_leaves {p : ℕ} (hp : 4 ≤ p) {h : Fin p → ℕ}
    (hpos : ∀ j, 0 < h j) : coefficient (doubleTree h) p = 2 * (p - 2) := by
  classical
  let choices := (univ : Finset {i : Fin p // owner i = false}) ×ˢ
    (univ : Finset {j : Fin p // owner j = true})
  have hcard : choices.card = 2 * (p - 2) := by
    let ef : Fin 2 ≃ {i : Fin p // owner i = false} :=
      { toFun := fun i => ⟨⟨i.val, by have := i.isLt; omega⟩, by simp [owner, i.isLt]⟩
        invFun := fun i => ⟨i.val, by have h := i.property; simpa [owner] using h⟩
        left_inv := fun i => Fin.ext rfl
        right_inv := fun i => Subtype.ext (Fin.ext rfl) }
    let et : Fin (p - 2) ≃ {j : Fin p // owner j = true} :=
      { toFun := fun i => ⟨⟨i.val + 2, by have := i.isLt; omega⟩, by simp [owner]⟩
        invFun := fun j => ⟨j.val.val - 2, by
          have hj : 2 ≤ j.val.val := by simpa [owner] using j.property
          have := j.val.isLt
          omega⟩
        left_inv := fun i => Fin.ext (by simp)
        right_inv := fun j => Subtype.ext (Fin.ext (by
          have hj : 2 ≤ j.val.val := by simpa [owner] using j.property
          change j.val.val - 2 + 2 = j.val.val
          omega)) }
    rw [show choices = univ ×ˢ univ from rfl, card_product, card_univ, card_univ,
      ← Fintype.card_congr ef, ← Fintype.card_congr et]
    simp
  unfold coefficient
  rw [← hcard]
  symm
  refine card_bij (fun x _ => doubleWitnessSet hpos x.1.val x.2.val) ?_ ?_ ?_
  · intro x _
    have hx := double_connected_forcing_witness hpos x.1.property x.2.property
    exact mem_filter.mpr ⟨mem_univ _, hx⟩
  · intro x _ y _ he
    have hx (a : Fin p) : (a ≠ x.1.val ∧ a ≠ x.2.val) ↔ (a ≠ y.1.val ∧ a ≠ y.2.val) := by
      rw [← first_mem_doubleWitnessSet, ← first_mem_doubleWitnessSet, he]
    have hdiff {i j : Fin p} (hi : owner i = false) (hj : owner j = true) :
        i ≠ j := fun e => by rw [e, hj] at hi; contradiction
    apply Prod.ext
    · apply Subtype.ext
      by_contra hn
      have h := (hx x.1.val).mpr ⟨hn, hdiff x.1.property y.2.property⟩
      exact h.1 rfl
    · apply Subtype.ext
      by_contra hn
      have h := (hx x.2.val).mpr ⟨(hdiff y.1.property x.2.property).symm, hn⟩
      exact h.2 rfl
  · intro S hS
    obtain ⟨hc, hf⟩ := (mem_filter.mp hS).2
    obtain ⟨i, j, hi, hj, he⟩ := omitted_pair_of_double_set hp hpos hf hc
    exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), by simp [choices], he.symm⟩

private abbrev residual {V : Type*} (T : SimpleGraph V) (K : Set V) :=
  T.deleteEdges (crossingGraph K).edgeSet

private abbrev OutsideComponent {V : Type*} (T : SimpleGraph V) (K : Set V) :=
  {C : (residual T K).ConnectedComponent // ∀ x ∈ C.supp, x ∉ K}

private theorem residual_walk_mem {V : Type*} {T : SimpleGraph V} {K : Set V}
    {u v : V} (w : (residual T K).Walk u v) : u ∈ K ↔ v ∈ K := by
  induction w with
  | nil => rfl
  | @cons a b c h _ ih =>
    have hn := (deleteEdges_adj.mp h).2
    have he : a ∈ K ↔ b ∈ K := by
      constructor
      · intro ha
        by_contra hb
        exact hn (Or.inl ⟨ha, hb⟩)
      · intro hb
        by_contra ha
        exact hn (Or.inr ⟨hb, ha⟩)
    exact he.trans ih

private theorem outside_of_mem_component {V : Type*} {T : SimpleGraph V} {K : Set V}
    {C : (residual T K).ConnectedComponent} {u v : V} (hu : u ∈ C.supp) (hv : v ∈ C.supp)
    (huK : u ∉ K) : v ∉ K := by
  obtain ⟨w⟩ := C.reachable_of_mem_supp hu hv
  exact huK ∘ (residual_walk_mem w).mpr

private theorem core_vertex_not_leaf {V : Type*} {T : SimpleGraph V}
    {v : V} (hv : v ∈ branchCore T) : Nat.card (T.neighborSet v) ≠ 1 := by
  rintro hleaf
  obtain ⟨b, c, hb, hc, q, hq⟩ := hv
  obtain ⟨w, _, hw⟩ := (leaf_iff_unique_neighbor T v).mp hleaf
  have hnot (ha : Branch T v) : False := by
    obtain ⟨x, y, _, hxy, _, _⟩ := ha
    exact hxy (Subtype.ext ((hw x x.property).trans (hw y y.property).symm))
  obtain ⟨j, hj, hlt⟩ := Walk.mem_support_iff_exists_getVert.mp hq
  by_cases hzero : j = 0
  · subst j
    simp only [Walk.getVert_zero] at hj
    exact hnot (hj ▸ hb)
  by_cases hend : j = q.val.length
  · subst j
    rw [Walk.getVert_length] at hj
    exact hnot (hj ▸ hc)
  have hbefore : j - 1 + 1 = j := by omega
  have he₀ : T.Adj v (q.val.getVert (j - 1)) := by
    rw [← hj, ← hbefore]
    exact (q.val.adj_getVert_succ (i := j - 1) (by omega)).symm
  have he₁ : T.Adj v (q.val.getVert (j + 1)) := by
    rw [← hj]
    exact q.val.adj_getVert_succ (i := j) (by omega)
  have he := (hw _ he₀).trans (hw _ he₁).symm
  have hli : j - 1 ∈ {i | i ≤ q.val.length} := by
    change j - 1 ≤ q.val.length
    omega
  have hri : j + 1 ∈ {i | i ≤ q.val.length} := by
    change j + 1 ≤ q.val.length
    omega
  have hidx := q.property.getVert_injOn hli hri he
  omega

private abbrev BranchLeg {V : Type*} (T : SimpleGraph V) :=
  OutsideComponent T (branchCore T)

private noncomputable def outsideComponentOf {V : Type*} {T : SimpleGraph V} {K : Set V}
    (x : V) (hx : x ∉ K) : OutsideComponent T K :=
  ⟨(residual T K).connectedComponentMk x, fun _ hv => outside_of_mem_component
    ((ConnectedComponent.mem_supp_iff _ _).mpr rfl) hv hx⟩

private theorem outside_path {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsAcyclic)
    (C : BranchLeg T) : ∃ m, Nonempty (pathGraph (m + 1) ≃g C.val.toSimpleGraph) := by
  apply OneJoinedPathTrees.path_of_degree_le_two
    ⟨C.val.connected_toSimpleGraph, (hT.anti (deleteEdges_le _)).induce _⟩
  intro x
  by_contra! h
  classical
  let := Fintype.ofFinite (C.val.toSimpleGraph.neighborSet x)
  change 2 < (C.val.toSimpleGraph.neighborSet x).ncard at h
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at h
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp h
  let lift (y : C.val.toSimpleGraph.neighborSet x) : T.neighborSet x.val :=
    ⟨y.val.val, (deleteEdges_adj.mp y.property).1⟩
  have hinj : Function.Injective lift := by
    intro y z he
    have hh : (lift y).val = (lift z).val := congrArg Subtype.val he
    have hval : y.val.val = z.val.val := by simpa only [lift] using hh
    exact Subtype.ext (Subtype.ext hval)
  exact C.property x x.property (mem_branchCore
    ⟨lift a, lift b, lift c, (fun he => hab (hinj he)), (fun he => hac (hinj he)),
      (fun he => hbc (hinj he))⟩)

private def reverse_path (m : ℕ) : pathGraph m ≃g pathGraph m where
  toEquiv := Fin.revPerm
  map_rel_iff' {i j} := by
    change (pathGraph m).Adj i.rev j.rev ↔ (pathGraph m).Adj i j
    rw [pathGraph_adj, pathGraph_adj, Fin.val_rev, Fin.val_rev]
    have := i.isLt
    have := j.isLt
    omega

private structure OrderedLeg {V : Type*} {T : SimpleGraph V} (C : BranchLeg T) where
  lengthMinusOne : ℕ
  label : pathGraph (lengthMinusOne + 1) ≃g C.val.toSimpleGraph
  root : V
  root_mem : root ∈ branchCore T
  attaches : T.Adj (label 0).val root
  unique_attach : ∀ (u : C.val.supp) v, v ∈ branchCore T → T.Adj u.val v →
    u = label 0 ∧ v = root

private theorem orderedLeg_exists {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (hcore : (T.induce (branchCore T)).Connected) (C : BranchLeg T) :
    Nonempty (OrderedLeg C) := by
  classical
  obtain ⟨x, hx⟩ := C.val.nonempty_supp
  obtain ⟨⟨port, root⟩, ⟨hpout, hr, hpr, hxport⟩, huniq⟩ :=
    exists_unique_boundary hT hcore (C.property x hx)
  have hp : port ∈ C.val.supp := by
    rw [ConnectedComponent.mem_supp_iff] at hx ⊢
    exact hxport.symm.trans hx
  let a : C.val.supp := ⟨port, hp⟩
  obtain ⟨m, ⟨e⟩⟩ := outside_path hT.isAcyclic C
  let i := e.symm a
  have hpos : i.val = 0 ∨ i.val = m := by
    by_contra! hi
    let lo : Fin (m + 1) := ⟨i.val - 1, by have := i.isLt; omega⟩
    let up : Fin (m + 1) := ⟨i.val + 1, by have := i.isLt; omega⟩
    have ea : e i = a := e.apply_symm_apply a
    have hpa (k : Fin (m + 1)) (hk : (pathGraph (m + 1)).Adj i k) :
        T.Adj port (e k).val := by
      have he := e.map_adj_iff.mpr hk
      rw [ea] at he
      exact (deleteEdges_adj.mp he).1
    have hlo : T.Adj port (e lo).val := hpa lo (pathGraph_adj.mpr (Or.inr (by
      dsimp [lo]
      omega)))
    have hup : T.Adj port (e up).val := hpa up (pathGraph_adj.mpr (Or.inl rfl))
    have hne : (e lo).val ≠ (e up).val := by
      intro he
      have hh := congrArg Fin.val (e.injective (Subtype.ext he))
      dsimp [lo, up] at hh
      omega
    have hn (z : C.val.supp) : root ≠ z.val := by
      intro hz
      exact C.property _ z.property (hz ▸ hr)
    have hbranch : Branch T port := ⟨⟨root, hpr⟩, ⟨(e lo).val, hlo⟩, ⟨(e up).val, hup⟩,
      fun h => hn (e lo) (congrArg Subtype.val h),
      fun h => hn (e up) (congrArg Subtype.val h),
      fun h => hne (congrArg (fun x : T.neighborSet port => x.val) h)⟩
    exact hpout (mem_branchCore hbranch)
  have hchoose : ∃ f : pathGraph (m + 1) ≃g C.val.toSimpleGraph, f 0 = a := by
    rcases hpos with h0 | hm
    · refine ⟨e, ?_⟩
      rw [show (0 : Fin (m + 1)) = i from Fin.ext h0.symm, e.apply_symm_apply]
    · refine ⟨(reverse_path (m + 1)).trans e, ?_⟩
      change e ((0 : Fin (m + 1)).rev) = a
      rw [show (0 : Fin (m + 1)).rev = i from Fin.ext (by rw [Fin.val_rev]; simp; omega),
        e.apply_symm_apply]
  obtain ⟨f, hf⟩ := hchoose
  refine ⟨⟨m, f, root, hr, by rw [hf]; exact hpr, ?_⟩⟩
  intro u v hv huv
  have hu := C.property u.val u.property
  have hcmp : OneJoinedPathTrees.component T (crossingGraph (branchCore T)).edgeSet x =
      OneJoinedPathTrees.component T (crossingGraph (branchCore T)).edgeSet u.val := by
    have hx' := (ConnectedComponent.mem_supp_iff _ _).mp hx
    have hu' := (ConnectedComponent.mem_supp_iff _ _).mp u.property
    exact hx'.trans hu'.symm
  have he := huniq (u.val, v) ⟨hu, hv, huv, hcmp⟩
  exact ⟨Subtype.ext ((congrArg Prod.fst he).trans (congrArg Subtype.val hf).symm),
    congrArg Prod.snd he⟩

private theorem adjacent_of_same_leg {V : Type*} {T : SimpleGraph V} {C : BranchLeg T}
    (L : OrderedLeg C) {u v : Fin (L.lengthMinusOne + 1)} :
    T.Adj (L.label u).val (L.label v).val ↔ u.val + 1 = v.val ∨ v.val + 1 = u.val := by
  rw [← pathGraph_adj, ← L.label.map_adj_iff]
  change _ ↔ (residual T (branchCore T)).Adj (L.label u).val (L.label v).val
  rw [deleteEdges_adj]
  exact ⟨fun h => ⟨h, fun hcross => hcross.elim
    (fun h' => C.property _ (L.label u).property h'.1)
    (fun h' => C.property _ (L.label v).property h'.1)⟩, And.left⟩

private theorem outside_edge_stays_component {V : Type*} {T : SimpleGraph V}
    {x y : V} (hx : x ∉ branchCore T) (hy : y ∉ branchCore T) (he : T.Adj x y) :
    (residual T (branchCore T)).connectedComponentMk x =
      (residual T (branchCore T)).connectedComponentMk y :=
  OneJoinedPathTrees.same_component_of_uncut he (fun hc => hc.elim
    (fun h => hx h.1) (fun h => hy h.1))

private theorem leg_leaf_iff_last {V : Type*} {T : SimpleGraph V} {C : BranchLeg T}
    (L : OrderedLeg C) (i : Fin (L.lengthMinusOne + 1)) :
    Nat.card (T.neighborSet (L.label i).val) = 1 ↔ i.val = L.lengthMinusOne := by
  rw [leaf_iff_unique_neighbor]
  have hnext (hlt : i.val < L.lengthMinusOne) :
      ∃ v, T.Adj (L.label i).val v ∧ v ≠ L.root ∧ v ∈ C.val.supp := by
    let k : Fin (L.lengthMinusOne + 1) := ⟨i.val + 1, by omega⟩
    refine ⟨(L.label k).val, (adjacent_of_same_leg L).mpr (Or.inl rfl), ?_, (L.label k).property⟩
    exact fun he => C.property _ (L.label k).property (he.symm ▸ L.root_mem)
  have hprev (h0 : 0 < i.val) :
      T.Adj (L.label i).val (L.label ⟨i.val - 1, by have := i.isLt; omega⟩).val :=
    (adjacent_of_same_leg L).mpr (Or.inr (by simp; omega))
  constructor
  · rintro ⟨v, _, hv⟩
    by_contra hn
    have hlt : i.val < L.lengthMinusOne := by have := i.isLt; omega
    obtain ⟨w, hw, hwr, _⟩ := hnext hlt
    by_cases h0 : i.val = 0
    · have he : i = 0 := Fin.ext h0
      have hroot : T.Adj (L.label i).val L.root := he.symm ▸ L.attaches
      exact hwr ((hv w hw).trans (hv L.root hroot).symm)
    let previous : Fin (L.lengthMinusOne + 1) := ⟨i.val - 1, by have := i.isLt; omega⟩
    have hwEq : (L.label previous).val = w := (hv _ (hprev (by omega))).trans (hv _ hw).symm
    -- The witness supplied by the next index is distinct from the previous index.
    have hwNext : w = (L.label ⟨i.val + 1, by omega⟩).val := by
      apply hv _ hw |>.trans
      exact (hv _ ((adjacent_of_same_leg L).mpr (Or.inl rfl))).symm
    have hinj := congrArg Fin.val (L.label.injective
      (Subtype.ext (hwEq.trans hwNext)))
    change i.val - 1 = i.val + 1 at hinj
    omega
  · intro hi
    by_cases h0 : i.val = 0
    · have he : i = 0 := Fin.ext h0
      refine ⟨L.root, he.symm ▸ L.attaches, fun w hw => ?_⟩
      by_cases hK : w ∈ branchCore T
      · exact (L.unique_attach _ _ hK hw).2
      have hc := outside_edge_stays_component (C.property _ (L.label i).property) hK hw
      have hwC : w ∈ C.val.supp := (ConnectedComponent.mem_supp_iff _ _).mpr
        (hc.symm.trans ((ConnectedComponent.mem_supp_iff _ _).mp (L.label i).property))
      let j := L.label.symm ⟨w, hwC⟩
      have hj0 : j.val = 0 := by have := j.isLt; omega
      have hj : L.label j = ⟨w, hwC⟩ := L.label.apply_symm_apply _
      have hstep := (adjacent_of_same_leg L).mp (show T.Adj (L.label i).val (L.label j).val by
        rw [hj]; exact hw)
      omega
    · let k : Fin (L.lengthMinusOne + 1) := ⟨i.val - 1, by have := i.isLt; omega⟩
      refine ⟨(L.label k).val, hprev (by omega), fun w hw => ?_⟩
      by_cases hK : w ∈ branchCore T
      · have he := L.label.injective (L.unique_attach _ _ hK hw).1
        exact (h0 (congrArg Fin.val he)).elim
      have hc := outside_edge_stays_component (C.property _ (L.label i).property) hK hw
      have hwC : w ∈ C.val.supp := (ConnectedComponent.mem_supp_iff _ _).mpr
        (hc.symm.trans ((ConnectedComponent.mem_supp_iff _ _).mp (L.label i).property))
      let j := L.label.symm ⟨w, hwC⟩
      have hj : L.label j = ⟨w, hwC⟩ := L.label.apply_symm_apply _
      have hstep := (adjacent_of_same_leg L).mp (show T.Adj (L.label i).val (L.label j).val by
        rw [hj]; exact hw)
      have hji : j = k := Fin.ext (by have := j.isLt; dsimp [k]; omega)
      exact (congrArg Subtype.val hj).symm.trans (congrArg (fun t => (L.label t).val) hji)

private theorem orderedLeg_prefix {V : Type*} {T : SimpleGraph V} {C : BranchLeg T}
    (L : OrderedLeg C) (i k : Fin (L.lengthMinusOne + 1)) (hik : i.val ≤ k.val) :
    ∃ q : T.Path L.root (L.label k).val, (L.label i).val ∈ q.val.support := by
  have aux (m : ℕ) : ∀ hm : m < L.lengthMinusOne + 1,
      ∃ q : T.Path L.root (L.label ⟨m, hm⟩).val,
        ∀ v, v ∈ q.val.support ↔ v = L.root ∨
          ∃ u : Fin (L.lengthMinusOne + 1), u.val ≤ m ∧ (L.label u).val = v := by
    induction m with
    | zero =>
      intro hm
      have hr : L.root ∉ ((Walk.nil : T.Walk (L.label 0).val (L.label 0).val)).support := by
        simp
        intro he
        exact C.property _ (L.label 0).property (he ▸ L.root_mem)
      refine ⟨⟨Walk.cons L.attaches.symm Walk.nil, Walk.IsPath.nil.cons hr⟩, ?_⟩
      intro v
      change v ∈ [L.root, (L.label 0).val] ↔
        v = L.root ∨ ∃ u : Fin (L.lengthMinusOne + 1), u.val ≤ 0 ∧ (L.label u).val = v
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      apply or_congr_right
      constructor
      · intro hv
        exact ⟨0, le_rfl, hv.symm⟩
      · rintro ⟨u, hu, he⟩
        have hu0 : u = 0 := Fin.ext (Nat.eq_zero_of_le_zero hu)
        simpa only [hu0] using he.symm
    | succ m ih =>
      intro hm
      have hprev : m < L.lengthMinusOne + 1 := by omega
      obtain ⟨q, hq⟩ := ih hprev
      let j : Fin (L.lengthMinusOne + 1) := ⟨m + 1, hm⟩
      have he : T.Adj (L.label ⟨m, hprev⟩).val (L.label j).val :=
        (adjacent_of_same_leg L).mpr (Or.inl rfl)
      have hn : (L.label j).val ∉ q.val.support := by
        intro hmem
        rcases (hq _).mp hmem with hroot | ⟨u, hu, heq⟩
        · exact C.property _ (L.label j).property (hroot.symm ▸ L.root_mem)
        have hidx := congrArg Fin.val (L.label.injective (Subtype.ext heq))
        change u.val = m + 1 at hidx
        omega
      refine ⟨⟨q.val.concat he, q.property.concat hn he⟩, ?_⟩
      intro v
      rw [Walk.support_concat, List.mem_append, List.mem_singleton, hq]
      constructor
      · rintro ((hr | ⟨u, hu, heq⟩) | hj)
        · exact Or.inl hr
        · exact Or.inr ⟨u, by omega, heq⟩
        · exact Or.inr ⟨j, le_rfl, hj.symm⟩
      · rintro (hr | ⟨u, hu, heq⟩)
        · exact Or.inl (Or.inl hr)
        by_cases hum : u.val ≤ m
        · exact Or.inl (Or.inr ⟨u, hum, heq⟩)
        have huj : u = j := Fin.ext (by dsimp [j]; omega)
        right
        change v = (L.label j).val
        simpa only [huj] using heq.symm
  obtain ⟨q, hq⟩ := aux k.val k.isLt
  exact ⟨q, (hq _).mpr (Or.inr ⟨i, hik, rfl⟩)⟩

private abbrev Leaf {V : Type*} (T : SimpleGraph V) :=
  {v : V // Nat.card (T.neighborSet v) = 1}

private theorem component_eq_of_common_vertex {V : Type*} {T : SimpleGraph V}
    {C D : BranchLeg T} {v : V} (hc : v ∈ C.val.supp) (hd : v ∈ D.val.supp) : C = D :=
  Subtype.ext (((ConnectedComponent.mem_supp_iff _ _).mp hc).symm.trans
    ((ConnectedComponent.mem_supp_iff _ _).mp hd))

private structure TreeLayout {V : Type*} (T : SimpleGraph V) (p : ℕ)
    extends PendantPaths T p where
  hub : Fin p → {v : V // v ∈ branchCore T}
  leg_adj : ∀ (j k : Fin p) (i : Fin (length j)) (t : Fin (length k)),
    T.Adj (vertex ⟨j, i⟩).val (vertex ⟨k, t⟩).val ↔
      j = k ∧ (i.val + 1 = t.val ∨ t.val + 1 = i.val)
  core_adj : ∀ (j : Fin p) (i : Fin (length j)) (c : {v : V // v ∈ branchCore T}),
    T.Adj (vertex ⟨j, i⟩).val c.val ↔ i.val = 0 ∧ c = hub j

private theorem treeLayout_exists {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {p : ℕ} (hp : leafCount T = p) {b : V} (hb : Branch T b) :
    Nonempty (TreeLayout T p) := by
  classical
  let O (C : BranchLeg T) : OrderedLeg C :=
    (orderedLeg_exists hT (branchCore_connected hT hb) C).some
  let f (C : BranchLeg T) : Leaf T :=
    ⟨(O C |>.label (Fin.last (O C).lengthMinusOne)).val,
      (leg_leaf_iff_last (O C) (Fin.last _)).mpr rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro C D he
      have heq : (f C).val = (f D).val := congrArg Subtype.val he
      exact component_eq_of_common_vertex ((O C).label _).property
        (heq.symm ▸ ((O D).label _).property)
    · intro v
      have hv : v.val ∉ branchCore T := fun hc => core_vertex_not_leaf hc v.property
      let C := outsideComponentOf (T := T) v.val hv
      have hvC : v.val ∈ C.val.supp := (ConnectedComponent.mem_supp_iff _ _).mpr rfl
      let i := (O C).label.symm ⟨v.val, hvC⟩
      have he : (O C).label i = ⟨v.val, hvC⟩ := (O C).label.apply_symm_apply _
      have hi : i = Fin.last _ := Fin.ext ((leg_leaf_iff_last (O C) i).mp
        (show Nat.card (T.neighborSet ((O C).label i).val) = 1 by rw [he]; exact v.property))
      rw [hi] at he
      refine ⟨C, Subtype.ext ?_⟩
      change ((O C).label (Fin.last _)).val = v.val
      exact congrArg Subtype.val he
  let := Fintype.ofFinite (BranchLeg T)
  have hcount : Fintype.card (BranchLeg T) = p := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.ofBijective f hf)]
    exact hp
  let ec := (Fintype.equivFinOfCardEq hcount).symm
  let L (j : Fin p) := O (ec j)
  let length (j : Fin p) := (L j).lengthMinusOne + 1
  let vert (x : Σ j, Fin (length j)) : {v : V // v ∉ branchCore T} :=
    ⟨((L x.1).label x.2).val, (ec x.1).property _ ((L x.1).label x.2).property⟩
  have hv : Function.Bijective vert := by
    constructor
    · rintro ⟨j, i⟩ ⟨k, t⟩ he
      have he' : ((L j).label i).val = ((L k).label t).val := congrArg Subtype.val he
      have hjk : j = k := ec.injective (component_eq_of_common_vertex
        ((L j).label i).property (he'.symm ▸ ((L k).label t).property))
      subst k
      exact congrArg (Sigma.mk j) ((L j).label.injective (Subtype.ext he'))
    · intro v
      let C := outsideComponentOf (T := T) v.val v.property
      let j := ec.symm C
      have hc : ec j = C := ec.apply_symm_apply C
      have hvC : v.val ∈ (ec j).val.supp := by
        rw [hc]
        exact (ConnectedComponent.mem_supp_iff _ _).mpr rfl
      let i := (L j).label.symm ⟨v.val, hvC⟩
      refine ⟨⟨j, i⟩, Subtype.ext ?_⟩
      change ((L j).label i).val = v.val
      exact congrArg Subtype.val ((L j).label.apply_symm_apply ⟨v.val, hvC⟩)
  refine ⟨⟨⟨length, fun j => Nat.succ_pos _, Equiv.ofBijective vert hv, ?_⟩,
    fun j => ⟨(L j).root, (L j).root_mem⟩, ?_, ?_⟩⟩
  · intro j i k hik
    obtain ⟨q, hq⟩ := orderedLeg_prefix (L j) i k hik
    exact ⟨(L j).root, (L j).root_mem, q, hq⟩
  · intro j k i t
    change T.Adj ((L j).label i).val ((L k).label t).val ↔
      j = k ∧ (i.val + 1 = t.val ∨ t.val + 1 = i.val)
    by_cases h : j = k
    · subst k
      simp only [true_and]
      exact adjacent_of_same_leg (L j)
    constructor
    · intro he
      have hc := outside_edge_stays_component (vert ⟨j, i⟩).property (vert ⟨k, t⟩).property he
      have h' : (ec j).val = (ec k).val :=
        (((ConnectedComponent.mem_supp_iff _ _).mp ((L j).label i).property).symm.trans hc).trans
          ((ConnectedComponent.mem_supp_iff _ _).mp ((L k).label t).property)
      exact (h (ec.injective (Subtype.ext h'))).elim
    · exact fun he => (h he.1).elim
  · intro j i c
    change T.Adj ((L j).label i).val c.val ↔ i.val = 0 ∧
      c = ⟨(L j).root, (L j).root_mem⟩
    constructor
    · intro hadj
      obtain ⟨hi, hc⟩ := (L j).unique_attach _ _ c.property hadj
      exact ⟨congrArg Fin.val ((L j).label.injective hi), Subtype.ext hc⟩
    · rintro ⟨hi, rfl⟩
      have he : i = 0 := Fin.ext hi
      simpa only [he] using (L j).attaches

private theorem no_branch_leafCount_le_two {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (h : ∀ v, ¬ Branch T v) : leafCount T ≤ 2 := by
  classical
  have hd (v : V) : OneJoinedPathTrees.degree T v ≤ 2 := by
    by_contra! hd
    let := Fintype.ofFinite (T.neighborSet v)
    change 2 < (T.neighborSet v).ncard at hd
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hd
    exact h v (Fintype.two_lt_card_iff.mp hd)
  obtain ⟨m, ⟨e⟩⟩ := OneJoinedPathTrees.path_of_degree_le_two hT hd
  have hb (v : Leaf T) : (e.symm v.val).val = 0 ∨ (e.symm v.val).val = m := by
    let j := e.symm v.val
    change j.val = 0 ∨ j.val = m
    by_contra! hj
    let i : Fin (m + 1) := ⟨j.val - 1, by have := j.isLt; omega⟩
    let k : Fin (m + 1) := ⟨j.val + 1, by have := j.isLt; omega⟩
    have hi : (pathGraph (m + 1)).Adj j i := pathGraph_adj.mpr (Or.inr (by dsimp [i]; omega))
    have hk : (pathGraph (m + 1)).Adj j k := pathGraph_adj.mpr (Or.inl rfl)
    obtain ⟨u, _, hu⟩ := (leaf_iff_unique_neighbor T _).mp v.property
    have hi' := e.map_adj_iff.mpr hi
    have hk' := e.map_adj_iff.mpr hk
    rw [show e j = v.val from e.apply_symm_apply _] at hi' hk'
    have he := congrArg Fin.val (e.injective ((hu _ hi').trans (hu _ hk').symm))
    dsimp [i, k] at he
    omega
  let f (v : Leaf T) : Bool := decide ((e.symm v.val).val = 0)
  change Nat.card (Leaf T) ≤ 2
  have hc : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  rw [← hc]
  apply Nat.card_le_card_of_injective f
  intro v w hvw
  apply Subtype.ext
  apply e.symm.injective
  apply Fin.ext
  have he : ((e.symm v.val).val = 0) ↔ (e.symm w.val).val = 0 := by
    simpa [f, decide_eq_decide] using hvw
  rcases hb v with h0 | hm
  · exact h0.trans (he.mp h0).symm
  rcases hb w with h0 | hw
  · exact (he.mpr h0).trans h0.symm
  · exact hm.trans hw.symm

private theorem layout_length_sum {V : Type*} [Fintype V] {T : SimpleGraph V} {p : ℕ}
    (P : PendantPaths T p) :
    (∑ j, P.length j) + Nat.card (branchCore T) = Fintype.card V := by
  classical
  have h := Nat.card_congr P.vertex
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma] at h
  simp only [Fintype.card_fin] at h
  rw [h]
  have htotal := Set.ncard_add_ncard_compl (branchCore T)
  rw [Nat.card_eq_fintype_card] at htotal
  exact add_comm _ _ |>.trans htotal

private theorem spider_iso_of_singleton_core {V : Type*} {T : SimpleGraph V} {p : ℕ}
    (L : TreeLayout T p) (b : branchCore T) (hs : ∀ c : branchCore T, c = b) :
    Nonempty (SpiderConnectedForcing.spider L.length ≃g T) := by
  classical
  let f : SpiderConnectedForcing.V L.length → V
    | none => b.val
    | some x => (L.vertex x).val
  have hf : Function.Bijective f := by
    constructor
    · rintro (_ | u) (_ | v) h
      · rfl
      · change b.val = (L.vertex v).val at h
        exact ((L.vertex v).property (h ▸ b.property)).elim
      · change (L.vertex u).val = b.val at h
        exact ((L.vertex u).property (h.symm ▸ b.property)).elim
      · exact congrArg some (L.vertex.injective (Subtype.ext h))
    · intro v
      by_cases hv : v ∈ branchCore T
      · exact ⟨none, (congrArg Subtype.val (hs ⟨v, hv⟩)).symm⟩
      obtain ⟨x, hx⟩ := L.vertex.surjective ⟨v, hv⟩
      exact ⟨some x, congrArg Subtype.val hx⟩
  refine ⟨⟨Equiv.ofBijective f hf, ?_⟩⟩
  rintro (_ | ⟨j, i⟩) (_ | ⟨k, t⟩)
  · exact iff_of_false (T.loopless.irrefl b.val) id
  · change T.Adj b.val (L.vertex ⟨k, t⟩).val ↔ t.val = 0
    rw [adj_comm, L.core_adj, hs (L.hub k)]
    simp
  · change T.Adj (L.vertex ⟨j, i⟩).val b.val ↔ i.val = 0
    rw [L.core_adj, hs (L.hub j)]
    simp
  · exact L.leg_adj j k i t

private theorem double_leafCount {p : ℕ} (hp : 4 ≤ p) (h : Fin p → ℕ)
    (hpos : ∀ j, 0 < h j) : leafCount (doubleTree h) = p := by
  classical
  let T := doubleTree h
  have hc (a : Bool) : Nat.card (T.neighborSet (.inl a)) ≠ 1 := by
    intro h1
    obtain ⟨w, _, hw⟩ := (leaf_iff_unique_neighbor T _).mp h1
    obtain ⟨x, y, _, hxy, _, _⟩ := double_centers_are_branches hp hpos a
    exact hxy (Subtype.ext ((hw x x.property).trans (hw y y.property).symm))
  have hl (j : Fin p) (i : Fin (h j)) :
      Nat.card (T.neighborSet (.inr ⟨j, i⟩)) = 1 ↔ i.val + 1 = h j := by
    rw [leaf_iff_no_children T (.inl false) doubleRank doubleParent
      double_parent_decreases double_parent_description (by simp)]
    constructor
    · intro hn
      by_contra hi
      have hz : i.val + 1 < h j := by have := i.isLt; omega
      apply hn
      refine ⟨.inr ⟨j, ⟨i.val + 1, hz⟩⟩, by simp, ?_⟩
      simp [doubleParent]
    · intro hi
      rintro ⟨(a | ⟨k, t⟩), hv, he⟩
      · simp [doubleParent] at he
      by_cases ht : t.val = 0
      · simp [doubleParent, ht] at he
      have he' := Sum.inr.inj (show (Sum.inr ⟨k, ⟨t.val - 1, by omega⟩⟩ : DoubleV h) =
        Sum.inr ⟨j, i⟩ by simpa [doubleParent, ht] using he)
      have hkj : k = j := congrArg Sigma.fst he'
      subst k
      have hval : t.val - 1 = i.val := congrArg Fin.val (Sigma.mk.inj_iff.mp he').2.eq
      have htlt := t.isLt
      omega
  change Nat.card (Leaf T) = p
  let terminal (j : Fin p) : Fin (h j) := ⟨h j - 1, by have := hpos j; omega⟩
  let f (j : Fin p) : Leaf T :=
    ⟨.inr ⟨j, terminal j⟩, (hl j _).mpr (by dsimp [terminal]; have := hpos j; omega)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩), Nat.card_fin]
  · intro i j he
    exact congrArg Sigma.fst (Sum.inr.inj (congrArg Subtype.val he))
  · rintro ⟨(a | ⟨j, i⟩), hv⟩
    · exact (hc a hv).elim
    have hv' := (hl j i).mp hv
    have he : terminal j = i := Fin.ext (by dsimp [terminal]; omega)
    exact ⟨j, Subtype.ext (by simp [f, he])⟩

/-- No tree dominates coefficientwise once the order is at least the stated bound. -/
theorem result : claim := by
  classical
  intro p n hp hn V _ T hT hV hleaf
  obtain ⟨b, hb⟩ : ∃ b, Branch T b := by
    by_contra! h
    have := no_branch_leafCount_le_two hT h
    omega
  let b₀ : branchCore T := ⟨b, mem_branchCore hb⟩
  obtain ⟨L⟩ := treeLayout_exists hT hleaf hb
  have hB : 0 < p.choose 2 := Nat.choose_pos (by omega)
  have hn' : p + 2 ≤ n := by
    have h3 : 2 ≤ p.choose 2 := by
      have hc : Nat.choose 3 2 ≤ Nat.choose p 2 := Nat.choose_le_choose 2 (by omega)
      norm_num at hc
      omega
    have hmul : p * 2 ≤ p * p.choose 2 := Nat.mul_le_mul_left _ h3
    omega
  by_cases hs : ∀ c : branchCore T, c = b₀
  · obtain ⟨e⟩ := spider_iso_of_singleton_core L b₀ hs
    have he := CrossingSmallestOrder.coefficient_iso
      (SpiderConnectedForcing.spider L.length) T e p
    rw [spider_coefficient_at_leaves L.length (by omega) L.positive] at he
    let i₀ : Fin p := ⟨0, by omega⟩
    let d : Fin p → ℕ := Function.update (fun _ => 1) i₀ (n - p - 1)
    have hdpos (j : Fin p) : 0 < d j := by
      by_cases hj : j = i₀
      · subst j; simp [d]; omega
      · simp [d, hj]
    have hdsum : (∑ j, d j) = n - 2 := by
      have hrest : ∀ j ∈ univ.erase i₀, d j = 1 := fun j hj => by
        simp [d, (mem_erase.mp hj).1]
      rw [← sum_erase_add univ d (mem_univ i₀), sum_const_nat hrest]
      simp [d, card_erase_of_mem, Fintype.card_fin]
      omega
    refine ⟨DoubleV d, inferInstance, doubleTree d, double_isTree d, ?_,
      double_leafCount (by omega) d hdpos, p, ?_⟩
    · simp [DoubleV, Fintype.card_sigma, hdsum]
      omega
    rw [← he, double_coefficient_at_leaves (by omega) hdpos]
    omega
  · obtain ⟨c₀, hc⟩ := not_forall.mp hs
    have htwo : 2 ≤ Nat.card (branchCore T) := by
      let := Fintype.ofFinite (branchCore T)
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨c₀, b₀, hc⟩⟩
    obtain ⟨a, ha, hasum, -, hseparate⟩ := balanced_prefix_choices_dominate hp hn
    let d (j : Fin p) := a j - 1
    have hdpos (j : Fin p) : 0 < d j := by have := ha j; dsimp [d]; omega
    have hdj (j : Fin p) : d j + 1 = a j := by have := ha j; dsimp [d]; omega
    have hdsum : (∑ j, d j) + 1 = n := by
      have hsum : (∑ j, a j) = (∑ j, d j) + p := by
        simp [← hdj, sum_add_distrib]
      omega
    have hcard : Fintype.card (SpiderConnectedForcing.V d) = n := by
      simpa [SpiderConnectedForcing.V, Fintype.card_sigma] using hdsum
    have hlen := layout_length_sum L.toPendantPaths
    have hsum : (∑ j, (L.length j + 1)) ≤ n + p - 2 := by
      rw [sum_add_distrib]
      simp
      omega
    have hcmp := hseparate (fun j => L.length j + 1) (fun _ => Nat.succ_pos _) hsum
    rw [show a = (fun j => d j + 1) from funext fun j => (hdj j).symm,
      spider_prefixChoices_card d (by omega) hdpos] at hcmp
    have hforce := (forcing_count_le_prefix_product hT.isAcyclic L.toPendantPaths).trans_lt hcmp
    exact ⟨_, inferInstance, _, spider_isTree d, hcard, spider_leafCount d (by omega) hdpos,
      exists_larger_coefficient T _ hV.le hcard.le hforce⟩

end D5.S3.Combinatorics.Graph.ZeroForcing.GreatestTreeObstruction
