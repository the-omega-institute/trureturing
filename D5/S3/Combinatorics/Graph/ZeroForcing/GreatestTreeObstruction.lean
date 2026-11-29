/- GID: D5/S3/Combinatorics/Graph/ZeroForcing/GreatestTreeObstruction
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/ZeroForcing/GreatestTreeObstruction
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Algebra.Polynomial.BigOperators]
   utility: none
   digest: Coefficientwise domination among trees with a fixed order and leaf count. -/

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
  rw [SpiderConnectedForcing.result hp hpos, coeff_X_pow_mul', Nat.sub_self, ite_eq_left (show p ≤ p from le_rfl),
    coeff_add, coeff_X_mul_zero, zero_add, finsetSum_coeff]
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

end D5.S3.Combinatorics.Graph.ZeroForcing.GreatestTreeObstruction
