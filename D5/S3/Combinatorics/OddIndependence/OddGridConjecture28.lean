/- GID: D5/S3/Combinatorics/OddIndependence/OddGridConjecture28
   generality: G
   mirror-B: D5/B/S3/Combinatorics/OddIndependence/OddGridConjecture28
   mirror-E: none(waiver:odd-grid-conjecture-twenty-eight)
   anchors: [D5/S3/Combinatorics/OddIndependence/OddCubeSyndrome, mathlib/module/Mathlib.Combinatorics.Enumerative.DoubleCounting, mathlib/module/Mathlib.Combinatorics.SimpleGraph.Clique, mathlib/module/Mathlib.Data.Fin.VecNotation, mathlib/module/Mathlib.Data.Nat.Log, mathlib/module/Mathlib.Data.Set.Card, mathlib/module/Mathlib.Data.ZMod.Basic, mathlib/module/Mathlib.InformationTheory.Hamming, mathlib/module/Mathlib.Logic.Equiv.Fin.Basic, mathlib/module/Mathlib.Order.Filter.AtTopBot.Archimedean, mathlib/module/Mathlib.Tactic.FieldSimp, mathlib/module/Mathlib.Tactic.GCongr, mathlib/module/Mathlib.Tactic.Linarith, mathlib/module/Mathlib.Tactic.NormNum, mathlib/module/Mathlib.Tactic.Positivity, mathlib/module/Mathlib.Tactic.Ring, mathlib/module/Mathlib.Topology.Algebra.Order.Field, mathlib/module/Mathlib.Topology.Order.LiminfLimsup]
   utility: none
   digest: The odd-independence density of integer grids tends to one half. -/

import D5.S3.Combinatorics.OddIndependence.OddCubeSyndrome
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.InformationTheory.Hamming
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.LiminfLimsup

/-! Odd-independence density of integer grids with arbitrary translated boxes. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

open Filter Topology

namespace D5.S3.Combinatorics.OddIndependence.OddGridConjecture28

open D5.S3.Combinatorics.OddIndependence.OddCubeSyndrome

abbrev Vertex (d : ℕ) := Fin d → ℤ

/-- The nearest-neighbor graph on the full integer lattice. -/
def grid (d : ℕ) : SimpleGraph (Vertex d) where
  Adj x y := ∃ i, (y i = x i + 1 ∨ y i = x i - 1) ∧
    ∀ j, j ≠ i → y j = x j
  symm.symm := by
    rintro x y ⟨i, hi, h⟩
    exact ⟨i, by omega, fun j hj => (h j hj).symm⟩
  loopless.irrefl := by
    rintro x ⟨i, hi, _⟩
    omega

private def step {d : ℕ} (x : Vertex d) (i : Fin d) (s : Bool) : Vertex d :=
  Function.update x i (x i + if s then 1 else -1)

private theorem step_adj {d : ℕ} (x : Vertex d) (i : Fin d) (s : Bool) :
    (grid d).Adj x (step x i s) := by
  refine ⟨i, ?_, fun j hj => Function.update_of_ne hj _ _⟩
  cases s <;> simp [step, sub_eq_add_neg]

private theorem step_injective {d : ℕ} (x : Vertex d) :
    Function.Injective (fun p : Fin d × Bool => step x p.1 p.2) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  have hi := congrFun h i
  by_cases hij : i = j
  · subst j
    simp only [step, Function.update_self, add_right_inj] at hi
    cases s <;> cases t <;> simp_all
  · simp only [step, Function.update_self, Function.update_of_ne hij] at hi
    cases s <;> simp at hi

/-- Index the open neighborhood by the coordinate and the sign of the unit step. -/
private noncomputable def gridNeighbors {d : ℕ} (x : Vertex d) :
    Fin d × Bool ≃ (grid d).neighborSet x :=
  Equiv.ofBijective (fun p => ⟨step x p.1 p.2, step_adj x p.1 p.2⟩) (by
    constructor
    · intro p q h
      exact step_injective x (congrArg Subtype.val h)
    · rintro ⟨y, i, hi, h⟩
      rcases hi with hi | hi
      · refine ⟨(i, true), Subtype.ext (funext fun j => ?_)⟩
        by_cases hj : j = i
        · subst j
          simpa [step] using hi.symm
        · simpa [step, Function.update_of_ne hj] using (h j hj).symm
      · refine ⟨(i, false), Subtype.ext (funext fun j => ?_)⟩
        by_cases hj : j = i
        · subst j
          simpa [step, sub_eq_add_neg] using hi.symm
        · simpa [step, Function.update_of_ne hj] using (h j hj).symm)

private theorem grid_degree {d : ℕ} (x : Vertex d) : ((grid d).neighborSet x).ncard = 2 * d := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (gridNeighbors x)]
  simp [Nat.card_eq_fintype_card, mul_comm]

private theorem grid_neighbors_finite {d : ℕ} (x : Vertex d) : ((grid d).neighborSet x).Finite := by
  let : Finite ((grid d).neighborSet x) := Finite.of_equiv _ (gridNeighbors x)
  exact Set.toFinite _

private def grayTable (t : Fin 4) : Fin 2 → ZMod 2 :=
  ![![0, 0], ![0, 1], ![1, 1], ![1, 0]] t

private theorem gray_bijective : Function.Bijective grayTable := by decide

private theorem gray_adj_table : ∀ (a b : Fin 4),
    hammingDist (grayTable a) (grayTable b) = 1 ↔ b = a + 1 ∨ b = a + 3 := by decide

private theorem gray_steps_distinct : ∀ (a : Fin 4), a + 1 ≠ a + 3 := by decide

private def residue (x : ℤ) : Fin 4 :=
  ⟨(x % 4).toNat, by omega⟩

private theorem residue_add_one (x : ℤ) : residue (x + 1) = residue x + 1 := by
  apply Fin.ext
  change ((x + 1) % 4).toNat = ((x % 4).toNat + 1) % 4
  omega

private theorem residue_sub_one (x : ℤ) : residue (x - 1) = residue x + 3 := by
  apply Fin.ext
  change ((x - 1) % 4).toNat = ((x % 4).toNat + 3) % 4
  omega

/-- Coordinatewise Gray encoding of the residue vector modulo four. -/
private def gray {d : ℕ} (x : Vertex d) : Word (2 * d) :=
  fun k => grayTable (residue (x (finProdFinEquiv.symm k).2))
    (finProdFinEquiv.symm k).1

private def grayBlock {d : ℕ} (z : Word (2 * d)) (i : Fin d) : Fin 2 → ZMod 2 :=
  fun b => z (finProdFinEquiv (b, i))

@[simp] private theorem grayBlock_gray {d : ℕ} (x : Vertex d) (i : Fin d) :
    grayBlock (gray x) i = grayTable (residue (x i)) := by
  funext b
  simp [grayBlock, gray]

private theorem grayBlock_equal_iff {d : ℕ} (z w : Word (2 * d)) :
    z = w ↔ ∀ i, grayBlock z i = grayBlock w i := by
  constructor
  · rintro rfl i
    rfl
  · intro h
    funext k
    obtain ⟨⟨b, i⟩, rfl⟩ := finProdFinEquiv.surjective k
    exact congrFun (h i) b

private theorem cube_adj_blocks {d : ℕ} (z w : Word (2 * d)) :
    (cube (2 * d)).Adj z w ↔ ∃ i, (cube 2).Adj (grayBlock z i) (grayBlock w i) ∧
      ∀ j, j ≠ i → grayBlock z j = grayBlock w j := by
  rw [adj_iff_one_coordinate]
  constructor
  · rintro ⟨k, hk, h⟩
    obtain ⟨⟨b, i⟩, rfl⟩ := finProdFinEquiv.surjective k
    refine ⟨i, adj_iff_one_coordinate.2 ⟨b, hk, ?_⟩, ?_⟩
    · intro c hc
      exact h _ (fun he => hc (congrArg Prod.fst (finProdFinEquiv.injective he)))
    · intro j hj
      funext c
      exact h _ (fun he => hj (congrArg Prod.snd (finProdFinEquiv.injective he)))
  · rintro ⟨i, hi, h⟩
    obtain ⟨b, hb, he⟩ := adj_iff_one_coordinate.1 hi
    refine ⟨finProdFinEquiv (b, i), hb, ?_⟩
    intro k hk
    obtain ⟨⟨c, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    by_cases hj : j = i
    · subst j
      exact he c (fun hc => hk (by rw [hc]))
    · exact congrFun (h j hj) c

private theorem gray_adj {d : ℕ} {x y : Vertex d} (h : (grid d).Adj x y) :
    (cube (2 * d)).Adj (gray x) (gray y) := by
  obtain ⟨i, hi, h⟩ := h
  refine (cube_adj_blocks _ _).2 ⟨i, ?_, ?_⟩
  · rw [grayBlock_gray, grayBlock_gray]
    change hammingDist _ _ = 1
    rw [gray_adj_table]
    rcases hi with hi | hi
    · left
      rw [hi, residue_add_one]
    · right
      rw [hi, residue_sub_one]
  · intro j hj
    simp [h j hj]

private theorem gray_step_injective {d : ℕ} (x : Vertex d) :
    Function.Injective (fun p : Fin d × Bool => gray (step x p.1 p.2)) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  have he := gray_bijective.1
  have hres := he (by simpa only [grayBlock_gray] using congrArg (fun z => grayBlock z i) h)
  change residue (step x i s i) = residue (step x j t i) at hres
  by_cases hij : i = j
  · subst j
    cases s <;> cases t
    · rfl
    · exfalso
      apply gray_steps_distinct (residue (x i))
      simpa [step, ← sub_eq_add_neg, residue_add_one, residue_sub_one] using hres.symm
    · exfalso
      apply gray_steps_distinct (residue (x i))
      simp [step, ← sub_eq_add_neg, residue_add_one, residue_sub_one] at hres
    · rfl
  · have hh := gray_adj_table (residue (x i)) (residue (step x i s i))
    have ha : hammingDist (grayTable (residue (x i))) (grayTable (residue (step x i s i))) = 1 := by
      apply hh.mpr
      cases s <;> simp [step, ← sub_eq_add_neg, residue_sub_one, residue_add_one]
    have hsame : residue (step x i s i) = residue (x i) := by
      simpa [step, Function.update_of_ne hij] using
        (he (by simpa only [grayBlock_gray] using congrArg (fun z => grayBlock z i) h) :
          residue (step x i s i) = residue (step x j t i))
    simp [hsame] at ha

/-- The Gray map induces a bijection of open neighborhoods at every grid vertex. -/
private noncomputable def grayNeighbors {d : ℕ} (x : Vertex d) :
    (grid d).neighborSet x ≃ (cube (2 * d)).neighborSet (gray x) :=
  Equiv.ofBijective (fun y => ⟨gray y, gray_adj (show (grid d).Adj x y from y.property)⟩) (by
    constructor
    · intro y z h
      obtain ⟨p, rfl⟩ := (gridNeighbors x).surjective y
      obtain ⟨q, rfl⟩ := (gridNeighbors x).surjective z
      exact congrArg (gridNeighbors x) (gray_step_injective x (congrArg Subtype.val h))
    · intro y
      obtain ⟨i, hi, he⟩ := (cube_adj_blocks _ _).1 y.property
      let t := Equiv.ofBijective grayTable gray_bijective
      let r := t.symm (grayBlock y.val i)
      have hr : grayTable r = grayBlock y.val i := t.apply_symm_apply _
      have hdir : r = residue (x i) + 1 ∨ r = residue (x i) + 3 := by
        rw [grayBlock_gray, ← hr] at hi
        exact (gray_adj_table _ _).1 hi
      have getStep (s : Bool)
          (hs : residue (x i + if s then 1 else -1) = r) :
          ∃ z : (grid d).neighborSet x, gray z = y.val := by
        refine ⟨⟨step x i s, step_adj x i s⟩, (grayBlock_equal_iff _ _).2 ?_⟩
        intro j
        by_cases hj : j = i
        · subst j
          simpa [step, hs] using hr
        · simpa [step, Function.update_of_ne hj] using he j hj
      obtain ⟨z, hz⟩ : ∃ z : (grid d).neighborSet x, gray z = y.val := by
        rcases hdir with h | h
        · exact getStep true (by simp [h, residue_add_one])
        · exact getStep false (by simp [h, ← sub_eq_add_neg, residue_sub_one])
      exact ⟨z, Subtype.ext hz⟩)

private theorem gray_selected_neighbors {d : ℕ} (x : Vertex d) (B : Set (Word (2 * d))) :
    ((grid d).neighborSet x ∩ gray ⁻¹' B).ncard =
      ((cube (2 * d)).neighborSet (gray x) ∩ B).ncard := by
  apply Set.ncard_congr (fun y _ => gray y)
  · exact fun y hy => ⟨gray_adj hy.1, hy.2⟩
  · intro y z hy hz h
    exact congrArg Subtype.val ((grayNeighbors x).injective
      (Subtype.ext h : grayNeighbors x ⟨y, hy.1⟩ = grayNeighbors x ⟨z, hz.1⟩))
  · intro y hy
    obtain ⟨z, hz⟩ := (grayNeighbors x).surjective ⟨y, hy.1⟩
    have he : gray z.val = y := congrArg Subtype.val hz
    exact ⟨z.val, ⟨z.property, by simpa [Set.mem_preimage, he] using hy.2⟩, he⟩

private theorem gray_pullback_oddIndependent {d : ℕ} {B : Set (Word (2 * d))}
    (h : IsOddIndependent (cube (2 * d)) B) :
    IsOddIndependent (grid d) (gray ⁻¹' B) := by
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.isIndepSet_iff]
    intro x hx y hy _ hadj
    exact h.1 hx hy (gray_adj hadj).ne (gray_adj hadj)
  · intro x hx
    refine ⟨(grid_neighbors_finite x).subset Set.inter_subset_left, ?_⟩
    rw [gray_selected_neighbors]
    exact (h.2 (gray x) hx).2

/-- In a translated interval of length four, each residue occurs exactly once. -/
private theorem residue_bijective (a : ℤ) :
    Function.Bijective (fun k : Fin 4 => residue (a + (k.val : ℤ))) := by
  apply Finite.injective_iff_bijective.1
  intro k l h
  apply Fin.ext
  have he := congrArg Fin.val h
  change ((a + (k.val : ℤ)) % 4).toNat = ((a + (l.val : ℤ)) % 4).toNat at he
  omega

private theorem gray_bijective_period {d : ℕ} (a : Vertex d) :
    Function.Bijective (fun t : Fin d → Fin 4 => gray (fun i => a i + (t i).val)) := by
  constructor
  · intro t u h
    funext i
    apply (residue_bijective (a i)).1
    apply gray_bijective.1
    simpa only [grayBlock_gray] using congrArg (fun z => grayBlock z i) h
  · intro y
    let e (i : Fin d) := Equiv.ofBijective _ (residue_bijective (a i))
    let γ := Equiv.ofBijective grayTable gray_bijective
    refine ⟨fun i => (e i).symm (γ.symm (grayBlock y i)), (grayBlock_equal_iff _ _).2 ?_⟩
    intro i
    rw [grayBlock_gray, show residue (a i + ((e i).symm (γ.symm (grayBlock y i))).val) =
      γ.symm (grayBlock y i) from (e i).apply_symm_apply _]
    exact γ.apply_symm_apply _

/-- Add a vector of offsets to the lower corner of a box. -/
private def boxPoint {d n : ℕ} (a : Vertex d) (t : Fin d → Fin n) : Vertex d :=
  fun i => a i + (t i).val

private theorem boxPoint_injective {d n : ℕ} (a : Vertex d) :
    Function.Injective (boxPoint (n := n) a) := by
  intro t u h
  funext i
  apply Fin.ext
  have he := congrFun h i
  dsimp [boxPoint] at he
  omega

/-- A side-`n` box with lower corner `a`, with no restriction on the translation. -/
noncomputable def box {d : ℕ} (a : Vertex d) (n : ℕ) : Finset (Vertex d) :=
  Finset.univ.map ⟨boxPoint (n := n) a, boxPoint_injective a⟩

private theorem mem_box {d n : ℕ} {a x : Vertex d} :
    x ∈ box a n ↔ ∀ i, a i ≤ x i ∧ x i < a i + (n : ℤ) := by
  classical
  simp only [box, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨t, rfl⟩ i
    have hi := (t i).isLt
    dsimp [boxPoint]
    omega
  · intro h
    refine ⟨fun i => ⟨(x i - a i).toNat, by have := h i; omega⟩, funext fun i => ?_⟩
    have := h i
    dsimp [boxPoint]
    omega

@[simp] private theorem card_box {d : ℕ} (a : Vertex d) (n : ℕ) : (box a n).card = n ^ d := by
  simp [box]

private theorem box_mono {d m n : ℕ} (a : Vertex d) (h : m ≤ n) : box a m ⊆ box a n := by
  intro x hx
  rw [mem_box] at hx ⊢
  intro i
  specialize hx i
  omega

open scoped Classical in
private noncomputable def selected {V : Type*} (S : Set V) (T : Finset V) : Finset V :=
  T.filter (· ∈ S)

@[simp] private theorem mem_selected {V : Type*} {S : Set V} {T : Finset V} {x : V} :
    x ∈ selected S T ↔ x ∈ T ∧ x ∈ S := by
  classical
  simp [selected]

private theorem selected_mono {V : Type*} (S : Set V) {T U : Finset V} (h : T ⊆ U) :
    selected S T ⊆ selected S U :=
  fun _ hx => mem_selected.2 ⟨h (mem_selected.1 hx).1, (mem_selected.1 hx).2⟩

/-- The fraction of selected vertices in a translated box. -/
noncomputable def boxDensity {d : ℕ} (S : Set (Vertex d)) (a : Vertex d) (n : ℕ) : ℝ :=
  ((selected S (box a n)).card : ℝ) / (n : ℝ)^d

/-- First take the supremum at each side length, then take the limsup. -/
noncomputable def upperDensity {d : ℕ} (S : Set (Vertex d)) : ℝ :=
  limsup (fun n => ⨆ a : Vertex d, boxDensity S a n) atTop

/-- The source's supremum over all odd-independent sets. -/
noncomputable def oddGridDensity (d : ℕ) : ℝ :=
  ⨆ S : {S : Set (Vertex d) // IsOddIndependent (grid d) S}, upperDensity S.val

private theorem boxDensity_nonneg {d : ℕ} (S : Set (Vertex d)) (a : Vertex d) (n : ℕ) :
    0 ≤ boxDensity S a n := by
  unfold boxDensity
  positivity

private theorem boxDensity_le_one {d : ℕ} (S : Set (Vertex d)) (a : Vertex d) (n : ℕ) :
    boxDensity S a n ≤ 1 := by
  have h := Finset.card_le_card (show selected S (box a n) ⊆ box a n from
    fun _ hx => (mem_selected.1 hx).1)
  rw [card_box] at h
  unfold boxDensity
  calc
    _ ≤ (n : ℝ)^d / (n : ℝ)^d := by
      gcongr
      exact_mod_cast h
    _ ≤ 1 := div_self_le_one _

private theorem boxDensity_bddAbove {d : ℕ} (S : Set (Vertex d)) (n : ℕ) :
    BddAbove (Set.range (fun a => boxDensity S a n)) :=
  ⟨1, Set.forall_mem_range.2 fun a => boxDensity_le_one S a n⟩

private theorem bestBox_nonneg {d : ℕ} (S : Set (Vertex d)) (n : ℕ) :
    0 ≤ ⨆ a : Vertex d, boxDensity S a n :=
  (boxDensity_nonneg S 0 n).trans (le_ciSup (boxDensity_bddAbove S n) 0)

private theorem upperDensity_le_one {d : ℕ} (S : Set (Vertex d)) :
    upperDensity S ≤ 1 := by
  apply limsup_le_of_le (show IsCoboundedUnder (· ≤ ·) atTop
      (fun n => ⨆ a : Vertex d, boxDensity S a n) from
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall (bestBox_nonneg S))).isCoboundedUnder_le)
  exact Eventually.of_forall fun n => ciSup_le fun a => boxDensity_le_one S a n

private theorem upperDensity_le_of_eventual_bound {d : ℕ} (S : Set (Vertex d))
    {f : ℕ → ℝ} {c : ℝ} (hf : Tendsto f atTop (𝓝 c))
    (h : ∀ᶠ n in atTop, ∀ a, boxDensity S a n ≤ f n) :
    upperDensity S ≤ c := by
  have hbelow : IsCoboundedUnder (· ≤ ·) atTop
      (fun n => ⨆ a : Vertex d, boxDensity S a n) :=
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall (bestBox_nonneg S))).isCoboundedUnder_le
  rw [← hf.limsup_eq]
  exact limsup_le_limsup (h.mono fun _ hn => ciSup_le hn) hbelow hf.isBoundedUnder_le

/-- Every translated period box contains exactly one preimage of each cube vertex. -/
private theorem selected_period_card {d : ℕ} (B : Finset (Word (2 * d))) (a : Vertex d) :
    (selected (gray ⁻¹' (B : Set (Word (2 * d)))) (box a 4)).card = B.card := by
  classical
  apply Finset.card_nbij gray
  · intro x hx
    exact (mem_selected.1 hx).2
  · intro x hx y hy he
    have ht := (mem_selected.1 hx).1
    unfold box at ht
    obtain ⟨t, _, rfl⟩ := Finset.mem_map.1 ht
    have hu := (mem_selected.1 hy).1
    unfold box at hu
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.1 hu
    exact congrArg (boxPoint a) ((gray_bijective_period a).1 he)
  · intro z hz
    obtain ⟨t, ht⟩ := (gray_bijective_period a).2 z
    refine ⟨boxPoint a t, mem_selected.2 ⟨?_, ?_⟩, ht⟩
    · unfold box
      exact Finset.mem_map.2 ⟨t, Finset.mem_univ _, rfl⟩
    · change gray (boxPoint a t) ∈ B
      change gray (boxPoint a t) = z at ht
      rwa [ht]

private theorem period_partition {d m : ℕ} (a x : Vertex d) :
    x ∈ box a (4 * m) ↔ ∃! t : Fin d → Fin m,
      x ∈ box (fun i => a i + 4 * (t i).val) 4 := by
  constructor
  · intro hx
    have hx' := mem_box.1 hx
    let t : Fin d → Fin m := fun i =>
      ⟨((x i - a i) / 4).toNat, by have := hx' i; push_cast at this; omega⟩
    refine ⟨t, mem_box.2 fun i => ?_, fun u hu => ?_⟩
    · have := hx' i
      dsimp [t]
      omega
    · funext i
      apply Fin.ext
      have := (mem_box.1 hu) i
      have := hx' i
      dsimp [t]
      omega
  · rintro ⟨t, ht, _⟩
    apply mem_box.2
    intro i
    have := (mem_box.1 ht) i
    have := (t i).isLt
    push_cast
    omega

/-- A box of side divisible by four decomposes into complete translated period boxes. -/
private theorem selected_period_multiple_card {d : ℕ} (B : Finset (Word (2 * d)))
    (a : Vertex d) (m : ℕ) :
    (selected (gray ⁻¹' (B : Set (Word (2 * d)))) (box a (4 * m))).card =
      m ^ d * B.card := by
  classical
  let pieces (t : Fin d → Fin m) :=
    selected (gray ⁻¹' (B : Set (Word (2 * d)))) (box (fun i => a i + 4 * (t i).val) 4)
  have hd : (↑(Finset.univ : Finset (Fin d → Fin m)) : Set (Fin d → Fin m)).PairwiseDisjoint pieces := by
    intro t _ u _ htu
    apply Finset.disjoint_left.2
    intro x hx hu
    have ht := (mem_selected.1 hx).1
    have hu' := (mem_selected.1 hu).1
    have hb : x ∈ box a (4 * m) := by
      apply mem_box.2
      intro i
      have := (mem_box.1 ht) i
      have := (t i).isLt
      push_cast
      omega
    obtain ⟨w, _, hw⟩ := (period_partition a x).1 hb
    exact htu ((hw t ht).trans (hw u hu').symm)
  have he : selected (gray ⁻¹' (B : Set (Word (2 * d)))) (box a (4 * m)) =
      Finset.univ.biUnion pieces := by
    ext x
    simp only [mem_selected, Finset.mem_biUnion, Finset.mem_univ, true_and, pieces]
    constructor
    · rintro ⟨hx, hs⟩
      obtain ⟨t, ht, _⟩ := (period_partition a x).1 hx
      exact ⟨t, ht, hs⟩
    · rintro ⟨t, ht, hs⟩
      refine ⟨mem_box.2 fun i => ?_, hs⟩
      have := (mem_box.1 ht) i
      have := (t i).isLt
      push_cast
      omega
  rw [he, Finset.card_biUnion hd]
  simp [pieces, selected_period_card, mul_comm]

/-- Uniform bounds in the translation imply convergence of the best translated density. -/
private theorem bestBox_tendsto_of_uniform {d : ℕ} (S : Set (Vertex d)) {c : ℝ}
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ a, |boxDensity S a n - c| < ε) :
    Tendsto (fun n => ⨆ a : Vertex d, boxDensity S a n) atTop (𝓝 c) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [h (ε / 2) (by positivity)] with n hn
  rw [Real.dist_eq, abs_lt]
  have hlo := (abs_lt.mp (hn 0)).1
  have hle : boxDensity S 0 n ≤ ⨆ a, boxDensity S a n :=
    le_ciSup (boxDensity_bddAbove S n) 0
  have hhi : (⨆ a : Vertex d, boxDensity S a n) ≤ c + ε / 2 :=
    ciSup_le fun a => by linarith [(abs_lt.mp (hn a)).2]
  constructor <;> linarith

private theorem tendsto_nat_inv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private theorem period_ratio_bounds (n : ℕ) (hn : 0 < n) :
    (1 - 3 * (n : ℝ)⁻¹ ≤ (4 * (n / 4 : ℕ) : ℝ) / n) ∧
    ((4 * (n / 4 : ℕ) : ℝ) / n ≤ 1) ∧
    (1 ≤ (4 * ((n / 4 : ℕ) + 1) : ℝ) / n) ∧
    ((4 * ((n / 4 : ℕ) + 1) : ℝ) / n ≤ 1 + 4 * (n : ℝ)⁻¹) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have h₁ : (n : ℝ) - 3 ≤ 4 * ((n / 4 : ℕ) : ℝ) := by
    have h : n ≤ 4 * (n / 4) + 3 := by omega
    have hi : (n : ℝ) ≤ 4 * ((n / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast h
    linarith
  have h₂ : (4 : ℝ) * ((n / 4 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show 4 * (n / 4) ≤ n by omega)
  have h₃ : (n : ℝ) ≤ 4 * (((n / 4 : ℕ) : ℝ) + 1) := by
    exact_mod_cast (show n ≤ 4 * (n / 4 + 1) by omega)
  have h₄ : (4 : ℝ) * (((n / 4 : ℕ) : ℝ) + 1) ≤ n + 4 := by linarith
  refine ⟨(le_div_iff₀ hnR).2 ?_, (div_le_iff₀ hnR).2 ?_,
    (le_div_iff₀ hnR).2 ?_, (div_le_iff₀ hnR).2 ?_⟩
  · calc
      _ = (n : ℝ) - 3 := by field_simp
      _ ≤ _ := h₁
  · simpa using h₂
  · simpa using h₃
  · calc
      _ ≤ (n : ℝ) + 4 := h₄
      _ = _ := by field_simp

private theorem period_ratio_tendsto :
    (Tendsto (fun n : ℕ => (4 * (n / 4 : ℕ) : ℝ) / n) atTop (𝓝 1)) ∧
    (Tendsto (fun n : ℕ => (4 * ((n / 4 : ℕ) + 1) : ℝ) / n) atTop (𝓝 1)) := by
  have hl : Tendsto (fun n : ℕ => 1 - 3 * (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_nat_inv.const_mul (3 : ℝ))
  have hu : Tendsto (fun n : ℕ => 1 + 4 * (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_nat_inv.const_mul (4 : ℝ))
  have hn : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
      (hn.mono fun n h => (period_ratio_bounds n h).1)
      (hn.mono fun n h => (period_ratio_bounds n h).2.1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (hn.mono fun n h => (period_ratio_bounds n h).2.2.1)
      (hn.mono fun n h => (period_ratio_bounds n h).2.2.2)⟩

private theorem scaled_period_count {d n m : ℕ} (B : Finset (Word (2 * d))) (a : Vertex d) :
    ((selected (gray ⁻¹' (B : Set (Word (2 * d)))) (box a (4 * m))).card : ℝ) /
      (n : ℝ)^d = (B.card : ℝ) / (4 : ℝ)^d * ((4 * (m : ℝ)) / n)^d := by
  rw [selected_period_multiple_card]
  push_cast
  rw [div_pow, mul_pow]
  have hp : (4 : ℝ)^d ≠ 0 := by positivity
  calc
    _ = ((m : ℝ)^d * B.card * (4 : ℝ)^d) / ((n : ℝ)^d * (4 : ℝ)^d) :=
      (mul_div_mul_right _ _ hp).symm
    _ = _ := by rw [div_mul_div_comm]; congr 1 <;> ring

/-- The Gray pullback has uniform translated-box density equal to its period fraction. -/
private theorem gray_uniform_density {d : ℕ} (B : Finset (Word (2 * d))) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ a : Vertex d,
      |boxDensity (gray ⁻¹' (B : Set (Word (2 * d)))) a n -
        (B.card : ℝ) / (4 : ℝ)^d| < ε := by
  let c : ℝ := (B.card : ℝ) / (4 : ℝ)^d
  let lo (n : ℕ) : ℝ := c * ((4 * (n / 4 : ℕ) : ℝ) / n)^d
  let hi (n : ℕ) : ℝ := c * ((4 * ((n / 4 : ℕ) + 1) : ℝ) / n)^d
  have hlo : Tendsto lo atTop (𝓝 c) := by
    simpa [lo] using (period_ratio_tendsto.1.pow d).const_mul c
  have hhi : Tendsto hi atTop (𝓝 c) := by
    simpa [hi] using (period_ratio_tendsto.2.pow d).const_mul c
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 hlo ε hε, Metric.tendsto_nhds.1 hhi ε hε]
    with n hln hun a
  rw [Real.dist_eq, abs_lt] at hln hun
  rw [abs_lt]
  have hl : lo n ≤ boxDensity (gray ⁻¹' (B : Set (Word (2 * d)))) a n := by
    dsimp [lo]
    rw [← scaled_period_count B a, boxDensity]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.card_le_card (selected_mono _ (box_mono a (show 4 * (n / 4) ≤ n by omega)))
  have hu : boxDensity (gray ⁻¹' (B : Set (Word (2 * d)))) a n ≤ hi n := by
    have he : hi n =
        ((selected (gray ⁻¹' (B : Set (Word (2 * d))))
          (box a (4 * (n / 4 + 1)))).card : ℝ) / (n : ℝ)^d := by
      rw [scaled_period_count]
      push_cast
      rfl
    rw [he, boxDensity]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.card_le_card (selected_mono _ (box_mono a (show n ≤ 4 * (n / 4 + 1) by omega)))
  change -ε < _ - c ∧ _ - c < ε
  constructor <;> linarith

private theorem gray_upperDensity_eq {d : ℕ} (B : Finset (Word (2 * d))) :
    upperDensity (gray ⁻¹' (B : Set (Word (2 * d)))) = (B.card : ℝ) / (4 : ℝ)^d :=
  (bestBox_tendsto_of_uniform _ (gray_uniform_density B)).limsup_eq

private theorem gray_lower_bound {d : ℕ} (B : Finset (Word (2 * d)))
    (h : IsOddIndependent (cube (2 * d)) (B : Set (Word (2 * d)))) :
    (B.card : ℝ) / (4 : ℝ)^d ≤ oddGridDensity d := by
  rw [← gray_upperDensity_eq]
  let T := {S : Set (Vertex d) // IsOddIndependent (grid d) S}
  let S : T := ⟨gray ⁻¹' (B : Set (Word (2 * d))), gray_pullback_oddIndependent h⟩
  have hb : BddAbove (Set.range (fun S : T => upperDensity S.val)) :=
    ⟨1, Set.forall_mem_range.2 fun S => upperDensity_le_one S.val⟩
  exact le_ciSup hb S

private theorem oddIndependent_empty (d : ℕ) : IsOddIndependent (grid d) (∅ : Set (Vertex d)) := by
  refine ⟨by simp [SimpleGraph.isIndepSet_iff], ?_⟩
  intro x _
  simp

private theorem oddGridDensity_le {d : ℕ} {c : ℝ}
    (h : ∀ S : Set (Vertex d), IsOddIndependent (grid d) S → upperDensity S ≤ c) :
    oddGridDensity d ≤ c := by
  let : Nonempty {S : Set (Vertex d) // IsOddIndependent (grid d) S} :=
    ⟨⟨∅, oddIndependent_empty d⟩⟩
  exact ciSup_le fun S => h S.val S.property

private def partner {d : ℕ} (i : Fin d) (a x : Vertex d) : Vertex d :=
  step x i (decide ((x i - a i) % 2 = 0))

private theorem partner_involutive {d : ℕ} (i : Fin d) (a : Vertex d) :
    Function.Involutive (partner i a) := by
  intro x
  funext j
  by_cases hj : j = i
  · subst j
    simp only [partner, step, Function.update_self, decide_eq_true_eq]
    split_ifs <;> omega
  · simp [partner, step, Function.update_of_ne hj]

private theorem partner_mem {d n : ℕ} (i : Fin d) {a x : Vertex d}
    (hx : x ∈ box a (2 * n)) : partner i a x ∈ box a (2 * n) := by
  rw [mem_box] at hx ⊢
  intro j
  specialize hx j
  by_cases hj : j = i
  · subst j
    simp only [partner, step, Function.update_self, decide_eq_true_eq]
    push_cast at hx ⊢
    split_ifs <;> omega
  · simpa [partner, step, Function.update_of_ne hj] using hx

/-- In every even-sided box, independence allows at most one vertex from each adjacent pair. -/
private theorem pairing_bound {d : ℕ} (hd : 0 < d) {S : Set (Vertex d)}
    (hS : (grid d).IsIndepSet S) (a : Vertex d) (n : ℕ) :
    2 * (selected S (box a (2 * n))).card ≤ (2 * n)^d := by
  classical
  let i : Fin d := ⟨0, hd⟩
  let T := box a (2 * n)
  let U := selected S T
  have hu : U ⊆ T := fun _ hx => (mem_selected.1 hx).1
  have hcard : U.card ≤ (T \ U).card := by
    apply Finset.card_le_card_of_injOn (partner i a) _ (partner_involutive i a).injective.injOn
    intro x hx
    have h := mem_selected.1 (show x ∈ U from hx)
    have ha : (grid d).Adj x (partner i a x) := step_adj _ _ _
    have ho : partner i a x ∉ S := fun hp => hS h.2 hp ha.ne ha
    exact Finset.mem_sdiff.2 ⟨partner_mem i h.1, fun hw => ho (mem_selected.1 hw).2⟩
  rw [Finset.card_sdiff_of_subset hu] at hcard
  change U.card ≤ T.card - U.card at hcard
  have hle := Finset.card_le_card hu
  have ht : T.card = (2 * n)^d := card_box _ _
  change 2 * U.card ≤ (2 * n)^d
  omega

/-- The adjacent pairing bound for the source's supremum of upper densities. -/
private theorem oddGridDensity_le_half {d : ℕ} (hd : 0 < d) : oddGridDensity d ≤ 1 / 2 := by
  apply oddGridDensity_le
  intro S hS
  let f (n : ℕ) : ℝ := (1 / 2) * (1 + (n : ℝ)⁻¹)^d
  have hf : Tendsto f atTop (𝓝 (1 / 2)) := by
    simpa [f] using ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_nat_inv).pow d |>.const_mul (1 / 2 : ℝ)
  refine upperDensity_le_of_eventual_bound S hf ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn a
  let m := (n + 1) / 2
  have hm₁ : n ≤ 2 * m := by dsimp [m]; omega
  have hm₂ : 2 * m ≤ n + 1 := by dsimp [m]; omega
  have hcard := (Nat.mul_le_mul_left 2 (Finset.card_le_card
    (selected_mono S (box_mono a hm₁)))).trans (pairing_bound hd hS.1 a m)
  have hz : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hpow : ((2 : ℝ) * (m : ℝ))^d ≤ ((n : ℝ) + 1)^d := by
    gcongr
    exact_mod_cast hm₂
  have hc : (2 : ℝ) * (selected S (box a n)).card ≤ ((2 : ℝ) * (m : ℝ))^d := by
    exact_mod_cast hcard
  have hf' : f n = (((n : ℝ) + 1)^d / 2) / (n : ℝ)^d := by
    have he : (1 : ℝ) + (n : ℝ)⁻¹ = ((n : ℝ) + 1) / n := by field_simp
    rw [show f n = (1 / 2) * (1 + (n : ℝ)⁻¹)^d from rfl, he, div_pow]
    ring
  rw [hf', boxDensity]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [hc.trans hpow]

private theorem adj_mem_enlarged {d n : ℕ} {a x y : Vertex d}
    (hx : x ∈ box a n) (h : (grid d).Adj x y) :
    y ∈ box (fun i => a i - 1) (n + 2) := by
  obtain ⟨i, hi, he⟩ := h
  apply mem_box.2
  intro j
  have hb := (mem_box.1 hx) j
  push_cast
  by_cases hj : j = i
  · subst j
    omega
  · rw [he j hj]
    omega

private theorem box_subset_enlarged {d n : ℕ} (a : Vertex d) :
    box a n ⊆ box (fun i => a i - 1) (n + 2) := by
  intro x hx
  apply mem_box.2
  intro i
  have := (mem_box.1 hx) i
  push_cast
  omega

private theorem selected_neighbor_cap {d : ℕ} (hd : 0 < d) {S : Set (Vertex d)}
    (hS : IsOddIndependent (grid d) S) {y : Vertex d} (hy : y ∉ S) :
    ((grid d).neighborSet y ∩ S).ncard ≤ 2 * d - 1 := by
  have hu := Set.ncard_le_ncard
    (Set.inter_subset_left : (grid d).neighborSet y ∩ S ⊆ (grid d).neighborSet y)
    (grid_neighbors_finite y)
  rw [grid_degree] at hu
  rcases (hS.2 y hy).2 with hzero | hodd
  · omega
  · obtain ⟨k, hk⟩ := hodd
    omega

/-- Count edges from selected vertices of the box into its one-step enlargement. -/
private theorem incidence_bound {d : ℕ} (hd : 0 < d) {S : Set (Vertex d)}
    (hS : IsOddIndependent (grid d) S) (a : Vertex d) (n : ℕ) :
    (4 * d - 1) * (selected S (box a n)).card ≤ (2 * d - 1) * (n + 2)^d := by
  classical
  let U := selected S (box a n)
  let T := box (fun i => a i - 1) (n + 2)
  let W := T \ U
  let rel := (grid d).Adj
  have hU : U ⊆ T := fun _ hx => box_subset_enlarged a (mem_selected.1 hx).1
  have hW : W.card = (n + 2)^d - U.card := by
    dsimp [W, T]
    rw [Finset.card_sdiff_of_subset hU, card_box]
  -- Use all unselected vertices of the enlargement, to apply the odd-neighbor cap.
  let W' := selected Sᶜ T
  have hW' : W' ⊆ W := by
    intro y hy
    obtain ⟨ht, hs⟩ := mem_selected.1 hy
    exact Finset.mem_sdiff.2 ⟨ht, fun hu => hs (mem_selected.1 hu).2⟩
  have hout (x : Vertex d) (hx : x ∈ U) :
      (W'.bipartiteAbove rel x : Set (Vertex d)) = (grid d).neighborSet x := by
    ext y
    change y ∈ (selected Sᶜ T).bipartiteAbove rel x ↔ (grid d).Adj x y
    simp only [Finset.mem_bipartiteAbove, mem_selected, Set.mem_compl_iff, rel]
    constructor
    · exact And.right
    · intro hxy
      have hx' := mem_selected.1 hx
      refine ⟨⟨adj_mem_enlarged hx'.1 hxy, ?_⟩, hxy⟩
      exact fun hy => hS.1 hx'.2 hy hxy.ne hxy
  have hin (y : Vertex d) (hy : y ∈ W') :
      (U.bipartiteBelow rel y).card ≤ 2 * d - 1 := by
    rw [← Set.ncard_coe_finset]
    refine (Set.ncard_le_ncard ?_ (hS.2 y (mem_selected.1 hy).2).1).trans
      (selected_neighbor_cap hd hS (mem_selected.1 hy).2)
    intro x hx
    obtain ⟨hxU, hxy⟩ := (Finset.mem_bipartiteBelow rel).1 hx
    exact ⟨(show (grid d).Adj x y from hxy).symm, (mem_selected.1 hxU).2⟩
  have hcount : U.card * (2 * d) ≤ W'.card * (2 * d - 1) := by
    apply Finset.card_nsmul_le_card_nsmul (R := ℕ) rel (s := U) (t := W')
    · intro x hx
      rw [← Set.ncard_coe_finset, hout x hx, grid_degree]
      exact le_rfl
    · exact hin
  have hprod := hcount.trans (Nat.mul_le_mul_right _ (Finset.card_le_card hW'))
  rw [hW] at hprod
  have hum := Finset.card_le_card hU
  change U.card ≤ T.card at hum
  have ht : T.card = (n + 2)^d := card_box _ _
  rw [ht] at hum
  have hc : (2 * d - 1) + 2 * d = 4 * d - 1 := by omega
  change (4 * d - 1) * U.card ≤ (2 * d - 1) * (n + 2)^d
  rw [← hc, add_mul, Nat.mul_comm (2 * d) U.card]
  have he := Nat.add_le_add_left hprod ((2 * d - 1) * U.card)
  have hs (k : ℕ) : k * U.card + ((n + 2)^d - U.card) * k = k * (n + 2)^d := by
    rw [Nat.mul_comm ((n + 2)^d - U.card) k, Nat.mul_sub_left_distrib]
    exact Nat.add_sub_of_le (Nat.mul_le_mul_left _ hum)
  rwa [hs] at he

/-- The odd-neighbor condition strictly improves the matching bound in each positive dimension. -/
private theorem oddGridDensity_le_sharp {d : ℕ} (hd : 0 < d) :
    oddGridDensity d ≤ (2 * (d : ℝ) - 1) / (4 * (d : ℝ) - 1) := by
  apply oddGridDensity_le
  intro S hS
  let c : ℝ := (2 * (d : ℝ) - 1) / (4 * (d : ℝ) - 1)
  let f (n : ℕ) := c * (1 + 2 * (n : ℝ)⁻¹)^d
  have hf : Tendsto f atTop (𝓝 c) := by
    simpa [f] using ((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_nat_inv.const_mul (2 : ℝ))).pow d |>.const_mul c
  refine upperDensity_le_of_eventual_bound S hf ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn a
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have h₂ : 1 ≤ 2 * d := by omega
  have h₄ : 1 ≤ 4 * d := by omega
  have hcount := incidence_bound hd hS a n
  have hc : (4 * (d : ℝ) - 1) * (selected S (box a n)).card ≤
      (2 * (d : ℝ) - 1) * ((n : ℝ) + 2)^d := by
    exact_mod_cast hcount
  have hratio : 1 + 2 * (n : ℝ)⁻¹ = ((n : ℝ) + 2) / n := by
    field_simp
  change boxDensity S a n ≤ c * (1 + 2 * (n : ℝ)⁻¹)^d
  rw [boxDensity, hratio, div_pow, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  dsimp [c]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by linarith : 0 < 4 * (d : ℝ) - 1)).2
  rwa [mul_comm]

private theorem lower_bound {d r : ℕ}
    (hr : 0 < r) (hfit : 2 ^ r ≤ 2 * d) :
    (1 / 2 : ℝ) - 1 / (2 : ℝ) ^ (r + 1) ≤ oddGridDensity d := by
  obtain ⟨B, hB, hc⟩ := exists_oddIndependent (n := 2 * d) ⟨d, by omega⟩ hr hfit
  have h₁ : 1 ≤ (2 : ℕ)^r := Nat.one_le_pow r 2 (by decide)
  have hc' : (2 : ℝ)^(r + 1) * (B.card : ℝ) = ((2 : ℝ)^r - 1) * (4 : ℝ)^d := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← pow_mul]
    exact_mod_cast hc
  have he : (B.card : ℝ) / (4 : ℝ)^d =
      (1 / 2 : ℝ) - 1 / (2 : ℝ)^(r + 1) := by
    have hp : (2 : ℝ)^(r + 1) ≠ 0 := by positivity
    apply (div_eq_iff (show (4 : ℝ)^d ≠ 0 by positivity)).2
    calc
      (B.card : ℝ) = (((2 : ℝ)^r - 1) * (4 : ℝ)^d) / (2 : ℝ)^(r + 1) :=
        (eq_div_iff hp).2 (by rwa [mul_comm])
      _ = ((1 / 2 : ℝ) - 1 / (2 : ℝ)^(r + 1)) * (4 : ℝ)^d := by
        field_simp
        rw [pow_succ]
        ring
  rw [← he]
  exact gray_lower_bound B hB

/-- The largest power of two available to the (2d)-dimensional construction. -/
def cubeExponent (d : ℕ) : ℕ := Nat.log 2 (2 * d)

private theorem cubeExponent_bounds {d : ℕ} (hd : 0 < d) :
    0 < cubeExponent d ∧ d < 2 ^ cubeExponent d ∧ 2 ^ cubeExponent d ≤ 2 * d := by
  refine ⟨Nat.log_pos (by decide) (by omega), ?_, Nat.pow_log_le_self 2 (by omega)⟩
  have h : 2 * d < 2 ^ ((cubeExponent d) + 1) := Nat.lt_pow_succ_log_self (by decide) (2 * d)
  rw [pow_succ] at h
  omega

/-- Quantitative bounds for every positive dimension. -/
theorem density_bounds {d : ℕ} (hd : 0 < d) :
    (1 / 2 : ℝ) - 1 / (2 : ℝ) ^ (cubeExponent d + 1) ≤ oddGridDensity d ∧
      oddGridDensity d ≤ (2 * (d : ℝ) - 1) / (4 * (d : ℝ) - 1) :=
  ⟨lower_bound (cubeExponent_bounds hd).1 (cubeExponent_bounds hd).2.2,
    oddGridDensity_le_sharp hd⟩

/-- The odd-independence density tends to one half through all positive dimensions. -/
theorem corrected_limit :
    Tendsto (fun n : ℕ => oddGridDensity (n + 1)) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hInv : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_nat_inv.comp (tendsto_add_atTop_nat 1)
  have hLo : Tendsto (fun n : ℕ => (1 / 2 : ℝ) -
      (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub (hInv.const_mul (1 / 2 : ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hLo tendsto_const_nhds
  · intro n
    have hd : 0 < n + 1 := Nat.succ_pos _
    have hl := (density_bounds hd).1
    refine le_trans (sub_le_sub_left ?_ _) hl
    have hq : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ)^cubeExponent (n + 1) := by
      exact_mod_cast (cubeExponent_bounds hd).2.1.le
    have hp : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [pow_succ, one_div, mul_inv_rev, one_div]
    have hi : ((2 : ℝ)^cubeExponent (n + 1))⁻¹ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ :=
      inv_anti₀ hp hq
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  · exact fun n => oddGridDensity_le_half (Nat.succ_pos n)

/-- The literal conjecture from §6.1 of arXiv:2510.01897v1. -/
def claim : Prop :=
  Tendsto (fun n : ℕ => oddGridDensity (n + 1)) atTop (𝓝 (1 / 3 : ℝ))

/-- The literal negation of Conjecture 28. -/
theorem result : ¬ claim := by
  intro h
  have he := tendsto_nhds_unique (corrected_limit) (show
    Tendsto (fun n : ℕ => oddGridDensity (n + 1)) atTop (𝓝 (1 / 3 : ℝ)) from h)
  norm_num at he

end D5.S3.Combinatorics.OddIndependence.OddGridConjecture28
