/- GID: D5/S3/ConceptDynamics/Coding/NestedTowers/ScaleLaw
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Coding/NestedTowers/ScaleLaw
   mirror-E: none(waiver:no external mirror)
   anchors: []
   utility: none
   digest: The octant scale law of AND towers: distance identity, octant cases and failure. -/

import D5.S3.ConceptDynamics.Coding.NestedTowers.UniversalReadouts

/-!
# The scale law of octant towers

A tile in `{0, 1, 2, 3}^d` is a table with rows and columns indexed by `{0, 1}^d`: voxel `2 J + v`
is cell `(J, v)`. The scale law compares `t` neighbour expansions of a layer with `2 t` expansions
of the layer below.

* `scale_law_iff`: the law holds for all `t` and all octants iff
  `dist(S, v_J) = ⌈max_{u ∈ Oct(J)} dist(S', u) / 2⌉` for every octant `J`; it holds when the lower
  layer is a union of octants and the upper layer the matching window voxels.
* `scale_law_along_towers`: in every dimension `d ≥ 1` some AND tower violates the law at some
  layer, and the empty tower is the only sequence of tiles in which every pair of adjacent layers
  is a union of octants with its window voxels.
-/

set_option autoImplicit false

namespace D5.S3.ConceptDynamics.Coding.NestedTowers.ScaleLaw

open Set
open D5.S3.ConceptDynamics.Coding.NestedTowers.TowerCoordinates
open D5.S3.ConceptDynamics.Coding.NestedTowers.UniversalReadouts

-- The trace identities cited in `EdgeShift` come with a library that makes classical decidability a
-- global instance. This module uses the computing instances.
attribute [local instance 1] Classical.decEq Classical.propDecidable

variable {d : ℕ}

/-- The `l¹` distance on the box `{0, 1, 2, 3}^d`. -/
def boxDist (x y : Fin d → Fin 4) : ℕ := ∑ i, ((x i : ℤ) - y i).natAbs

/-- One `l¹`-neighbour expansion inside the box. -/
def expand (S : Set (Fin d → Fin 4)) : Set (Fin d → Fin 4) := {u | ∃ s ∈ S, boxDist s u ≤ 1}

/-- The distance from a set to a voxel; it is `∞` for the empty set. -/
noncomputable def distTo (S : Set (Fin d → Fin 4)) (u : Fin d → Fin 4) : ℕ∞ :=
  ⨅ s ∈ S, (boxDist s u : ℕ∞)

/-- The voxel `2 J + v`. -/
def voxel (J v : Fin d → Fin 2) : Fin d → Fin 4 := fun i => ⟨2 * J i + v i, by omega⟩

/-- The octant `Oct(J) = {2 J + v : v ∈ {0, 1}^d}`. -/
def oct (J : Fin d → Fin 2) : Set (Fin d → Fin 4) := range (voxel J)

/-- The window voxel `v_J = 2 (1, …, 1) + J`. -/
def windowVoxel (J : Fin d → Fin 2) : Fin d → Fin 4 := voxel (fun _ => 1) J

/-- The set of ones of a tile with rows and columns indexed by `{0, 1}^d`. -/
def ones (t : (Fin d → Fin 2) → (Fin d → Fin 2) → Bool) : Set (Fin d → Fin 4) :=
  {u | ∃ J v, t J v = true ∧ voxel J v = u}

private theorem boxDist_eq_zero {x y : Fin d → Fin 4} : boxDist x y = 0 ↔ x = y := by
  simp only [boxDist, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies, funext_iff]
  refine forall_congr' fun i => ?_
  rw [Int.natAbs_eq_zero, sub_eq_zero, Fin.ext_iff]
  exact_mod_cast Iff.rfl

private theorem boxDist_triangle (x y z : Fin d → Fin 4) :
    boxDist x z ≤ boxDist x y + boxDist y z := by
  rw [boxDist, boxDist, boxDist, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by omega

private theorem exists_closer {x y : Fin d → Fin 4} (h : x ≠ y) :
    ∃ z, boxDist x z + 1 = boxDist x y ∧ boxDist z y = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have hi' : (x i : ℕ) ≠ y i := fun h => hi (Fin.ext h)
  let c : Fin 4 := if h1 : (x i : ℕ) < y i then ⟨y i - 1, by omega⟩ else ⟨y i + 1, by
    have := (x i).2; omega⟩
  have hc : ((x i : ℤ) - c).natAbs + 1 = ((x i : ℤ) - y i).natAbs ∧
      ((c : ℤ) - y i).natAbs = 1 := by
    simp only [c]
    split_ifs with h1
    · simp only; omega
    · simp only; omega
  refine ⟨Function.update y i c, ?_, ?_⟩
  · rw [boxDist, boxDist, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ : Finset (Fin d)) _ (Finset.mem_univ i),
      Function.update_self, ← hc.1]
    rw [Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
    ring
  · rw [boxDist, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self, hc.2]
    rw [Finset.sum_eq_zero fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]; simp, add_zero]

private theorem mem_iterate_expand (S : Set (Fin d → Fin 4)) (t : ℕ) (u : Fin d → Fin 4) :
    u ∈ expand^[t] S ↔ ∃ s ∈ S, boxDist s u ≤ t := by
  induction t generalizing u with
  | zero => simp [boxDist_eq_zero]
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    constructor
    · rintro ⟨x, hx, hxu⟩
      obtain ⟨s, hs, hsx⟩ := (ih x).1 hx
      exact ⟨s, hs, (boxDist_triangle s x u).trans (by omega)⟩
    · rintro ⟨s, hs, hsu⟩
      by_cases h : s = u
      · subst h
        exact ⟨s, (ih s).2 ⟨s, hs, by rw [boxDist_eq_zero.2 rfl]; omega⟩,
          by rw [boxDist_eq_zero.2 rfl]; omega⟩
      · obtain ⟨z, hz, hz'⟩ := exists_closer h
        exact ⟨z, (ih z).2 ⟨s, hs, by omega⟩, hz'.le⟩

private theorem mem_iterate_iff_distTo (S : Set (Fin d → Fin 4)) (t : ℕ) (u : Fin d → Fin 4) :
    u ∈ expand^[t] S ↔ distTo S u ≤ t := by
  rw [mem_iterate_expand]
  constructor
  · rintro ⟨s, hs, h⟩
    exact (iInf₂_le s hs).trans (by exact_mod_cast h)
  · intro h
    by_contra! hcon
    have h1 : ((t + 1 : ℕ) : ℕ∞) ≤ distTo S u := le_iInf₂ fun s hs => by exact_mod_cast hcon s hs
    have h2 := h1.trans h
    have : t + 1 ≤ t := by exact_mod_cast h2
    omega

private theorem enat_ext {x y : ℕ∞} (h : ∀ t : ℕ, x ≤ t ↔ y ≤ t) : x = y := by
  refine le_antisymm ?_ ?_
  · induction y using ENat.recTopCoe with
    | top => exact le_top
    | coe n => exact (h n).2 le_rfl
  · induction x using ENat.recTopCoe with
    | top => exact le_top
    | coe n => exact (h n).1 le_rfl

/-- `⌈x / 2⌉` for `x` in `ℕ∞`, with `⌈∞ / 2⌉ = ∞`. -/
def ceilHalf (x : ℕ∞) : ℕ∞ := ENat.recTopCoe ⊤ (fun n => (((n + 1) / 2 : ℕ) : ℕ∞)) x

private theorem ceilHalf_le (x : ℕ∞) (t : ℕ) : ceilHalf x ≤ t ↔ x ≤ (2 * t : ℕ) := by
  induction x using ENat.recTopCoe with
  | top => simp only [ceilHalf, ENat.recTopCoe_top, top_le_iff, ENat.natCast_ne_top]
  | coe n =>
    rw [ceilHalf, ENat.recTopCoe_natCast, Nat.cast_le, Nat.cast_le]
    omega

/-- **The scale law as a distance identity.** For two sets of voxels, "a parent voxel is reached in
`t` steps iff its octant is filled in `2t` steps" holds for all `t` and all octants iff
`dist(S, v_J) = ⌈max_{u ∈ Oct(J)} dist(S', u) / 2⌉` for all `J`. -/
private theorem scale_law_iff' (S S' : Set (Fin d → Fin 4)) :
    (∀ (t : ℕ) (J : Fin d → Fin 2),
        windowVoxel J ∈ expand^[t] S ↔ oct J ⊆ expand^[2 * t] S') ↔
      ∀ J, distTo S (windowVoxel J) = ceilHalf (⨆ u ∈ oct J, distTo S' u) := by
  have key : ∀ (t : ℕ) (J : Fin d → Fin 2), oct J ⊆ expand^[2 * t] S' ↔
      ceilHalf (⨆ u ∈ oct J, distTo S' u) ≤ t := by
    intro t J
    rw [ceilHalf_le, iSup₂_le_iff]
    exact forall₂_congr fun u _ => mem_iterate_iff_distTo _ _ _
  constructor
  · intro h J
    apply enat_ext
    intro t
    rw [← key, ← h, mem_iterate_iff_distTo]
  · intro h t J
    rw [key, ← h J, mem_iterate_iff_distTo]

private theorem boxDist_voxel (J J' v : Fin d → Fin 2) :
    boxDist (voxel J' v) (voxel J v) = 2 * boxDist (windowVoxel J') (windowVoxel J) := by
  rw [boxDist, boxDist, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [windowVoxel, voxel]
  push_cast
  omega

private theorem le_boxDist_corner (J J' v : Fin d → Fin 2) :
    2 * boxDist (windowVoxel J') (windowVoxel J) ≤ boxDist (voxel J' v) (voxel J J) := by
  rw [boxDist, boxDist, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [windowVoxel, voxel]
  push_cast
  have h1 := (J i).2
  have h2 := (J' i).2
  have h3 := (v i).2
  omega

/-- **Unions of octants satisfy the scale law.** For a union of octants and the matching set of
window voxels the scale law holds for every number of steps and every octant. -/
private theorem scale_law_of_inflated (W : Set (Fin d → Fin 2)) (t : ℕ) (J : Fin d → Fin 2) :
    windowVoxel J ∈ expand^[t] (windowVoxel '' W) ↔
      oct J ⊆ expand^[2 * t] (⋃ J' ∈ W, oct J') := by
  rw [mem_iterate_expand]
  constructor
  · rintro ⟨_, ⟨J', hJ', rfl⟩, h⟩ _ ⟨v, rfl⟩
    rw [mem_iterate_expand]
    refine ⟨voxel J' v, mem_iUnion₂.2 ⟨J', hJ', v, rfl⟩, ?_⟩
    rw [boxDist_voxel]
    omega
  · intro h
    obtain ⟨s, hs, hsJ⟩ := (mem_iterate_expand _ _ _).1 (h ⟨J, rfl⟩)
    obtain ⟨J', hJ', v, rfl⟩ := mem_iUnion₂.1 hs
    have := le_boxDist_corner J J' v
    exact ⟨_, ⟨J', hJ', rfl⟩, by omega⟩

/-- **The scale law fails in general.** In every dimension `d ≥ 1` some AND tower violates the scale
law at some layer. -/
private theorem exists_tower_scale_law_fails (hd : 1 ≤ d) :
    ∃ w : ℤ → (Fin d → Fin 2) → (Fin d → Fin 2) → Bool,
      IsTower (fun _ => 1) (allEq true) w ∧ ∃ (k : ℤ) (t : ℕ) (J : Fin d → Fin 2),
        ¬ (windowVoxel J ∈ expand^[t] (ones (w k)) ↔
          oct J ⊆ expand^[2 * t] (ones (w (k - 1)))) := by
  let i₀ : Fin d := ⟨0, hd⟩
  refine ⟨fun k i v => decide (k = 0 ∧ i = 0 ∧ v ≠ 0), fun k j => ?_, 1, 1, 0, fun h => ?_⟩
  · have h1 : (fun _ : Fin d => (1 : Fin 2)) ≠ 0 := fun h => by simpa using congrFun h i₀
    have h2 : allEq true (fun v : Fin d → Fin 2 => decide (k = 0 ∧ j = 0 ∧ v ≠ 0)) = false := by
      have h3 : ¬ ∀ v : Fin d → Fin 2, decide (k = 0 ∧ j = 0 ∧ v ≠ 0) = true := fun h => by
        simpa using h 0
      simp only [allEq, ite_eq_right h3, Bool.not_true]
    rw [h2]
    simp [h1]
  · obtain ⟨s, ⟨_, _, hs, -⟩, -⟩ := (mem_iterate_expand _ _ _).1 (h.2 (by
      rintro _ ⟨v, rfl⟩
      rw [mem_iterate_expand]
      by_cases hv : v = 0
      · subst hv
        refine ⟨voxel 0 fun i => if i = i₀ then 1 else 0, ⟨0, _, ?_, rfl⟩, ?_⟩
        · simp only [sub_self, true_and, decide_eq_true_eq]
          intro h
          simpa using congrFun h i₀
        · have : boxDist (voxel 0 fun i => if i = i₀ then 1 else 0) (voxel (0 : Fin d → Fin 2) 0) =
              ∑ i, if i = i₀ then 1 else 0 := by
            rw [boxDist]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hi : i = i₀ <;> simp [voxel, hi]
          rw [this]
          simp
      · exact ⟨_, ⟨0, v, by simp [hv], rfl⟩, by rw [boxDist_eq_zero.2 rfl]; omega⟩))
    simp at hs

private theorem voxel_inj {J J' v v' : Fin d → Fin 2} (h : voxel J v = voxel J' v') :
    J = J' ∧ v = v' := by
  have h1 : ∀ i, 2 * (J i : ℕ) + v i = 2 * (J' i : ℕ) + v' i := fun i =>
    congrArg (fun x : Fin 4 => (x : ℕ)) (congrFun h i)
  constructor
  · funext i
    apply Fin.ext
    have := h1 i
    omega
  · funext i
    apply Fin.ext
    have := h1 i
    omega

/-- **Only the empty tower is inflated at every layer.** In dimension `d ≥ 1` the empty tower is a
tower, and it is the only sequence of tiles in which every pair of adjacent layers consists of a
union of octants and the matching window voxels. -/
private theorem forall_inflated_iff_empty (hd : 1 ≤ d) :
    IsTower (fun _ => 1) (allEq true)
        (fun _ _ _ => false : ℤ → (Fin d → Fin 2) → (Fin d → Fin 2) → Bool) ∧
      ∀ w : ℤ → (Fin d → Fin 2) → (Fin d → Fin 2) → Bool,
        (∀ k : ℤ, ∃ W : Set (Fin d → Fin 2),
            ones (w (k - 1)) = ⋃ J ∈ W, oct J ∧ ones (w k) = windowVoxel '' W) ↔
          w = fun _ _ _ => false := by
  refine ⟨fun k j => by simp [allEq], fun w => ⟨fun h => ?_, ?_⟩⟩
  · choose W h1 h2 using h
    have h3 : ∀ k, windowVoxel '' W k = ⋃ J ∈ W (k + 1), oct J := by
      intro k
      rw [← h2, ← h1 (k + 1), add_sub_cancel_right]
    have h4 : ∀ k, ∀ J ∈ W (k + 1), J = (fun _ => 1) ∧ ∀ v, v ∈ W k := by
      intro k J hJ
      have h5 : ∀ v, voxel J v ∈ windowVoxel '' W k := fun v => by
        rw [h3]; exact mem_iUnion₂.2 ⟨J, hJ, v, rfl⟩
      refine ⟨?_, fun v => ?_⟩
      · obtain ⟨J', -, h6⟩ := h5 0
        exact (voxel_inj h6).1.symm
      · obtain ⟨J', h6, h7⟩ := h5 v
        rwa [← (voxel_inj h7).2]
    have h5 : ∀ k, W k = ∅ := by
      intro k
      rw [eq_empty_iff_forall_notMem]
      intro J hJ
      have h6 := (h4 (k - 1) J (by rwa [sub_add_cancel])).2 0
      have h7 := (h4 (k - 1 - 1) 0 (by rwa [sub_add_cancel])).1
      simpa using congrFun h7 ⟨0, hd⟩
    funext k i v
    by_contra hne
    have h6 : voxel i v ∈ ones (w k) := ⟨i, v, by simpa using hne, rfl⟩
    rw [h2, h5] at h6
    simp at h6
  · rintro rfl k
    refine ⟨∅, ?_, ?_⟩ <;>
    · ext u
      simp [ones]

/-- **The scale law as a distance identity.** For two sets `S, S'` of voxels, "the window voxel
`v_J` is reached from `S` in `t` steps iff the octant `Oct(J)` is reached from `S'` in `2 t` steps"
holds for all `t` and all `J` iff `dist(S, v_J) = ⌈max_{u ∈ Oct(J)} dist(S', u) / 2⌉` for all `J`.
The law holds when `S'` is the union of the octants `Oct(J')` and `S` the set of their window voxels
`v_{J'}`, over any set of indices `J'`. -/
theorem scale_law_iff :
    (∀ S S' : Set (Fin d → Fin 4),
      (∀ (t : ℕ) (J : Fin d → Fin 2),
          windowVoxel J ∈ expand^[t] S ↔ oct J ⊆ expand^[2 * t] S') ↔
        ∀ J, distTo S (windowVoxel J) = ceilHalf (⨆ u ∈ oct J, distTo S' u)) ∧
    ∀ (W : Set (Fin d → Fin 2)) (t : ℕ) (J : Fin d → Fin 2),
      windowVoxel J ∈ expand^[t] (windowVoxel '' W) ↔
        oct J ⊆ expand^[2 * t] (⋃ J' ∈ W, oct J') :=
  ⟨scale_law_iff', scale_law_of_inflated⟩

/-- **The scale law along towers.** In every dimension `d ≥ 1` some tower of the universal readout,
with distinguished row `(1, …, 1)`, violates the scale law between two adjacent layers. The empty
tower is a tower, and it is the only sequence of tiles in which every layer `k - 1` is a union of
octants and layer `k` the set of their window voxels. -/
theorem scale_law_along_towers (hd : 1 ≤ d) :
    (∃ w : ℤ → (Fin d → Fin 2) → (Fin d → Fin 2) → Bool,
      IsTower (fun _ => 1) (allEq true) w ∧ ∃ (k : ℤ) (t : ℕ) (J : Fin d → Fin 2),
        ¬ (windowVoxel J ∈ expand^[t] (ones (w k)) ↔
          oct J ⊆ expand^[2 * t] (ones (w (k - 1))))) ∧
    IsTower (fun _ => 1) (allEq true)
        (fun _ _ _ => false : ℤ → (Fin d → Fin 2) → (Fin d → Fin 2) → Bool) ∧
      ∀ w : ℤ → (Fin d → Fin 2) → (Fin d → Fin 2) → Bool,
        (∀ k : ℤ, ∃ W : Set (Fin d → Fin 2),
            ones (w (k - 1)) = ⋃ J ∈ W, oct J ∧ ones (w k) = windowVoxel '' W) ↔
          w = fun _ _ _ => false :=
  ⟨exists_tower_scale_law_fails hd, (forall_inflated_iff_empty hd).1,
    (forall_inflated_iff_empty hd).2⟩

end D5.S3.ConceptDynamics.Coding.NestedTowers.ScaleLaw
