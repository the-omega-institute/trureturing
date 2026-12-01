/- GID: D5/S3/Combinatorics/Permutation/Wachs/OrbitSimplicity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/Wachs/OrbitSimplicity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Coordinate charts at permutation orbit and cube vertices enumerate the incident one-dimensional faces. -/

import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Simplicity of ordinary and signed permutation orbits times a cube. -/

open Set Finset
open scoped BigOperators
noncomputable section

namespace WachsOrbitSimplicity

abbrev Coord (m : ℕ) := Fin m → ℝ

/-- A permutation with independent sign choices, acting by a linear equivalence. -/
def act {m : ℕ} (σ : Equiv.Perm (Fin m)) (s : Fin m → Bool) : Coord m ≃ₗ[ℝ] Coord m where
  toFun x i := if s i then -x (σ i) else x (σ i)
  invFun x i := if s (σ.symm i) then -x (σ.symm i) else x (σ.symm i)
  left_inv x := by ext i; simp only [Equiv.apply_symm_apply]; split <;> simp_all
  right_inv x := by ext i; simp only [Equiv.symm_apply_apply]; split <;> simp_all
  map_add' x y := by ext i; split <;> simp_all [add_comm]
  map_smul' r x := by ext i; split <;> simp_all

@[simp] lemma act_apply {m : ℕ} (σ : Equiv.Perm (Fin m)) (s : Fin m → Bool)
    (x : Coord m) (i : Fin m) : act σ s x i = if s i then -x (σ i) else x (σ i) := rfl

private lemma act_refl {m : ℕ} (x : Coord m) :
    act (Equiv.refl _) (fun _ => false) x = x := by ext i; rfl

private lemma act_act {m : ℕ} (σ τ : Equiv.Perm (Fin m)) (s t : Fin m → Bool) (x : Coord m) :
    act σ s (act τ t x) = act (σ.trans τ) (fun i => (s i) ^^ (t (σ i))) x := by
  ext i
  simp only [act_apply, Equiv.trans_apply]
  cases s i <;> cases t (σ i) <;> simp

def ordinaryOrbit {m : ℕ} (w : Coord m) : Set (Coord m) :=
  range (fun σ : Equiv.Perm (Fin m) => act σ (fun _ => false) w)

def signedOrbit {m : ℕ} (w : Coord m) : Set (Coord m) :=
  range (fun a : Equiv.Perm (Fin m) × (Fin m → Bool) => act a.1 a.2 w)

def ordinaryPolytope {m : ℕ} (w : Coord m) := convexHull ℝ (ordinaryOrbit w)

def signedPolytope {m : ℕ} (w : Coord m) := convexHull ℝ (signedOrbit w)

def cube (k : ℕ) : Set (Coord k) := signedPolytope (fun _ : Fin k => 1)

def cubeTop (k : ℕ) : Coord k := fun _ => 1

private lemma refl_mem_ordinary {m : ℕ} (w : Coord m) : w ∈ ordinaryOrbit w :=
  ⟨Equiv.refl _, act_refl w⟩

private lemma refl_mem_signed {m : ℕ} (w : Coord m) : w ∈ signedOrbit w :=
  ⟨(Equiv.refl _, fun _ => false), act_refl w⟩

private lemma act_ordinaryOrbit {m : ℕ} (w : Coord m) (σ : Equiv.Perm (Fin m)) :
    act σ (fun _ => false) '' ordinaryOrbit w = ordinaryOrbit w := by
  ext x
  constructor
  · rintro ⟨_, ⟨τ, rfl⟩, rfl⟩
    exact ⟨σ.trans τ, (act_act σ τ (fun _ => false) (fun _ => false) w).symm⟩
  · rintro ⟨τ, rfl⟩
    refine ⟨_, ⟨σ.symm.trans τ, rfl⟩, ?_⟩
    simp [act_act, ← Equiv.trans_assoc]

private lemma act_signedOrbit {m : ℕ} (w : Coord m) (σ : Equiv.Perm (Fin m))
    (s : Fin m → Bool) : act σ s '' signedOrbit w = signedOrbit w := by
  ext x
  constructor
  · rintro ⟨_, ⟨⟨τ, t⟩, rfl⟩, rfl⟩
    exact ⟨(σ.trans τ, fun i => s i ^^ t (σ i)), (act_act σ τ s t w).symm⟩
  · rintro ⟨⟨τ, t⟩, rfl⟩
    refine ⟨_, ⟨(σ.symm.trans τ, fun i => s (σ.symm i) ^^ t (σ.symm i)), rfl⟩, ?_⟩
    rw [act_act]
    simp [← Equiv.trans_assoc]

private lemma act_ordinaryPolytope {m : ℕ} (w : Coord m) (σ : Equiv.Perm (Fin m)) :
    act σ (fun _ => false) '' ordinaryPolytope w = ordinaryPolytope w := by
  unfold ordinaryPolytope
  calc
    _ = convexHull ℝ (act σ (fun _ => false) '' ordinaryOrbit w) :=
      (act σ (fun _ => false)).toLinearMap.image_convexHull _
    _ = _ := congrArg (convexHull ℝ) (act_ordinaryOrbit w σ)

private lemma act_signedPolytope {m : ℕ} (w : Coord m) (σ : Equiv.Perm (Fin m))
    (s : Fin m → Bool) : act σ s '' signedPolytope w = signedPolytope w := by
  unfold signedPolytope
  calc
    _ = convexHull ℝ (act σ s '' signedOrbit w) :=
      (act σ s).toLinearMap.image_convexHull _
    _ = _ := congrArg (convexHull ℝ) (act_signedOrbit w σ s)

/-- Suffix summation is the change of coordinates for the directional inequalities. -/
def suffix {m : ℕ} : Coord m →ₗ[ℝ] Coord m where
  toFun x i := ∑ j ∈ Finset.Ici i, x j
  map_add' x y := by ext i; exact Finset.sum_add_distrib
  map_smul' r x := by ext i; exact Finset.mul_sum .. |>.symm

@[simp] lemma suffix_apply {m : ℕ} (x : Coord m) (i : Fin m) :
    suffix x i = ∑ j ∈ Finset.Ici i, x j := rfl

private lemma suffix_injective {n : ℕ} : Function.Injective (suffix (m := n + 1)) := by
  intro x y h
  ext i
  induction i using Fin.lastCases with
  | last =>
    have hs : Finset.Ici (Fin.last n) = {Fin.last n} := Finset.Ici_top
    simpa [hs] using congrFun h (Fin.last n)
  | cast j =>
    have hs : Finset.Ioi j.castSucc = Finset.Ici j.succ := by
      ext k
      simp only [Finset.mem_Ioi, Finset.mem_Ici, Fin.lt_def, Fin.le_def,
        Fin.val_castSucc, Fin.val_succ]
      omega
    have h₁ := congrFun h j.castSucc
    have h₂ := congrFun h j.succ
    rw [suffix_apply, suffix_apply, ← Finset.Ioi_insert, Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), hs] at h₁
    rw [suffix_apply, suffix_apply] at h₂
    linarith

private lemma Ici_zero {n : ℕ} : Finset.Ici (0 : Fin (n + 1)) = Finset.univ := by ext; simp

private lemma suffix_perm_le {m : ℕ} {w : Coord m} (hw : Monotone w)
    (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    suffix (act σ (fun _ => false) w) i ≤ suffix w i := by
  let f : Fin m → ℝ := fun j => if i ≤ j then 1 else 0
  have hf : Monotone f := by
    intro a b hab
    dsimp [f]
    split_ifs with ha hb hb
    · exact le_rfl
    · exact (hb (ha.trans hab)).elim
    · norm_num
    · exact le_rfl
  have h := (hf.monovary hw).sum_smul_comp_perm_le_sum_smul (σ := σ)
  have hs : Finset.univ.filter (fun j => i ≤ j) = Finset.Ici i := by ext; simp
  simpa [suffix_apply, act_apply, f, ite_mul, ← Finset.sum_filter, hs] using h

private lemma suffix_ordinary_le {m : ℕ} {w : Coord m} (hw : Monotone w)
    {x : Coord m} (hx : x ∈ ordinaryPolytope w) (i : Fin m) : suffix x i ≤ suffix w i := by
  let f : Coord m →ₗ[ℝ] ℝ := (LinearMap.proj i).comp suffix
  exact convexHull_min (t := {y | f y ≤ f w})
    (by rintro _ ⟨σ, rfl⟩; exact suffix_perm_le hw σ i)
    (convex_halfSpace_le f.isLinear (f w)) hx

private lemma suffix_signed_le {m : ℕ} {w : Coord m} (hw : Monotone w) (hp : ∀ i, 0 ≤ w i)
    {x : Coord m} (hx : x ∈ signedPolytope w) (i : Fin m) : suffix x i ≤ suffix w i := by
  let f : Coord m →ₗ[ℝ] ℝ := (LinearMap.proj i).comp suffix
  refine convexHull_min (t := {y | f y ≤ f w}) ?_ (convex_halfSpace_le f.isLinear (f w)) hx
  rintro _ ⟨⟨σ, s⟩, rfl⟩
  change suffix (act σ s w) i ≤ suffix w i
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (suffix_perm_le hw σ i)
  simp only [act_apply, Bool.false_eq_true, ↓reduceIte]
  split
  · linarith [hp (σ j)]
  · exact le_rfl

private lemma suffix_ordinary_zero {n : ℕ} {w x : Coord (n + 1)}
    (hx : x ∈ ordinaryPolytope w) : suffix x 0 = suffix w 0 := by
  let f : Coord (n + 1) →ₗ[ℝ] ℝ := (LinearMap.proj 0).comp suffix
  exact convexHull_min (t := {y | f y = f w})
    (by rintro _ ⟨σ, rfl⟩; change suffix (act σ (fun _ => false) w) 0 = suffix w 0
        simpa [Ici_zero] using Equiv.sum_comp σ w)
    (convex_hyperplane f.isLinear (f w)) hx

private def adjacent {n : ℕ} (w : Coord (n + 1)) (j : Fin n) : Coord (n + 1) :=
  act (Equiv.swap j.castSucc j.succ) (fun _ => false) w - w

private def firstFlip {n : ℕ} (w : Coord (n + 1)) : Coord (n + 1) :=
  act (Equiv.refl _) (fun i => decide (i = 0)) w - w

private lemma adjacent_eq {n : ℕ} (w : Coord (n + 1)) (j : Fin n) :
    adjacent w j = Pi.single j.castSucc (w j.succ - w j.castSucc) -
      Pi.single j.succ (w j.succ - w j.castSucc) := by
  ext i
  by_cases h₁ : i = j.castSucc
  · subst i
    simp [adjacent, j.castSucc_lt_succ.ne]
  by_cases h₂ : i = j.succ
  · subst i
    simp [adjacent, j.castSucc_lt_succ.ne.symm]
  simp [adjacent, Equiv.swap_apply_of_ne_of_ne h₁ h₂, h₁, h₂]

private lemma firstFlip_eq {n : ℕ} (w : Coord (n + 1)) :
    firstFlip w = Pi.single 0 (-2 * w 0) := by
  ext i
  by_cases h : i = 0
  · subst i
    simp [firstFlip]
    ring
  · simp [firstFlip, h]

private lemma suffix_single {m : ℕ} (i j : Fin m) (a : ℝ) :
    suffix (Pi.single j a) i = if i ≤ j then a else 0 := by
  simp [Finset.sum_pi_single', Finset.mem_Ici]

private lemma suffix_adjacent {n : ℕ} (w : Coord (n + 1)) (j : Fin n) :
    suffix (adjacent w j) = Pi.single j.succ (-(w j.succ - w j.castSucc)) := by
  ext i
  rw [adjacent_eq, map_sub, Pi.sub_apply, suffix_single, suffix_single]
  simp only [Pi.single_apply]
  have hstep : i ≤ j.succ ↔ i ≤ j.castSucc ∨ i = j.succ := by
    simp only [Fin.le_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    omega
  by_cases h : i = j.succ
  · subst i
    simp [j.castSucc_lt_succ.not_ge]
  · simp [hstep, h]

private lemma suffix_firstFlip {n : ℕ} (w : Coord (n + 1)) :
    suffix (firstFlip w) = Pi.single 0 (-2 * w 0) := by
  ext i
  rw [firstFlip_eq, suffix_single]
  simp [Pi.single_apply]

private lemma ordinaryOrbit_subset_signedOrbit {m : ℕ} (w : Coord m) :
    ordinaryOrbit w ⊆ signedOrbit w := by
  rintro _ ⟨σ, rfl⟩
  exact ⟨(σ, fun _ => false), rfl⟩

/-- Coordinates on the displacement cone at a point, with one feasible step along every axis. -/
structure SimplicialAt {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : Set E) (v : E) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  dir : ι → E
  coord : E →ₗ[ℝ] (ι → ℝ)
  vertex_mem : v ∈ P
  step_mem : ∀ i, v + dir i ∈ P
  coord_dir : ∀ i, coord (dir i) = Pi.single i 1
  nonneg : ∀ x ∈ P, ∀ i, 0 ≤ coord (x - v) i
  expansion : ∀ x ∈ P, (∑ i, coord (x - v) i • dir i) = x - v

private lemma sum_smul_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℝ) (i : ι) : (∑ j, a j • Pi.single j (b j)) i = a i * b i := by
  simp [Finset.sum_apply, Pi.single_apply, mul_ite]

private def signedDir {n : ℕ} (w : Coord (n + 1)) (i : Fin (n + 1)) : Coord (n + 1) :=
  Fin.cases (firstFlip w) (adjacent w) i

private def gap {n : ℕ} (w : Coord (n + 1)) (i : Fin (n + 1)) : ℝ :=
  Fin.cases (2 * w 0) (fun j => w j.succ - w j.castSucc) i

private def orbitCoord {n : ℕ} (w : Coord (n + 1)) : Coord (n + 1) →ₗ[ℝ] Coord (n + 1) where
  toFun x i := -suffix x i / gap w i
  map_add' x y := by ext i; simp [Finset.sum_add_distrib, add_div, add_comm]
  map_smul' r x := by ext i; simp [← Finset.mul_sum, ← mul_neg, mul_div_assoc]

private lemma orbitCoord_apply {n : ℕ} (w x : Coord (n + 1)) (i : Fin (n + 1)) :
    orbitCoord w x i = -suffix x i / gap w i := rfl

private lemma gap_pos {n : ℕ} {w : Coord (n + 1)} (hw : StrictMono w) (hp : 0 < w 0) :
    ∀ i, 0 < gap w i := by
  intro i
  cases i using Fin.cases with
  | zero => simpa [gap] using mul_pos (by norm_num : (0:ℝ) < 2) hp
  | succ j => simpa [gap] using sub_pos.mpr (hw j.castSucc_lt_succ)

private lemma suffix_signedDir {n : ℕ} (w : Coord (n + 1)) (i : Fin (n + 1)) :
    suffix (signedDir w i) = Pi.single i (-gap w i) := by
  cases i using Fin.cases with
  | zero => simpa [signedDir, gap] using suffix_firstFlip w
  | succ j => simpa [signedDir, gap] using suffix_adjacent w j

private lemma orbitCoord_dir {n : ℕ} (w : Coord (n + 1)) (i : Fin (n + 1))
    (h : gap w i ≠ 0) : orbitCoord w (signedDir w i) = Pi.single i 1 := by
  ext j
  rw [orbitCoord_apply, suffix_signedDir]
  by_cases hij : j = i
  · subst j
    simp [h]
  · simp [hij]

private lemma orbitExpansion {n : ℕ} (w x : Coord (n + 1))
    (h : ∀ i, gap w i = 0 → suffix x i = 0) :
    (∑ i, orbitCoord w x i • signedDir w i) = x := by
  apply suffix_injective
  ext i
  rw [map_sum]
  simp only [map_smul, suffix_signedDir]
  rw [sum_smul_single, orbitCoord_apply]
  by_cases hi : gap w i = 0
  · simp [hi, h i hi]
  · field_simp

private lemma ordinaryStep {n : ℕ} (w : Coord (n + 1)) (j : Fin n) :
    w + adjacent w j ∈ ordinaryPolytope w := by
  apply subset_convexHull
  exact ⟨Equiv.swap j.castSucc j.succ, by simp [adjacent]⟩

private lemma signedStep {n : ℕ} (w : Coord (n + 1)) (i : Fin (n + 1)) :
    w + signedDir w i ∈ signedPolytope w := by
  cases i using Fin.cases with
  | zero =>
    apply subset_convexHull
    exact ⟨(Equiv.refl _, fun i => decide (i = 0)), by simp [signedDir, firstFlip]⟩
  | succ j =>
    exact convexHull_mono (ordinaryOrbit_subset_signedOrbit w) (ordinaryStep w j)

def signedAtIncreasing {n : ℕ} {w : Coord (n + 1)} (hw : StrictMono w) (hp : 0 < w 0) :
    SimplicialAt (signedPolytope w) w (Fin (n + 1)) where
  dir := signedDir w
  coord := orbitCoord w
  vertex_mem := subset_convexHull ℝ _ (refl_mem_signed w)
  step_mem := signedStep w
  coord_dir i := orbitCoord_dir w i (gap_pos hw hp i).ne'
  nonneg x hx i := by
    rw [orbitCoord_apply, map_sub, Pi.sub_apply, neg_sub]
    exact div_nonneg (sub_nonneg.mpr (suffix_signed_le hw.monotone
      (fun j => (hp.le.trans (hw.monotone (Fin.zero_le j)))) hx i)) (gap_pos hw hp i).le
  expansion x hx := orbitExpansion w (x - w) (fun i h => ((gap_pos hw hp i).ne' h).elim)

private def afterFirst {n : ℕ} : Coord (n + 1) →ₗ[ℝ] Coord n where
  toFun x i := x i.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def ordinaryAtIncreasing {n : ℕ} {w : Coord (n + 1)} (hw : StrictMono w) :
    SimplicialAt (ordinaryPolytope w) w (Fin n) where
  dir := adjacent w
  coord := afterFirst.comp (orbitCoord w)
  vertex_mem := subset_convexHull ℝ _ (refl_mem_ordinary w)
  step_mem := ordinaryStep w
  coord_dir i := by
    have hg : gap w i.succ ≠ 0 := (sub_pos.mpr (hw i.castSucc_lt_succ)).ne'
    have he := orbitCoord_dir w i.succ hg
    ext j
    change orbitCoord w (signedDir w i.succ) j.succ = Pi.single (M := fun _ => ℝ) i 1 j
    rw [he]
    simp [Pi.single_apply]
  nonneg x hx i := by
    change 0 ≤ orbitCoord w (x - w) i.succ
    rw [orbitCoord_apply, map_sub, Pi.sub_apply, neg_sub]
    exact div_nonneg (sub_nonneg.mpr (suffix_ordinary_le hw.monotone hx i.succ))
      (sub_nonneg.mpr (hw i.castSucc_lt_succ).le)
  expansion x hx := by
    have hz : suffix (x - w) 0 = 0 := by
      rw [map_sub, Pi.sub_apply, suffix_ordinary_zero hx, sub_self]
    have he := orbitExpansion w (x - w) (fun i h => by
      cases i using Fin.cases with
      | zero => exact hz
      | succ j => exact ((sub_pos.mpr (hw j.castSucc_lt_succ)).ne' h).elim)
    rw [Fin.sum_univ_succ, orbitCoord_apply, hz, neg_zero, zero_div, zero_smul, zero_add] at he
    exact he

theorem cube_eq_box (k : ℕ) :
    cube k = Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1) := by
  have h : signedOrbit (fun _ : Fin k => (1 : ℝ)) =
      Set.pi Set.univ (fun _ => ({-1, 1} : Set ℝ)) := by
    ext x
    constructor
    · rintro ⟨⟨σ,s⟩, rfl⟩ i -
      simp only [act_apply]
      split <;> simp
    · intro hx
      refine ⟨(Equiv.refl _, fun i => decide (x i = -1)), ?_⟩
      ext i
      rcases (show x i = -1 ∨ x i = 1 from by simpa using hx i (Set.mem_univ i)) with hi | hi
      · simp [hi]
      · norm_num [hi]
  have he : convexHull ℝ ({-1, 1} : Set ℝ) = Set.Icc (-1 : ℝ) 1 := by
    rw [convexHull_pair, segment_eq_Icc (by norm_num)]
  simp [cube, signedPolytope, h, he]

private lemma cubeTop_mem (k : ℕ) : cubeTop k ∈ cube k :=
  subset_convexHull ℝ _ (refl_mem_signed _)

private def cubeCoord (k : ℕ) : Coord k →ₗ[ℝ] Coord k :=
  (- (1 / 2 : ℝ)) • LinearMap.id

def cubeAtTop (k : ℕ) : SimplicialAt (cube k) (cubeTop k) (Fin k) where
  dir i := Pi.single i (-2)
  coord := cubeCoord k
  vertex_mem := cubeTop_mem k
  step_mem i := by
    rw [cube_eq_box]
    intro j _
    by_cases h : i = j
    · subst j
      norm_num [cubeTop]
    · norm_num [cubeTop, Pi.single_apply, h, Ne.symm h]
  coord_dir i := by
    ext j
    by_cases h : i = j
    · subst j
      norm_num [cubeCoord]
    · simp [cubeCoord, Ne.symm h]
  nonneg x hx j := by
    have h := cube_eq_box k ▸ hx
    have hj := (h j (Set.mem_univ j)).2
    change -(1 / 2 : ℝ) * (x j - 1) ≥ 0
    linarith
  expansion x hx := by
    ext j
    rw [sum_smul_single]
    change (-(1 / 2 : ℝ) * (x j - 1)) * -2 = x j - 1
    ring

section Chart

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
variable {P : Set E} {Q : Set F} {v : E} {w : F}
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

namespace SimplicialAt

lemma coord_sum (C : SimplicialAt P v ι) (a : ι → ℝ) :
    C.coord (∑ i, a i • C.dir i) = a := by
  ext j
  rw [map_sum]
  simp only [map_smul, C.coord_dir]
  rw [sum_smul_single, mul_one]

lemma linearIndependent_dir (C : SimplicialAt P v ι) : LinearIndependent ℝ C.dir := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have h := congrFun (C.coord_sum a) i
  simpa [ha] using h.symm

def affineImage (C : SimplicialAt P v ι) (e : E ≃ᵃ[ℝ] F) :
    SimplicialAt (e '' P) (e v) ι where
  dir i := e.linear (C.dir i)
  coord := C.coord.comp e.linear.symm.toLinearMap
  vertex_mem := ⟨v, C.vertex_mem, rfl⟩
  step_mem i := ⟨v + C.dir i, C.step_mem i, by
    simpa [vadd_eq_add, add_comm] using e.map_vadd v (C.dir i)⟩
  coord_dir i := by simp [C.coord_dir]
  nonneg x hx i := by
    obtain ⟨y, hy, rfl⟩ := hx
    have h : e.linear (y - v) = e y - e v := e.toAffineMap.linear_apply_vsub y v
    change 0 ≤ C.coord (e.linear.symm (e y - e v)) i
    rw [← h, e.linear.symm_apply_apply]
    exact C.nonneg y hy i
  expansion x hx := by
    obtain ⟨y, hy, rfl⟩ := hx
    have h : e.linear (y - v) = e y - e v := e.toAffineMap.linear_apply_vsub y v
    change (∑ i, C.coord (e.linear.symm (e y - e v)) i • e.linear (C.dir i)) = e y - e v
    rw [← h, e.linear.symm_apply_apply]
    simpa only [map_sum, map_smul] using congrArg e.linear (C.expansion y hy)

def image (C : SimplicialAt P v ι) (e : E ≃ₗ[ℝ] F) : SimplicialAt (e '' P) (e v) ι :=
  C.affineImage e.toAffineEquiv

def prod (C : SimplicialAt P v ι) (D : SimplicialAt Q w κ) :
    SimplicialAt (P ×ˢ Q) (v, w) (ι ⊕ κ) where
  dir := Sum.elim (fun i => (C.dir i, 0)) (fun j => (0, D.dir j))
  coord := {
    toFun x := Sum.elim (C.coord x.1) (D.coord x.2)
    map_add' x y := by ext (i | j) <;> simp
    map_smul' r x := by ext (i | j) <;> simp }
  vertex_mem := ⟨C.vertex_mem, D.vertex_mem⟩
  step_mem i := by
    cases i with
    | inl i => exact ⟨C.step_mem i, by simpa using D.vertex_mem⟩
    | inr j => exact ⟨by simpa using C.vertex_mem, D.step_mem j⟩
  coord_dir i := by
    cases i <;> ext (j | j) <;> simp [C.coord_dir, D.coord_dir, Pi.single_apply]
  nonneg x hx i := by
    cases i with
    | inl i => exact C.nonneg x.1 hx.1 i
    | inr j => exact D.nonneg x.2 hx.2 j
  expansion x hx := by
    rw [Fintype.sum_sum_type]
    apply Prod.ext
    · simpa [Prod.fst_sum] using C.expansion x.1 hx.1
    · simpa [Prod.snd_sum] using D.expansion x.2 hx.2

theorem direction_eq_span (C : SimplicialAt P v ι) :
    (affineSpan ℝ P).direction = Submodule.span ℝ (Set.range C.dir) := by
  rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ C.vertex_mem]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    change x - v ∈ _
    rw [← C.expansion x hx]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i)))
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    apply Submodule.subset_span
    exact ⟨v + C.dir i, C.step_mem i, by simp⟩

theorem finrank_direction (C : SimplicialAt P v ι) :
    Module.finrank ℝ (affineSpan ℝ P).direction = Fintype.card ι := by
  rw [C.direction_eq_span, finrank_span_eq_card C.linearIndependent_dir]

end SimplicialAt
end Chart

/-- Edges through a point, using Mathlib's extreme-face relation and intrinsic affine dimension. -/
def EdgeAt {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Set E) (v : E) :=
  {F : Set E // v ∈ F ∧ Convex ℝ F ∧ IsExtreme ℝ P F ∧
    Module.finrank ℝ (affineSpan ℝ F).direction = 1}

/-- A convex hull is simple when the number of edges through every vertex is its dimension. -/
def IsSimple {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Set E) : Prop :=
  ∀ v ∈ P.extremePoints ℝ, Finite (EdgeAt P v) ∧
    Nat.card (EdgeAt P v) = Module.finrank ℝ (affineSpan ℝ P).direction

section Geometry

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E} {v : E}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace SimplicialAt

lemma simplex_mem (C : SimplicialAt P v ι) (hP : Convex ℝ P) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i ≤ 1) :
    v + (∑ i, a i • C.dir i) ∈ P := by
  let b : Option ι → ℝ := Option.elim' (1 - ∑ i, a i) a
  let z : Option ι → E := Option.elim' v (fun i => v + C.dir i)
  have hb (i : Option ι) : 0 ≤ b i := by
    cases i with
    | none => exact sub_nonneg.mpr hs
    | some i => exact ha i
  have hz (i : Option ι) : z i ∈ P := by
    cases i with
    | none => exact C.vertex_mem
    | some i => exact C.step_mem i
  have hsum : ∑ i, b i = 1 := by simp [b, Fintype.sum_option]
  have h := hP.sum_mem (t := Finset.univ) (fun i _ => hb i) hsum (fun i _ => hz i)
  convert h using 1
  simp [b, z, Fintype.sum_option, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
    sub_smul]
  abel

private lemma coord_combination (C : SimplicialAt P v ι) (a b : ℝ) (hab : a + b = 1)
    (x y : E) (i : ι) :
    C.coord (a • x + b • y - v) i = a * C.coord (x - v) i + b * C.coord (y - v) i := by
  simp only [map_sub, map_add, map_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (C.coord v i) * hab

theorem extremePoint (C : SimplicialAt P v ι) : v ∈ P.extremePoints ℝ := by
  refine mem_extremePoints_iff_left.mpr ⟨C.vertex_mem, ?_⟩
  rintro x hx y hy ⟨a, b, ha, hb, hab, h⟩
  have hz (i : ι) : C.coord (x - v) i = 0 := by
    have hh := C.coord_combination a b hab x y i
    rw [h, sub_self, map_zero, Pi.zero_apply] at hh
    exact le_antisymm (nonpos_of_mul_nonpos_right
      (by linarith [mul_nonneg hb.le (C.nonneg y hy i)]) ha) (C.nonneg x hx i)
  have he := C.expansion x hx
  simp [hz] at he
  exact sub_eq_zero.mp he.symm

private def axisFace (C : SimplicialAt P v ι) (i : ι) : Set E :=
  {x ∈ P | ∀ j ≠ i, C.coord (x - v) j = 0}

private lemma vertex_mem_axis (C : SimplicialAt P v ι) (i : ι) : v ∈ C.axisFace i :=
  ⟨C.vertex_mem, by simp⟩

private lemma step_mem_axis (C : SimplicialAt P v ι) (i : ι) : v + C.dir i ∈ C.axisFace i :=
  ⟨C.step_mem i, by intro j hj; simp [C.coord_dir, hj]⟩

private lemma axis_convex (C : SimplicialAt P v ι) (hP : Convex ℝ P) (i : ι) :
    Convex ℝ (C.axisFace i) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hP hx.1 hy.1 ha hb hab, fun j hj => ?_⟩
  rw [C.coord_combination a b hab, hx.2 j hj, hy.2 j hj, mul_zero, mul_zero, add_zero]

private lemma axis_extreme (C : SimplicialAt P v ι) (i : ι) : IsExtreme ℝ P (C.axisFace i) := by
  refine ⟨fun _ hx => hx.1, ?_⟩
  rintro x hx y hy z hz ⟨a, b, ha, hb, hab, rfl⟩
  refine ⟨hx, fun j hj => le_antisymm ?_ (C.nonneg x hx j)⟩
  have h := C.coord_combination a b hab x y j
  rw [hz.2 j hj] at h
  exact nonpos_of_mul_nonpos_right (by linarith [mul_nonneg hb.le (C.nonneg y hy j)]) ha

private lemma axis_direction (C : SimplicialAt P v ι) (i : ι) :
    (affineSpan ℝ (C.axisFace i)).direction = ℝ ∙ C.dir i := by
  rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (C.vertex_mem_axis i)]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    change x - v ∈ _
    refine Submodule.mem_span_singleton.mpr ⟨C.coord (x - v) i, ?_⟩
    have hsum := C.expansion x hx.1
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hx.2 j hj, zero_smul]) (by simp)] at hsum
    exact hsum
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span ⟨v + C.dir i, C.step_mem_axis i, by simp⟩

private def axisEdge (C : SimplicialAt P v ι) (hP : Convex ℝ P) (i : ι) : EdgeAt P v :=
  ⟨C.axisFace i, C.vertex_mem_axis i, C.axis_convex hP i, C.axis_extreme i, by
    rw [C.axis_direction i, finrank_span_singleton (C.linearIndependent_dir.ne_zero i)]⟩

private lemma step_in_face (C : SimplicialAt P v ι) (hP : Convex ℝ P)
    {F : Set E} (hv : v ∈ F) (hF : Convex ℝ F) (he : IsExtreme ℝ P F)
    {x : E} (hx : x ∈ F) {i : ι} (hi : 0 < C.coord (x - v) i) : v + C.dir i ∈ F := by
  let a := C.coord (x - v)
  have ha (j : ι) : 0 ≤ a j := C.nonneg x (he.subset hx) j
  let S : ℝ := ∑ j, a j
  have hAS : a i ≤ S := Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)
  have hS : 0 ≤ S := (ha i).trans hAS
  let t : ℝ := (2 + S)⁻¹
  have ht : 0 < t := inv_pos.mpr (by linarith)
  have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  let q : ℝ := t * a i
  have hq : 0 < q := mul_pos ht hi
  have htSum : t * S ≤ 1 := by
    dsimp [t]
    rw [← div_eq_inv_mul, div_le_iff₀ (by linarith), one_mul]
    linarith
  have hq1 : q < 1 := by
    calc
      q ≤ t * S := mul_le_mul_of_nonneg_left hAS ht.le
      _ < 1 := by
        dsimp [t]
        rw [← div_eq_inv_mul, div_lt_iff₀ (by linarith), one_mul]
        linarith
  let b : ι → ℝ := fun j => if j = i then 0 else t * a j / (1 - q)
  have hb (j : ι) : 0 ≤ b j := by
    dsimp [b]
    split
    · exact le_rfl
    · exact div_nonneg (mul_nonneg ht.le (ha j)) (by linarith)
  have hqpos : 0 < 1 - q := sub_pos.mpr hq1
  have hcoef (j : ι) : (1 - q) * b j + (if j = i then q else 0) = t * a j := by
    by_cases hj : j = i
    · subst j
      simp [b, q]
    · simp [b, hj, mul_div_cancel₀ _ hqpos.ne']
  have hbsum : ∑ j, b j ≤ 1 := by
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset ι)) rfl (fun j _ => hcoef j)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i),
      ← Finset.mul_sum] at hsum
    apply le_of_mul_le_mul_left _ hqpos
    linarith
  let y := v + ∑ j, b j • C.dir j
  have hy : y ∈ P := C.simplex_mem hP b hb hbsum
  have hz : (1 - t) • v + t • x ∈ F :=
    hF hv hx (sub_nonneg.mpr ht1) ht.le (by ring)
  apply he.left_mem_of_mem_openSegment (C.step_mem i) hy hz
  refine ⟨q, 1 - q, hq, hqpos, by ring, ?_⟩
  have hsum : q • C.dir i + (1 - q) • (∑ j, b j • C.dir j) =
      t • (∑ j, a j • C.dir j) := by
    rw [Finset.smul_sum, Finset.smul_sum]
    have hsingle : (∑ j : ι, (if j = i then q else 0) • C.dir j) = q • C.dir i := by
      simp [ite_smul, Finset.sum_ite_eq']
    rw [← hsingle, add_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by rw [smul_smul, smul_smul, ← add_smul, hcoef])
  have hshift (r : ℝ) (z z' : E) :
      r • (v + z) + (1 - r) • (v + z') = v + (r • z + (1 - r) • z') := by
    simp only [smul_add]
    rw [add_add_add_comm, ← add_smul, add_sub_cancel, one_smul]
  rw [show y = v + ∑ j, b j • C.dir j from rfl, hshift, hsum, C.expansion x (he.subset hx)]
  module

private lemma axisEdge_surjective (C : SimplicialAt P v ι) (hP : Convex ℝ P) :
    Function.Surjective (C.axisEdge hP) := by
  rintro ⟨F, hv, hF, he, hdim⟩
  have hne : ∃ x ∈ F, x ≠ v := by
    by_contra! h
    have hEq : F = {v} := Set.Subset.antisymm (fun x hx => h x hx) (Set.singleton_subset_iff.mpr hv)
    rw [hEq, AffineSubspace.affineSpan_singleton, AffineSubspace.direction_singleton, finrank_bot] at hdim
    omega
  obtain ⟨x, hx, hxv⟩ := hne
  have hi : ∃ i, 0 < C.coord (x - v) i := by
    by_contra! h
    have hz (i : ι) := le_antisymm (h i) (C.nonneg x (he.subset hx) i)
    apply hxv
    have hh := C.expansion x (he.subset hx)
    exact sub_eq_zero.mp (by simpa [hz, eq_comm] using hh)
  obtain ⟨i, hi⟩ := hi
  have hs := C.step_in_face hP hv hF he hx hi
  have hdir : C.dir i ∈ (affineSpan ℝ F).direction := by
    have h := AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ hs) (mem_affineSpan ℝ hv)
    simpa using h
  have hline : (affineSpan ℝ F).direction = ℝ ∙ C.dir i := by
    have : Module.Finite ℝ (affineSpan ℝ F).direction :=
      Module.finite_of_finrank_pos (hdim ▸ Nat.zero_lt_one)
    apply (Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hdir) ?_).symm
    rw [hdim, finrank_span_singleton (C.linearIndependent_dir.ne_zero i)]
  refine ⟨i, Subtype.ext (Set.Subset.antisymm ?_ ?_)⟩
  · intro y hy
    have hy' : y ∈ C.axisFace i := hy
    have hsum := C.expansion y hy'.1
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hy'.2 j hj, zero_smul]) (by simp)] at hsum
    let r := C.coord (y - v) i
    have hr : 0 ≤ r := C.nonneg y hy'.1 i
    have hyEq : y = v + r • C.dir i := by
      change r • C.dir i = y - v at hsum
      rw [hsum]
      abel
    by_cases hr1 : r ≤ 1
    · have h := hF hv hs (sub_nonneg.mpr hr1) hr (by ring)
      convert h using 1
      rw [hyEq]
      module
    · apply he.right_mem_of_mem_openSegment (he.subset hv) hy'.1 hs
      have hr0 : 0 < r := by linarith
      refine ⟨1 - r⁻¹, r⁻¹, sub_pos.mpr (inv_lt_one_of_one_lt₀ (lt_of_not_ge hr1)),
        inv_pos.mpr hr0, by ring, ?_⟩
      rw [hyEq]
      have hh : r⁻¹ * r = 1 := inv_mul_cancel₀ hr0.ne'
      simp only [smul_add, smul_smul, hh, one_smul]
      rw [← add_assoc, ← add_smul, sub_add_cancel, one_smul]
  · intro y hy
    have hh := AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ hy) (mem_affineSpan ℝ hv)
    rw [hline, Submodule.mem_span_singleton] at hh
    obtain ⟨r, hr⟩ := hh
    refine ⟨he.subset hy, fun j hj => ?_⟩
    change r • C.dir i = y - v at hr
    rw [← hr, map_smul, C.coord_dir]
    simp [hj]

/-- The incident edges are exactly the axis faces of the displacement cone. -/
noncomputable def edgeEquiv (C : SimplicialAt P v ι) (hP : Convex ℝ P) : ι ≃ EdgeAt P v :=
  Equiv.ofBijective (C.axisEdge hP) ⟨by
    intro i j hij
    by_contra h
    have hface : C.axisFace i = C.axisFace j := congrArg Subtype.val hij
    have hs := C.step_mem_axis i
    rw [hface] at hs
    have hh := hs.2 i h
    simp [C.coord_dir] at hh, C.axisEdge_surjective hP⟩

theorem card_edges (C : SimplicialAt P v ι) (hP : Convex ℝ P) :
    Finite (EdgeAt P v) ∧ Nat.card (EdgeAt P v) = Fintype.card ι := by
  exact ⟨Finite.of_equiv ι (C.edgeEquiv hP), by
    rw [← Nat.card_congr (C.edgeEquiv hP), Nat.card_eq_fintype_card]⟩

end SimplicialAt
end Geometry

private def ordinaryAtOrbit {n : ℕ} {w : Coord (n + 1)} (hw : StrictMono w) {x : Coord (n + 1)}
    (hx : x ∈ ordinaryOrbit w) : SimplicialAt (ordinaryPolytope w) x (Fin n) := by
  classical
  let σ := Classical.choose hx
  have hσ : act σ (fun _ => false) w = x := Classical.choose_spec hx
  exact hσ ▸ act_ordinaryPolytope w σ ▸ (ordinaryAtIncreasing hw).image (act σ (fun _ => false))

private def signedAtOrbit {n : ℕ} {w : Coord (n + 1)} (hw : StrictMono w) (hp : 0 < w 0)
    {x : Coord (n + 1)} (hx : x ∈ signedOrbit w) : SimplicialAt (signedPolytope w) x (Fin (n + 1)) := by
  classical
  let a := Classical.choose hx
  have ha : act a.1 a.2 w = x := Classical.choose_spec hx
  exact ha ▸ act_signedPolytope w a.1 a.2 ▸ (signedAtIncreasing hw hp).image (act a.1 a.2)

private def cubeAtCorner {k : ℕ} {x : Coord k}
    (hx : x ∈ signedOrbit (cubeTop k)) : SimplicialAt (cube k) x (Fin k) := by
  classical
  let a := Classical.choose hx
  have ha : act a.1 a.2 (cubeTop k) = x := Classical.choose_spec hx
  have he : act a.1 a.2 '' cube k = cube k := act_signedPolytope (cubeTop k) a.1 a.2
  exact ha ▸ he ▸ (cubeAtTop k).image (act a.1 a.2)

theorem ordinaryOrbit_eq_vertices {n : ℕ} {w : Coord (n + 1)} (hw : StrictMono w) :
    (ordinaryPolytope w).extremePoints ℝ = ordinaryOrbit w :=
  Set.Subset.antisymm (extremePoints_convexHull_subset) (fun _ hx => (ordinaryAtOrbit hw hx).extremePoint)

theorem signedOrbit_eq_vertices {n : ℕ} {w : Coord (n + 1)} (hw : StrictMono w) (hp : 0 < w 0) :
    (signedPolytope w).extremePoints ℝ = signedOrbit w :=
  Set.Subset.antisymm (extremePoints_convexHull_subset)
    (fun _ hx => (signedAtOrbit hw hp hx).extremePoint)

theorem cube_vertices (k : ℕ) : (cube k).extremePoints ℝ = signedOrbit (cubeTop k) :=
  Set.Subset.antisymm (extremePoints_convexHull_subset)
    (fun _ hx => (cubeAtCorner hx).extremePoint)

abbrev ordinaryProduct {m : ℕ} (w : Coord m) (k : ℕ) := ordinaryPolytope w ×ˢ cube k
abbrev signedProduct {m : ℕ} (w : Coord m) (k : ℕ) := signedPolytope w ×ˢ cube k

def ordinaryProductAtVertex {n k : ℕ} {w : Coord (n + 1)} (hw : StrictMono w)
    {v : Coord (n + 1) × Coord k} (hv : v ∈ (ordinaryProduct w k).extremePoints ℝ) :
    SimplicialAt (ordinaryProduct w k) v (Fin n ⊕ Fin k) := by
  rw [extremePoints_prod, ordinaryOrbit_eq_vertices hw, cube_vertices] at hv
  exact (ordinaryAtOrbit hw hv.1).prod (cubeAtCorner hv.2)

def signedProductAtVertex {n k : ℕ} {w : Coord (n + 1)} (hw : StrictMono w) (hp : 0 < w 0)
    {v : Coord (n + 1) × Coord k} (hv : v ∈ (signedProduct w k).extremePoints ℝ) :
    SimplicialAt (signedProduct w k) v (Fin (n + 1) ⊕ Fin k) := by
  rw [extremePoints_prod, signedOrbit_eq_vertices hw hp, cube_vertices] at hv
  exact (signedAtOrbit hw hp hv.1).prod (cubeAtCorner hv.2)

theorem ordinaryProduct_finrank {n : ℕ} {w : Coord (n + 1)} (hw : StrictMono w) (k : ℕ) :
    Module.finrank ℝ (affineSpan ℝ (ordinaryProduct w k)).direction = n + k := by
  simpa only [Fintype.card_sum, Fintype.card_fin] using
    ((ordinaryAtIncreasing hw).prod (cubeAtTop k)).finrank_direction

section AffineImage

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
variable {P : Set E} {v : E} {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem affine_image_extremePoints (e : E ≃ᵃ[ℝ] F) (P : Set E) :
    e '' P.extremePoints ℝ = (e '' P).extremePoints ℝ := by
  ext b
  obtain ⟨a, rfl⟩ := e.surjective b
  have he (x y : E) : e '' openSegment ℝ x y = openSegment ℝ (e x) (e y) :=
    image_openSegment ℝ e.toAffineMap x y
  simp only [mem_extremePoints, e.surjective.forall, e.injective.mem_set_image,
    e.injective.eq_iff, ← he]

private theorem simple_affineImage_of_charts (hP : Convex ℝ P)
    (C : ∀ v ∈ P.extremePoints ℝ, SimplicialAt P v ι) (e : E ≃ᵃ[ℝ] F) :
    IsSimple (e '' P) := by
  intro z hz
  rw [← affine_image_extremePoints e P] at hz
  obtain ⟨v, hv, rfl⟩ := hz
  let D := (C v hv).affineImage e
  rw [D.finrank_direction]
  exact D.card_edges (hP.affine_image e.toAffineMap)

/-- Simplicity transports along the affine identification with the ordinary product. -/
theorem ordinaryProduct_affineImage_simple {n k : ℕ} {w : Coord (n + 1)} (hw : StrictMono w)
    (e : (Coord (n + 1) × Coord k) ≃ᵃ[ℝ] F) : IsSimple (e '' ordinaryProduct w k) :=
  simple_affineImage_of_charts ((convex_convexHull ℝ _).prod (convex_convexHull ℝ _))
    (fun _ hv => ordinaryProductAtVertex hw hv) e

/-- Simplicity transports along the affine identification with the signed product. -/
theorem signedProduct_affineImage_simple {n k : ℕ} {w : Coord (n + 1)} (hw : StrictMono w)
    (hp : 0 < w 0) (e : (Coord (n + 1) × Coord k) ≃ᵃ[ℝ] F) :
    IsSimple (e '' signedProduct w k) :=
  simple_affineImage_of_charts ((convex_convexHull ℝ _).prod (convex_convexHull ℝ _))
    (fun _ hv => signedProductAtVertex hw hp hv) e

end AffineImage

end WachsOrbitSimplicity
