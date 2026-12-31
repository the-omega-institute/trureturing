/- GID: D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/Ray207/RayWitness
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/Ray207/RayWitness
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: none
   digest: The integer realization of ray 207 -/

/- Derived from the preserved ER111 proof by this project.
   ER207 data: He, Hubeny and Rota, JHEP 06 (2025) 055. -/

module

import Mathlib.Tactic.Ring

import all D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation.GraphModel
import all D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation.CutTheory

/-! The integer realization of ray 207 -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.privateModule false
set_option maxRecDepth 10000
set_option linter.style.longLine.maxLineLength 700
open scoped BigOperators
open D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation

namespace D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation.Ray207

/-! Graph realization and exact extremality of twice the primitive ER207. -/

section RayWitness

set_option maxRecDepth 4096

private def subsetOfMask (m : ℕ) (x : Fin (2 ^ m)) : Finset (Fin m) :=
  Finset.univ.filter (fun p => x.val.testBit p.val)

private theorem mask_surjective (m : ℕ) : Function.Surjective (subsetOfMask m) := by
  have hinj : Function.Injective (subsetOfMask m) := by
    intro a b h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < m
    · have he := (Finset.ext_iff.mp h) (⟨i, hi⟩ : Fin m)
      simp only [subsetOfMask, Finset.mem_filter, Finset.mem_univ, true_and] at he
      cases ha : a.val.testBit i <;> cases hb : b.val.testBit i <;> simp_all
    · have hpow : 2 ^ m ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (a.isLt.trans_le hpow),
        Nat.testBit_lt_two_pow (b.isLt.trans_le hpow)]
  exact (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp [Fintype.card_finset]⟩ |>.2

private def coalition (x : Fin 128) : Finset (Fin 7) := subsetOfMask 7 x

@[simp] private theorem mem_coalition (x : Fin 128) (p : Fin 7) :
    p ∈ coalition x ↔ x.val.testBit p.val = true := by simp [coalition, subsetOfMask]

private theorem coalition_zero : coalition 0 = ∅ := by decide +kernel

private theorem coalition_full : coalition 127 = Finset.univ := by decide +kernel

private theorem coalition_surjective : Function.Surjective coalition := mask_surjective 7

private noncomputable def coalitionMask (X : Finset (Fin 7)) : Fin 128 :=
  Function.surjInv coalition_surjective X

@[simp] private theorem coalition_coalitionMask (X : Finset (Fin 7)) :
    coalition (coalitionMask X) = X := Function.rightInverse_surjInv coalition_surjective X

private theorem coalitionMask_coalition (x : Fin 128) : coalitionMask (coalition x) = x := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 7
  · have h := (Finset.ext_iff.mp (coalition_coalitionMask (coalition x))) (⟨i, hi⟩ : Fin 7)
    simp only [mem_coalition] at h
    cases ha : (coalitionMask (coalition x)).val.testBit i <;> cases hb : x.val.testBit i <;>
      simp_all
  · have hpow : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((coalitionMask (coalition x)).isLt.trans_le hpow),
      Nat.testBit_lt_two_pow (x.isLt.trans_le hpow)]

set_option linter.style.longLine.maxLineLength 160 in
/-- The published integer entries packed in four-bit digits, in increasing coalition-mask order. -/
private def rayNat (x : Fin 128) : ℕ :=
  (0x2242444244446642446446446666664244646664644666446666664666464422446466646666664466644646664644246666664464464424664444244424220 >>> (4 * x.val)) % 16

private noncomputable def ray (X : Finset (Fin 7)) : ℝ := rayNat (coalitionMask X)

private theorem ray_coalition (x : Fin 128) : ray (coalition x) = (rayNat x : ℝ) := by
  rw [ray, coalitionMask_coalition]

set_option maxHeartbeats 4000000 in
-- The kernel checks positivity over the 128 coalition masks.
theorem ray_nowhere_zero : IsNowhereZero 6 ray := by
  have h : ∀ x : Fin 128, x ≠ 0 → x ≠ 127 → 0 < rayNat x := by decide +kernel
  intro X hne hproper
  obtain ⟨x, rfl⟩ := coalition_surjective X
  rw [ray_coalition]
  exact_mod_cast h x (fun hx => by subst x; rw [coalition_zero] at hne; exact hne.ne_empty rfl)
    (fun hx => by subst x; exact hproper coalition_full)

/-- The base four-cycle and its boundary edges. The four bulk vertices are first,
followed by A, B, C, D, E, F and O. -/
private def seedEdges : List (Fin 11 × Fin 11 × ℕ) :=
  [(0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 0, 2), (4, 0, 1), (5, 0, 2), (4, 1, 1), (6, 1, 2), (8, 1, 1), (8, 2, 1), (9, 2, 1), (10, 2, 2), (7, 3, 2), (9, 3, 1)]

private def edgeWeight (e : Fin 11 × Fin 11 × ℕ) (u v : Fin 11) : ℕ :=
  (if u = e.1 ∧ v = e.2.1 then e.2.2 else 0) +
  (if v = e.1 ∧ u = e.2.1 then e.2.2 else 0)

private def seedWeight (u v : Fin 11) : ℕ := (seedEdges.map fun e => edgeWeight e u v).sum

private def seedLabel (v : Fin 11) : Option (Fin 7) :=
  if h : 4 ≤ v.val then some ⟨v.val - 4, by omega⟩ else none

set_option maxHeartbeats 4000000 in
-- The diagonal check reduces each of the eleven vertex weights.
private noncomputable abbrev rayGraph : GraphModel 6 where
  numVerts := 11
  w u v := seedWeight u v
  nonneg _ _ := Nat.cast_nonneg _
  symm u v := by
    have h (e : Fin 11 × Fin 11 × ℕ) : edgeWeight e u v = edgeWeight e v u := by
      simp [edgeWeight, add_comm]
    simp only [seedWeight, h]
  diag u := by
    have h : ∀ a : Fin 11, seedWeight a a = 0 := by decide +kernel
    exact_mod_cast h u
  label := seedLabel
  appears p := ⟨⟨p.val + 4, by omega⟩, by simp [seedLabel]⟩

private def seedBit (x : Fin 128) (z : Fin 16) (v : Fin 11) : Bool :=
  if v.val < 4 then z.val.testBit v.val else x.val.testBit (v.val - 4)

private def seedSide (x : Fin 128) (z : Fin 16) : Finset (Fin 11) :=
  Finset.univ.filter fun v => seedBit x z v

private theorem seedSide_feasible (x : Fin 128) (z : Fin 16) :
    cutFeasible rayGraph (coalition x) (seedSide x z) := by
  intro v p hp
  change seedLabel v = some p at hp
  have hvlt : v.val < 11 := v.isLt
  by_cases hv : 4 ≤ v.val
  · have he : (⟨v.val - 4, by omega⟩ : Fin 7) = p := by
      simpa [seedLabel, hv] using hp
    subst p
    change (v : Fin 11) ∈ seedSide x z ↔ (⟨v.val - 4, by omega⟩ : Fin 7) ∈ coalition x
    simp [seedSide, seedBit, Nat.not_lt_of_ge hv]
  · simp [seedLabel, hv] at hp

private theorem feasible_seedSide {x : Fin 128} {A : Finset (Fin 11)}
    (hA : cutFeasible rayGraph (coalition x) A) : ∃ z, A = seedSide x z := by
  let bulk : Finset (Fin 4) := Finset.univ.filter (fun u => (⟨u.val, by omega⟩ : Fin 11) ∈ A)
  obtain ⟨z, hz⟩ := mask_surjective 4 bulk
  refine ⟨z, Finset.ext fun v => ?_⟩
  by_cases hv : v.val < 4
  · have h := (Finset.ext_iff.mp hz) (⟨v.val, hv⟩ : Fin 4)
    simpa [seedSide, seedBit, hv, subsetOfMask, bulk] using h.symm
  · have h₄ : 4 ≤ v.val := by omega
    let p : Fin 7 := ⟨v.val - 4, by omega⟩
    have hp : rayGraph.label v = some p := by change seedLabel v = some p; simp [seedLabel, p, h₄]
    simpa [seedSide, seedBit, hv, p] using hA v p hp

private def seedCost (x : Fin 128) (z : Fin 16) : ℕ :=
  (seedEdges.map fun (l, r, w) => if seedBit x z l = seedBit x z r then 0 else w).sum

set_option maxHeartbeats 4000000 in
-- The cut-cost calculation expands two sums over graph edges.
private theorem seedCost_eq (x : Fin 128) (z : Fin 16) :
    cutCost rayGraph (seedSide x z) = (seedCost x z : ℝ) := by
  have h := cut_double (G := rayGraph) (seedSide x z)
  have hb (v : Fin 11) : bit (G := rayGraph) (seedSide x z) v = seedBit x z v := by
    simp [bit, seedSide]
  simp_rw [hb] at h
  let b := seedBit x z
  change (∑ u : Fin 11, ∑ v : Fin 11, (seedWeight u v : ℝ) * gap (b u) (b v)) = _ at h
  have he (e : Fin 11 × Fin 11 × ℕ) :
      (∑ u : Fin 11, ∑ v : Fin 11, (edgeWeight e u v : ℝ) * gap (b u) (b v)) =
        2 * (if b e.1 = b e.2.1 then 0 else (e.2.2 : ℝ)) := by
    simp only [edgeWeight, Nat.cast_add, Nat.cast_ite, Nat.cast_zero, add_mul,
      Finset.sum_add_distrib]
    have ha (u : Fin 11) :
        (∑ v : Fin 11, (if u = e.1 ∧ v = e.2.1 then (e.2.2 : ℝ) else 0) * gap (b u) (b v)) =
          if u = e.1 then (e.2.2 : ℝ) * gap (b u) (b e.2.1) else 0 := by
      by_cases hu : u = e.1 <;> simp [hu, ite_mul, Finset.sum_ite_eq']
    have hd (u : Fin 11) :
        (∑ v : Fin 11, (if v = e.1 ∧ u = e.2.1 then (e.2.2 : ℝ) else 0) * gap (b u) (b v)) =
          if u = e.2.1 then (e.2.2 : ℝ) * gap (b u) (b e.1) else 0 := by
      by_cases hu : u = e.2.1 <;> simp [hu, ite_mul, Finset.sum_ite_eq']
    simp_rw [ha, hd, Finset.sum_ite_eq']
    by_cases hb' : b e.1 = b e.2.1
    · simp [gap, hb']
    · have hb'' : b e.2.1 ≠ b e.1 := Ne.symm hb'
      simp [gap, hb', hb'', two_mul]
  have hs (E : List (Fin 11 × Fin 11 × ℕ)) :
      (∑ u : Fin 11, ∑ v : Fin 11, ((E.map fun e => edgeWeight e u v).sum : ℝ) *
        gap (b u) (b v)) =
      2 * (((E.map fun (l, r, w) => if b l = b r then 0 else w).sum : ℕ) : ℝ) := by
    induction E with
    | nil => simp
    | cons e E ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul, Finset.sum_add_distrib, ih]
      rw [he, mul_add]
      obtain ⟨l, r, w⟩ := e
      simp only [Nat.cast_ite, Nat.cast_zero]
  have hc := hs seedEdges
  change (∑ u : Fin 11, ∑ v : Fin 11, (seedWeight u v : ℝ) * gap (b u) (b v)) =
    2 * (seedCost x z : ℝ) at hc
  linarith only [h.symm.trans hc]

private def witnessCompl (x : Fin 128) : Fin 128 := ⟨127 - x.val, by omega⟩

set_option maxHeartbeats 4000000 in
-- The kernel checks complement bits over all coalition masks.
private theorem coalition_witnessCompl (x : Fin 128) :
    coalition (witnessCompl x) = (coalition x)ᶜ := by
  have h : ∀ (y : Fin 128) (p : Fin 7),
      (witnessCompl y).val.testBit p.val = !(y.val.testBit p.val) := by decide +kernel
  ext p
  simp [h]

private def witnessJoin (x y : Fin 128) : Fin 128 :=
  ⟨x.val ||| y.val, Nat.or_lt_two_pow (n := 7) x.isLt y.isLt⟩

private theorem coalition_witnessJoin (x y : Fin 128) :
    coalition (witnessJoin x y) = coalition x ∪ coalition y := by
  ext p
  simp [witnessJoin]

private def witnessSingle (p : Fin 7) : Fin 128 :=
  ⟨2 ^ p.val, by
    change 2 ^ p.val < 2 ^ 7
    exact Nat.pow_lt_pow_right (by decide) p.isLt⟩

private theorem coalition_witnessSingle (p : Fin 7) :
    coalition (witnessSingle p) = {p} := by
  ext q
  simp [witnessSingle, Nat.testBit_two_pow, Fin.ext_iff, eq_comm]

set_option maxHeartbeats 4000000 in
-- The kernel checks every pair of distinct colors.
private theorem ray_pairAdd (p q : Fin 7) (h : p ≠ q) :
    ray {p} + ray {q} = ray ({p} ∪ {q}) := by
  have cert : ∀ p q : Fin 7, p ≠ q →
      rayNat (witnessSingle p) + rayNat (witnessSingle q) =
      rayNat (witnessJoin (witnessSingle p) (witnessSingle q)) := by decide +kernel
  rw [← coalition_witnessSingle p, ← coalition_witnessSingle q, ← coalition_witnessJoin]
  simp_rw [ray_coalition]
  exact_mod_cast cert p q h

private def liftCoord (k : Fin 64) : Fin 128 := ⟨k.val, by omega⟩

private def representative (x : Fin 128) : Fin 64 :=
  ⟨min x.val (127 - x.val), by omega⟩

private theorem lift_representative_choice (x : Fin 128) :
    liftCoord (representative x) = x ∨ liftCoord (representative x) = witnessCompl x := by
  by_cases h : x.val ≤ 127 - x.val
  · left
    exact Fin.ext (Nat.min_eq_left h)
  · right
    exact Fin.ext (Nat.min_eq_right (by omega))

set_option maxHeartbeats 4000000 in
-- The kernel checks complement symmetry on all masks.
private theorem rayNat_representative : ∀ x : Fin 128,
    rayNat (liftCoord (representative x)) = rayNat x := by decide +kernel

set_option maxHeartbeats 4000000 in
-- The kernel checks 64 cut minima over 16 candidates each.
private theorem ray_graph_entropy_representative (k : Fin 64) :
    entropy rayGraph (coalition (liftCoord k)) = (rayNat (liftCoord k) : ℝ) := by
  have checked : ∀ k : Fin 64,
      ((List.finRange 16).map (seedCost (liftCoord k))).min? =
        some (rayNat (liftCoord k)) := by decide +kernel
  let x := liftCoord k
  obtain ⟨A, hA, hs⟩ := exists_min (G := rayGraph) (coalition x)
  obtain ⟨z, rfl⟩ := feasible_seedSide hA
  obtain ⟨hwMem, hxMin⟩ := List.min?_eq_some_iff.mp (checked k)
  obtain ⟨w, _, hw⟩ := List.mem_map.mp hwMem
  refine le_antisymm ?_ ?_
  · have he := entropy_le (seedSide_feasible x w)
    rwa [seedCost_eq, hw] at he
  · rw [← hs, seedCost_eq]
    have hz : seedCost x z ∈ (List.finRange 16).map (seedCost x) :=
      List.mem_map.mpr ⟨z, by simp, rfl⟩
    exact_mod_cast hxMin _ hz

theorem ray_graph_entropy (X : Finset (Fin 7)) : entropy rayGraph X = ray X := by
  obtain ⟨x, rfl⟩ := coalition_surjective X
  rw [ray_coalition]
  have h := ray_graph_entropy_representative (representative x)
  rw [rayNat_representative] at h
  rcases lift_representative_choice x with hx | hx
  · simpa only [hx] using h
  · simpa only [hx, coalition_witnessCompl, entropy_compl] using h

private def witnessActive : Array (Fin 128 × Fin 128) :=
  #[(1, 2), (1, 16), (2, 16), (2, 17), (1, 32), (2, 32), (2, 33), (16, 32), (16, 33), (16, 34), (1, 4), (2, 4), (4, 16), (4, 18), (4, 32), (4, 33), (4, 34), (4, 48), (4, 104), (1, 8), (2, 8), (4, 8), (4, 9), (4, 10), (8, 16), (8, 17), (8, 18), (8, 20), (8, 32), (8, 33), (8, 36), (8, 48), (8, 84), (1, 112), (1, 64), (2, 64), (2, 65), (4, 64), (4, 65), (4, 66), (7, 64), (8, 64), (8, 65), (8, 66), (8, 68), (11, 64), (16, 42), (16, 64), (16, 65), (16, 66), (16, 72), (21, 32), (32, 64), (32, 65), (32, 66), (32, 68), (1, 104), (2, 112), (2, 84), (4, 42), (8, 21), (7, 32)]

private def witnessRow (i : Fin 62) : Fin 128 × Fin 128 :=
  witnessActive[i.val]'(show i.val < witnessActive.size from i.isLt)

set_option maxHeartbeats 4000000 in
-- The kernel checks all 62 tight cuts.
private theorem witness_active_tight : ∀ i : Fin 62,
    (witnessRow i).1.val &&& (witnessRow i).2.val = 0 ∧
    rayNat (witnessRow i).1 + rayNat (witnessRow i).2 =
      rayNat (witnessJoin (witnessRow i).1 (witnessRow i).2) := by decide +kernel


private theorem witness_disjoint {a b : Fin 128} (hd : a.val &&& b.val = 0) :
    Disjoint (coalition a) (coalition b) := by
  refine Finset.disjoint_left.mpr (fun p ha hb => ?_)
  have h := congrArg (fun n : ℕ => n.testBit p.val) hd
  simp [(mem_coalition a p).mp ha, (mem_coalition b p).mp hb] at h


private def basisRoot (i : Fin 7) : Fin 64 := #[1, 2, 16, 32, 4, 8, 63][i.val]!

private def basisCoef (k : Fin 64) (i : Fin 7) : ℤ :=
  (Int.ofNat ((0xeaabaabeabbaafeeabbabeebaefafaabeabfababfafeaaafeabeeafaeaebabbeafafea9bbfb9bbbaeeeafaeabeeafaebeaabbeaeeabaeaeaebabaebebbafbaefaaebebaeeebaa6febbef9babbaaafeabeaaeeababeb6faebeaefaa6feaeaebaaeeaa7beabaeaeaebaaaabeaaeaaaeaaa >>> (2 * (7 * k.val + i.val))) % 4)) - 2

private def basisRank (k : Fin 64) : ℕ :=
  (0x239259a7a20aabb12b4a248c31c9f86f79dcd140f1c6140d76ddce1b6994ced0d1030808985d6b95500a4c2c0040000 >>> (6 * k.val)) % 64

private def basisRow (k : Fin 64) : Fin 62 := Fin.ofNat 62 (basisRank k - 1)

private def foldedA (i : Fin 62) : Fin 64 := representative (witnessRow i).1

private def foldedB (i : Fin 62) : Fin 64 := representative (witnessRow i).2

private def foldedU (i : Fin 62) : Fin 64 :=
  representative (witnessJoin (witnessRow i).1 (witnessRow i).2)

private theorem basis_zero_cert : ∀ i : Fin 7, basisCoef 0 i = 0 := by decide +kernel

private theorem basis_root_cert : ∀ i j : Fin 7,
    basisCoef (basisRoot i) j = (if i = j then 1 else 0) := by decide +kernel

private def basisStepChecked (k : Fin 64) : Prop :=
  let a := foldedA (basisRow k)
  let b := foldedB (basisRow k)
  let u := foldedU (basisRow k)
  k = 0 ∨ (∃ i : Fin 7, basisRoot i = k) ∨
    (∀ j, basisCoef a j + basisCoef b j = basisCoef u j) ∧
    ((k = a ∧ basisRank b < basisRank k ∧ basisRank u < basisRank k) ∨
     (k = b ∧ basisRank a < basisRank k ∧ basisRank u < basisRank k) ∨
     (k = u ∧ basisRank a < basisRank k ∧ basisRank b < basisRank k))

set_option maxHeartbeats 4000000 in
-- The kernel verifies the coefficient recurrence for every coordinate.
private theorem basis_step_cert :
    ∀ k : Fin 64, basisStepChecked k := by
  unfold basisStepChecked
  decide +kernel

set_option maxHeartbeats 4000000 in
-- The kernel checks the coefficient identity for all 64 coordinates.
private theorem basis_norm_cert : ∀ k : Fin 64,
    (∑ i : Fin 7, basisCoef k i * (rayNat (liftCoord (basisRoot i)) : ℤ)) =
      (rayNat (liftCoord k) : ℤ) := by decide +kernel

private def basisResidual (i : Fin 62) (j : Fin 7) : ℤ :=
  basisCoef (foldedA i) j + basisCoef (foldedB i) j - basisCoef (foldedU i) j

set_option maxHeartbeats 4000000 in
-- This proof eliminates the coordinates and solves the five remaining equations.
/-- Sixty-two tight subadditivity equations determine the pure vector.
The equations first express the nonsingleton coordinates in terms of the
six visible singleton coordinates. Five more equations determine those
singletons from the first one. -/
private theorem tight_coordinates
    (f : Finset (Fin 7) → ℝ) (hzero : f ∅ = 0)
    (hpure : ∀ X, f Xᶜ = f X)
    (htight : ∀ a b : Fin 128,
      Disjoint (coalition a) (coalition b) →
      rayNat a + rayNat b = rayNat (witnessJoin a b) →
      f (coalition a) + f (coalition b) = f (coalition (witnessJoin a b))) :
    ∀ X, f X = (f (coalition 1) / 2) * ray X := by
  let c (k : Fin 64) := f (coalition (liftCoord k))
  have hfold (x : Fin 128) : c (representative x) = f (coalition x) := by
    rcases lift_representative_choice x with h | h
    · simp [c, h]
    · simp [c, h, coalition_witnessCompl, hpure]
  have tight (i : Fin 62) :
      let a := (witnessRow i).1
      let b := (witnessRow i).2
      c (representative a) + c (representative b) = c (representative (witnessJoin a b)) := by
    simpa only [hfold] using htight (witnessRow i).1 (witnessRow i).2
      (witness_disjoint (witness_active_tight i).1) (witness_active_tight i).2
  -- The 57 successive equations express new coordinates in terms of the six basis coordinates.
  let val (k : Fin 64) : ℝ := ∑ j : Fin 7, (basisCoef k j : ℝ) * c (basisRoot j)
  have hbaseAt : ∀ n, ∀ k : Fin 64, basisRank k = n → c k = val k := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro k hk
      rcases basis_step_cert k with h0 | hr | ⟨hc, hstep⟩
      · subst k
        have h0 : coalition (liftCoord 0) = ∅ := by decide +kernel
        have hz : c 0 = 0 := by simpa [c, h0] using hzero
        rw [hz]
        simp [val, basis_zero_cert]
      · obtain ⟨i, rfl⟩ := hr
        simp [val, basis_root_cert, ite_mul, Finset.sum_ite_eq]
      · let a := foldedA (basisRow k)
        let b := foldedB (basisRow k)
        let u := foldedU (basisRow k)
        have ht : c a + c b = c u := tight (basisRow k)
        have hv : val a + val b = val u := by
          refine (Finset.sum_add_distrib.symm.trans (Finset.sum_congr rfl ?_))
          intro j _
          rw [← add_mul, ← Int.cast_add, hc]
        have lower (x : Fin 64) (h : basisRank x < basisRank k) : c x = val x :=
          ih _ (hk ▸ h) x rfl
        rcases hstep with ⟨e, hb, hu⟩ | ⟨e, ha, hu⟩ | ⟨e, ha, hb⟩
        · rw [e]
          linarith only [ht, hv, lower b hb, lower u hu]
        · rw [e]
          linarith only [ht, hv, lower a ha, lower u hu]
        · rw [e]
          linarith only [ht, hv, lower a ha, lower b hb]
  have hbase (k : Fin 64) : c k = val k := hbaseAt _ k rfl
  have hr (i : Fin 62) :
      ∑ j : Fin 7, (basisResidual i j : ℝ) * c (basisRoot j) = 0 := by
    have he : c (foldedA i) + c (foldedB i) = c (foldedU i) := tight i
    simp only [hbase] at he
    simp only [basisResidual, Int.cast_sub, Int.cast_add, sub_mul, add_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    exact sub_eq_zero.mpr he
  have u0 := hr 56
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at u0
  change (((2 : ℤ) : ℝ) * c 1 + (((0 : ℤ) : ℝ) * c 2 + (((0 : ℤ) : ℝ) * c 16 + (((0 : ℤ) : ℝ) * c 32 + (((-2 : ℤ) : ℝ) * c 4 + (((0 : ℤ) : ℝ) * c 8 + (((0 : ℤ) : ℝ) * c 63 + 0))))))) = 0 at u0
  norm_num at u0
  have e4 : c 4 = (2 : ℝ) * (c 1 / 2) := by
    linarith only [u0]
  have u1 := hr 57
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at u1
  change (((-2 : ℤ) : ℝ) * c 1 + (((2 : ℤ) : ℝ) * c 2 + (((0 : ℤ) : ℝ) * c 16 + (((0 : ℤ) : ℝ) * c 32 + (((0 : ℤ) : ℝ) * c 4 + (((0 : ℤ) : ℝ) * c 8 + (((0 : ℤ) : ℝ) * c 63 + 0))))))) = 0 at u1
  norm_num at u1
  have e2 : c 2 = (2 : ℝ) * (c 1 / 2) := by
    linarith only [u1]
  have u2 := hr 58
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at u2
  change (((0 : ℤ) : ℝ) * c 1 + (((2 : ℤ) : ℝ) * c 2 + (((0 : ℤ) : ℝ) * c 16 + (((0 : ℤ) : ℝ) * c 32 + (((0 : ℤ) : ℝ) * c 4 + (((-2 : ℤ) : ℝ) * c 8 + (((0 : ℤ) : ℝ) * c 63 + 0))))))) = 0 at u2
  norm_num at u2
  have e8 : c 8 = (2 : ℝ) * (c 1 / 2) := by
    linarith only [u2, e2]
  have u3 := hr 59
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at u3
  change (((0 : ℤ) : ℝ) * c 1 + (((0 : ℤ) : ℝ) * c 2 + (((-2 : ℤ) : ℝ) * c 16 + (((0 : ℤ) : ℝ) * c 32 + (((2 : ℤ) : ℝ) * c 4 + (((0 : ℤ) : ℝ) * c 8 + (((0 : ℤ) : ℝ) * c 63 + 0))))))) = 0 at u3
  norm_num at u3
  have e16 : c 16 = (2 : ℝ) * (c 1 / 2) := by
    linarith only [u3, e4]
  have u4 := hr 60
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at u4
  change (((0 : ℤ) : ℝ) * c 1 + (((0 : ℤ) : ℝ) * c 2 + (((0 : ℤ) : ℝ) * c 16 + (((-2 : ℤ) : ℝ) * c 32 + (((0 : ℤ) : ℝ) * c 4 + (((2 : ℤ) : ℝ) * c 8 + (((0 : ℤ) : ℝ) * c 63 + 0))))))) = 0 at u4
  norm_num at u4
  have e32 : c 32 = (2 : ℝ) * (c 1 / 2) := by
    linarith only [u4, e8]
  have u5 := hr 61
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at u5
  change (((0 : ℤ) : ℝ) * c 1 + (((0 : ℤ) : ℝ) * c 2 + (((0 : ℤ) : ℝ) * c 16 + (((2 : ℤ) : ℝ) * c 32 + (((0 : ℤ) : ℝ) * c 4 + (((0 : ℤ) : ℝ) * c 8 + (((-2 : ℤ) : ℝ) * c 63 + 0))))))) = 0 at u5
  norm_num at u5
  have e63 : c 63 = (2 : ℝ) * (c 1 / 2) := by
    linarith only [u5, e32]
  have hroot (i : Fin 7) : c (basisRoot i) =
      (rayNat (liftCoord (basisRoot i)) : ℝ) * (c 1 / 2) := by
    fin_cases i
    · change c 1 = ((2 : ℕ) : ℝ) * (c 1 / 2)
      ring
    · change c 2 = ((2 : ℕ) : ℝ) * (c 1 / 2)
      exact e2
    · change c 16 = ((2 : ℕ) : ℝ) * (c 1 / 2)
      exact e16
    · change c 32 = ((2 : ℕ) : ℝ) * (c 1 / 2)
      exact e32
    · change c 4 = ((2 : ℕ) : ℝ) * (c 1 / 2)
      exact e4
    · change c 8 = ((2 : ℕ) : ℝ) * (c 1 / 2)
      exact e8
    · change c 63 = ((2 : ℕ) : ℝ) * (c 1 / 2)
      exact e63
  have hcoords (k : Fin 64) : c k = (rayNat (liftCoord k) : ℝ) * (c 1 / 2) := by
    calc
      c k = val k := hbase k
      _ = (↑(∑ j : Fin 7, basisCoef k j * (rayNat (liftCoord (basisRoot j)) : ℤ)) : ℝ) * (c 1 / 2) := by
        rw [Int.cast_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [hroot, Int.cast_mul, Int.cast_natCast, mul_assoc]
      _ = _ := by rw [basis_norm_cert, Int.cast_natCast]
  intro X
  obtain ⟨x, rfl⟩ := coalition_surjective X
  rw [ray_coalition, ← hfold x, hcoords, rayNat_representative, mul_comm]
  rfl

/-- The constraints of the subadditivity cone on pure entropy profiles. -/
private structure SatisfiesSAC (S : Finset (Fin 7) → ℝ) : Prop where
  nonneg : ∀ X, 0 ≤ S X
  empty : S ∅ = 0
  pure : ∀ X, S Xᶜ = S X
  subadd : ∀ X Y, Disjoint X Y → S (X ∪ Y) ≤ S X + S Y

private theorem entropy_satisfiesSAC (G : GraphModel 6) : SatisfiesSAC (entropy G) :=
  ⟨entropy_nonneg, entropy_empty, entropy_compl, fun X Y _ => entropy_subadd X Y⟩

private theorem ray_SAC_decomposition (S₁ S₂ : Finset (Fin 7) → ℝ)
    (h₁ : SatisfiesSAC S₁) (h₂ : SatisfiesSAC S₂)
    (hsum : ∀ X, ray X = S₁ X + S₂ X) :
    ∃ c₁ ≥ 0, ∃ c₂ ≥ 0, (∀ X, S₁ X = c₁ * ray X) ∧ (∀ X, S₂ X = c₂ * ray X) := by
  have tight (a b : Fin 128)
      (hd : Disjoint (coalition a) (coalition b))
      (ht : rayNat a + rayNat b = rayNat (witnessJoin a b)) :
      S₁ (coalition a) + S₁ (coalition b) = S₁ (coalition (witnessJoin a b)) ∧
      S₂ (coalition a) + S₂ (coalition b) = S₂ (coalition (witnessJoin a b)) := by
    have ht' : ray (coalition a) + ray (coalition b) = ray (coalition (witnessJoin a b)) := by
      simp_rw [ray_coalition]
      exact_mod_cast ht
    simp only [hsum] at ht'
    have hA := h₁.subadd _ _ hd
    have hB := h₂.subadd _ _ hd
    rw [← coalition_witnessJoin] at hA hB
    exact ⟨by linarith only [ht', hA, hB], by linarith only [ht', hA, hB]⟩
  exact ⟨S₁ (coalition 1) / 2, div_nonneg (h₁.nonneg _) (by norm_num),
    S₂ (coalition 1) / 2, div_nonneg (h₂.nonneg _) (by norm_num),
    tight_coordinates S₁ h₁.empty h₁.pure fun a b hd h => (tight a b hd h).1,
    tight_coordinates S₂ h₂.empty h₂.pure fun a b hd h => (tight a b hd h).2⟩

theorem ray_extreme : IsExtremeRayHEC 6 ray := by
  refine ⟨⟨rayGraph, ray_graph_entropy⟩, ?_⟩
  intro S₁ S₂ h₁ h₂ hsum
  obtain ⟨G₁, hG₁⟩ := h₁
  obtain ⟨G₂, hG₂⟩ := h₂
  have h₁' : entropy G₁ = S₁ := funext hG₁
  have h₂' : entropy G₂ = S₂ := funext hG₂
  exact ray_SAC_decomposition _ _
    (h₁' ▸ entropy_satisfiesSAC G₁) (h₂' ▸ entropy_satisfiesSAC G₂) hsum

end RayWitness

end D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation.Ray207
