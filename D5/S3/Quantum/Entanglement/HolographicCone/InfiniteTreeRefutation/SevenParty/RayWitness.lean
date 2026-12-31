/- GID: D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/SevenParty/RayWitness
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/SevenParty/RayWitness
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: none
   digest: The split E graph -/

/- Derived from the ER111 graph and exact tight-SA certificate. -/
module

import all D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation.GraphModel
import all D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation.CutTheory

/-! The split E graph -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.privateModule false
set_option maxRecDepth 10000
set_option linter.style.longLine.maxLineLength 1100
open scoped BigOperators
open D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation
namespace D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation.SevenParty
/-! Graph realization and exact extremality of seven-party split of ER111. -/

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

private def coalition (x : Fin 256) : Finset (Fin 8) := subsetOfMask 8 x

@[simp] private theorem mem_coalition (x : Fin 256) (p : Fin 8) :
    p ∈ coalition x ↔ x.val.testBit p.val = true := by simp [coalition, subsetOfMask]

private theorem coalition_zero : coalition 0 = ∅ := by decide +kernel

private theorem coalition_full : coalition 255 = Finset.univ := by decide +kernel

private theorem coalition_surjective : Function.Surjective coalition := mask_surjective 8

private noncomputable def coalitionMask (X : Finset (Fin 8)) : Fin 256 :=
  Function.surjInv coalition_surjective X

@[simp] private theorem coalition_coalitionMask (X : Finset (Fin 8)) :
    coalition (coalitionMask X) = X := Function.rightInverse_surjInv coalition_surjective X

private theorem coalitionMask_coalition (x : Fin 256) : coalitionMask (coalition x) = x := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 8
  · have h := (Finset.ext_iff.mp (coalition_coalitionMask (coalition x))) (⟨i, hi⟩ : Fin 8)
    simp only [mem_coalition] at h
    cases ha : (coalitionMask (coalition x)).val.testBit i <;> cases hb : x.val.testBit i <;>
      simp_all
  · have hpow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((coalitionMask (coalition x)).isLt.trans_le hpow),
      Nat.testBit_lt_two_pow (x.isLt.trans_le hpow)]

set_option linter.style.longLine.maxLineLength 290 in
/-- The split-E integer entries packed in four-bit digits, in increasing coalition-mask order. -/
private def rayNat (x : Fin 256) : ℕ :=
  (0x112233423344554122334433445344323344556455645543445566556653443233445564556655434455665566554434554655445544332566554435443322112233445344556652334455445564554344556655665544345566554655443323443566556655443455465546554433234435443344332214554433243322110 >>> (4 * x.val)) % 16

private noncomputable def ray (X : Finset (Fin 8)) : ℝ := rayNat (coalitionMask X)

private theorem ray_coalition (x : Fin 256) : ray (coalition x) = (rayNat x : ℝ) := by
  rw [ray, coalitionMask_coalition]

set_option maxHeartbeats 4000000 in
-- The kernel checks positivity over the 256 coalition masks.
theorem ray_nowhere_zero : IsNowhereZero 7 ray := by
  have h : ∀ x : Fin 256, x ≠ 0 → x ≠ 255 → 0 < rayNat x := by decide +kernel
  intro X hne hproper
  obtain ⟨x, rfl⟩ := coalition_surjective X
  rw [ray_coalition]
  exact_mod_cast h x (fun hx => by subst x; rw [coalition_zero] at hne; exact hne.ne_empty rfl)
    (fun hx => by subst x; exact hproper coalition_full)

/-- The base four-cycle and its boundary edges. The four bulk vertices are first,
followed by A, B, C, D, E, F and O. -/
private def seedEdges : List (Fin 12 × Fin 12 × ℕ) :=
  [(0, 1, 1), (1, 2, 2), (2, 3, 1), (3, 0, 1), (4, 0, 1), (5, 0, 1), (6, 1, 2), (8, 1, 1), (7, 2, 2), (9, 2, 1), (11, 3, 1), (9, 3, 1), (10, 3, 2)]

private def edgeWeight (e : Fin 12 × Fin 12 × ℕ) (u v : Fin 12) : ℕ :=
  (if u = e.1 ∧ v = e.2.1 then e.2.2 else 0) +
  (if v = e.1 ∧ u = e.2.1 then e.2.2 else 0)

private def seedWeight (u v : Fin 12) : ℕ := (seedEdges.map fun e => edgeWeight e u v).sum

private def seedLabel (v : Fin 12) : Option (Fin 8) :=
  if h : 4 ≤ v.val then some ⟨v.val - 4, by omega⟩ else none

set_option maxHeartbeats 4000000 in
-- The diagonal check reduces each of the eleven vertex weights.
private noncomputable abbrev rayGraph : GraphModel 7 where
  numVerts := 12
  w u v := seedWeight u v
  nonneg _ _ := Nat.cast_nonneg _
  symm u v := by
    have h (e : Fin 12 × Fin 12 × ℕ) : edgeWeight e u v = edgeWeight e v u := by
      simp [edgeWeight, add_comm]
    simp only [seedWeight, h]
  diag u := by
    have h : ∀ a : Fin 12, seedWeight a a = 0 := by decide +kernel
    exact_mod_cast h u
  label := seedLabel
  appears p := ⟨⟨p.val + 4, by omega⟩, by simp [seedLabel]⟩

private def seedBit (x : Fin 256) (z : Fin 16) (v : Fin 12) : Bool :=
  if v.val < 4 then z.val.testBit v.val else x.val.testBit (v.val - 4)

private def seedSide (x : Fin 256) (z : Fin 16) : Finset (Fin 12) :=
  Finset.univ.filter fun v => seedBit x z v

private theorem seedSide_feasible (x : Fin 256) (z : Fin 16) :
    cutFeasible rayGraph (coalition x) (seedSide x z) := by
  intro v p hp
  change seedLabel v = some p at hp
  have hvlt : v.val < 12 := v.isLt
  by_cases hv : 4 ≤ v.val
  · have he : (⟨v.val - 4, by omega⟩ : Fin 8) = p := by
      simpa [seedLabel, hv] using hp
    subst p
    change (v : Fin 12) ∈ seedSide x z ↔ (⟨v.val - 4, by omega⟩ : Fin 8) ∈ coalition x
    simp [seedSide, seedBit, Nat.not_lt_of_ge hv]
  · simp [seedLabel, hv] at hp

private theorem feasible_seedSide {x : Fin 256} {A : Finset (Fin 12)}
    (hA : cutFeasible rayGraph (coalition x) A) : ∃ z, A = seedSide x z := by
  let bulk : Finset (Fin 4) := Finset.univ.filter (fun u => (⟨u.val, by omega⟩ : Fin 12) ∈ A)
  obtain ⟨z, hz⟩ := mask_surjective 4 bulk
  refine ⟨z, Finset.ext fun v => ?_⟩
  by_cases hv : v.val < 4
  · have h := (Finset.ext_iff.mp hz) (⟨v.val, hv⟩ : Fin 4)
    simpa [seedSide, seedBit, hv, subsetOfMask, bulk] using h.symm
  · have h₄ : 4 ≤ v.val := by omega
    let p : Fin 8 := ⟨v.val - 4, by omega⟩
    have hp : rayGraph.label v = some p := by change seedLabel v = some p; simp [seedLabel, p, h₄]
    simpa [seedSide, seedBit, hv, p] using hA v p hp

private def seedCost (x : Fin 256) (z : Fin 16) : ℕ :=
  (seedEdges.map fun (l, r, w) => if seedBit x z l = seedBit x z r then 0 else w).sum

set_option maxHeartbeats 4000000 in
-- The cut-cost calculation expands two sums over graph edges.
private theorem seedCost_eq (x : Fin 256) (z : Fin 16) :
    cutCost rayGraph (seedSide x z) = (seedCost x z : ℝ) := by
  have h := cut_double (G := rayGraph) (seedSide x z)
  have hb (v : Fin 12) : bit (G := rayGraph) (seedSide x z) v = seedBit x z v := by
    simp [bit, seedSide]
  simp_rw [hb] at h
  let b := seedBit x z
  change (∑ u : Fin 12, ∑ v : Fin 12, (seedWeight u v : ℝ) * gap (b u) (b v)) = _ at h
  have he (e : Fin 12 × Fin 12 × ℕ) :
      (∑ u : Fin 12, ∑ v : Fin 12, (edgeWeight e u v : ℝ) * gap (b u) (b v)) =
        2 * (if b e.1 = b e.2.1 then 0 else (e.2.2 : ℝ)) := by
    simp only [edgeWeight, Nat.cast_add, Nat.cast_ite, Nat.cast_zero, add_mul,
      Finset.sum_add_distrib]
    have ha (u : Fin 12) :
        (∑ v : Fin 12, (if u = e.1 ∧ v = e.2.1 then (e.2.2 : ℝ) else 0) * gap (b u) (b v)) =
          if u = e.1 then (e.2.2 : ℝ) * gap (b u) (b e.2.1) else 0 := by
      by_cases hu : u = e.1 <;> simp [hu, ite_mul, Finset.sum_ite_eq']
    have hd (u : Fin 12) :
        (∑ v : Fin 12, (if v = e.1 ∧ u = e.2.1 then (e.2.2 : ℝ) else 0) * gap (b u) (b v)) =
          if u = e.2.1 then (e.2.2 : ℝ) * gap (b u) (b e.1) else 0 := by
      by_cases hu : u = e.2.1 <;> simp [hu, ite_mul, Finset.sum_ite_eq']
    simp_rw [ha, hd, Finset.sum_ite_eq']
    by_cases hb' : b e.1 = b e.2.1
    · simp [gap, hb']
    · have hb'' : b e.2.1 ≠ b e.1 := Ne.symm hb'
      simp [gap, hb', hb'', two_mul]
  have hs (E : List (Fin 12 × Fin 12 × ℕ)) :
      (∑ u : Fin 12, ∑ v : Fin 12, ((E.map fun e => edgeWeight e u v).sum : ℝ) *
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
  change (∑ u : Fin 12, ∑ v : Fin 12, (seedWeight u v : ℝ) * gap (b u) (b v)) =
    2 * (seedCost x z : ℝ) at hc
  linarith only [h.symm.trans hc]

private def witnessCompl (x : Fin 256) : Fin 256 := ⟨255 - x.val, by omega⟩

set_option maxHeartbeats 4000000 in
-- The kernel checks complement bits over all coalition masks.
private theorem coalition_witnessCompl (x : Fin 256) :
    coalition (witnessCompl x) = (coalition x)ᶜ := by
  have h : ∀ (y : Fin 256) (p : Fin 8),
      (witnessCompl y).val.testBit p.val = !(y.val.testBit p.val) := by decide +kernel
  ext p
  simp [h]

private def witnessJoin (x y : Fin 256) : Fin 256 :=
  ⟨x.val ||| y.val, Nat.or_lt_two_pow (n := 8) x.isLt y.isLt⟩

private theorem coalition_witnessJoin (x y : Fin 256) :
    coalition (witnessJoin x y) = coalition x ∪ coalition y := by
  ext p
  simp [witnessJoin]

private def witnessSingle (p : Fin 8) : Fin 256 :=
  ⟨2 ^ p.val, by
    change 2 ^ p.val < 2 ^ 8
    exact Nat.pow_lt_pow_right (by decide) p.isLt⟩

private theorem coalition_witnessSingle (p : Fin 8) :
    coalition (witnessSingle p) = {p} := by
  ext q
  simp [witnessSingle, Nat.testBit_two_pow, Fin.ext_iff, eq_comm]

set_option maxHeartbeats 4000000 in
-- The kernel checks every pair of distinct colors.
private theorem ray_pairAdd (p q : Fin 8) (h : p ≠ q) :
    ray {p} + ray {q} = ray ({p} ∪ {q}) := by
  have cert : ∀ p q : Fin 8, p ≠ q →
      rayNat (witnessSingle p) + rayNat (witnessSingle q) =
      rayNat (witnessJoin (witnessSingle p) (witnessSingle q)) := by decide +kernel
  rw [← coalition_witnessSingle p, ← coalition_witnessSingle q, ← coalition_witnessJoin]
  simp_rw [ray_coalition]
  exact_mod_cast cert p q h

private def liftCoord (k : Fin 128) : Fin 256 := ⟨k.val, by omega⟩

private def representative (x : Fin 256) : Fin 128 :=
  ⟨min x.val (255 - x.val), by omega⟩

private theorem lift_representative_choice (x : Fin 256) :
    liftCoord (representative x) = x ∨ liftCoord (representative x) = witnessCompl x := by
  by_cases h : x.val ≤ 255 - x.val
  · left
    exact Fin.ext (Nat.min_eq_left h)
  · right
    exact Fin.ext (Nat.min_eq_right (by omega))

set_option maxHeartbeats 4000000 in
-- The kernel checks complement symmetry on all masks.
private theorem rayNat_representative : ∀ x : Fin 256,
    rayNat (liftCoord (representative x)) = rayNat x := by decide +kernel

set_option maxHeartbeats 4000000 in
-- The kernel checks 128 cut minima over 16 candidates each.
private theorem ray_graph_entropy_representative (k : Fin 128) :
    entropy rayGraph (coalition (liftCoord k)) = (rayNat (liftCoord k) : ℝ) := by
  have checked : ∀ k : Fin 128,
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

theorem ray_graph_entropy (X : Finset (Fin 8)) : entropy rayGraph X = ray X := by
  obtain ⟨x, rfl⟩ := coalition_surjective X
  rw [ray_coalition]
  have h := ray_graph_entropy_representative (representative x)
  rw [rayNat_representative] at h
  rcases lift_representative_choice x with hx | hx
  · simpa only [hx] using h
  · simpa only [hx, coalition_witnessCompl, entropy_compl] using h

private def witnessActive : Array (Fin 256 × Fin 256) :=
  #[(1, 2),
    (1, 4),
    (2, 4),
    (2, 5),
    (1, 16),
    (2, 16),
    (2, 17),
    (4, 16),
    (4, 17),
    (4, 18),
    (16, 232),
    (1, 32),
    (2, 32),
    (2, 33),
    (4, 32),
    (4, 33),
    (4, 34),
    (4, 35),
    (16, 32),
    (16, 33),
    (16, 34),
    (16, 35),
    (16, 36),
    (16, 37),
    (16, 38),
    (16, 200),
    (1, 128),
    (2, 128),
    (2, 129),
    (4, 128),
    (4, 129),
    (4, 130),
    (4, 131),
    (16, 104),
    (16, 128),
    (16, 129),
    (16, 130),
    (16, 131),
    (16, 132),
    (16, 133),
    (16, 134),
    (32, 128),
    (32, 129),
    (32, 130),
    (32, 131),
    (32, 132),
    (32, 133),
    (32, 134),
    (32, 144),
    (32, 145),
    (32, 146),
    (32, 147),
    (32, 148),
    (72, 128),
    (73, 128),
    (74, 128),
    (88, 128),
    (1, 8),
    (2, 8),
    (2, 9),
    (4, 8),
    (4, 9),
    (4, 10),
    (8, 16),
    (8, 17),
    (8, 18),
    (8, 19),
    (8, 32),
    (8, 33),
    (8, 34),
    (8, 35),
    (8, 48),
    (8, 49),
    (8, 50),
    (8, 64),
    (8, 65),
    (8, 66),
    (8, 67),
    (8, 68),
    (8, 80),
    (8, 81),
    (8, 82),
    (8, 128),
    (8, 129),
    (8, 130),
    (8, 131),
    (8, 132),
    (8, 133),
    (8, 134),
    (8, 144),
    (8, 145),
    (8, 146),
    (8, 147),
    (8, 160),
    (8, 161),
    (8, 162),
    (8, 176),
    (8, 192),
    (8, 193),
    (8, 194),
    (8, 195),
    (8, 208),
    (16, 67),
    (16, 68),
    (16, 69),
    (16, 70),
    (16, 97),
    (16, 98),
    (16, 99),
    (16, 193),
    (16, 194),
    (16, 195),
    (16, 196),
    (16, 225),
    (16, 226),
    (16, 227),
    (17, 96),
    (17, 224),
    (32, 80),
    (1, 240),
    (1, 64),
    (1, 66),
    (1, 68),
    (1, 112),
    (2, 64),
    (4, 64)]

private def witnessRow (i : Fin 126) : Fin 256 × Fin 256 :=
  witnessActive[i.val]'(show i.val < witnessActive.size from i.isLt)

set_option maxHeartbeats 4000000 in
-- The kernel checks all 126 tight cuts.
private theorem witness_active_tight : ∀ i : Fin 126,
    (witnessRow i).1.val &&& (witnessRow i).2.val = 0 ∧
    rayNat (witnessRow i).1 + rayNat (witnessRow i).2 =
      rayNat (witnessJoin (witnessRow i).1 (witnessRow i).2) := by decide +kernel


private theorem witness_disjoint {a b : Fin 256} (hd : a.val &&& b.val = 0) :
    Disjoint (coalition a) (coalition b) := by
  refine Finset.disjoint_left.mpr (fun p ha hb => ?_)
  have h := congrArg (fun n : ℕ => n.testBit p.val) hd
  simp [(mem_coalition a p).mp ha, (mem_coalition b p).mp hb] at h


private def basisRoot (i : Fin 7) : Fin 128 := #[1, 2, 4, 16, 32, 127, 8][i.val]!

private def basisCoef (k : Fin 128) (i : Fin 7) : ℤ :=
  (Int.ofNat ((0x964924b2496592592c92d964b24b2596592d92c96db64925b2496d92596c92db64b25b2596d92d8de96d965924b2c96596592cb2d965b24b2d96596d92c76db65925b2c96d96596cb2db63b25b1d96d8ed96c76b96c924b64965b2592d92d96cb24b65965b2d91d96db6c925b6496db258edd2d76eb23b6595db2d8dd96d96d924b6c965b6592db2d96db2476d963b6d91d76db6d925b5c96dae58edb2d76db2376d95bb6d8dd76d72bb6b96db1cb6cae5b64b2b96d96cb2cb64b65b2492bb6c96db24b6cb25b6492d96c96cb24b64b25b2472cb6b975b1cbacae5d64b2c96d964b2cb24b6592492cb6c965b24b2cb2596492c96c964b24b24b25924b23b5d91db2c8ecb64764b2596d92cb2c964b64b24923b6c92db2496cb24b6492596c92cb24964b24b24b24b5d925b2c92cb64964b2496d924b2c924b64924924b6c925b2492cb2496492496c924b24924b24924 >>> (3 * (7 * k.val + i.val))) % 8)) - 4

private def basisRank (k : Fin 128) : ℕ :=
  (0x6ce1d3c7d021a752ad6af62cf746912a64ea14a2b56ee5ddbb35f554ad62d5cbd839bd7f068cf4a8d062c99b46ae1bb6c3ab4cf9d3664bc58f265e32a4c83464c172c54a13cdbb7f08f1a2c4244480f1c34600edcb9f4870a0c016284880e18280f0fdf3d78edd00080c1000200000 >>> (7 * k.val)) % 128

private def basisRow (k : Fin 128) : Fin 126 := Fin.ofNat 126 (basisRank k - 1)

private def foldedA (i : Fin 126) : Fin 128 := representative (witnessRow i).1

private def foldedB (i : Fin 126) : Fin 128 := representative (witnessRow i).2

private def foldedU (i : Fin 126) : Fin 128 :=
  representative (witnessJoin (witnessRow i).1 (witnessRow i).2)

private theorem basis_zero_cert : ∀ i : Fin 7, basisCoef 0 i = 0 := by decide +kernel

private theorem basis_root_cert : ∀ i j : Fin 7,
    basisCoef (basisRoot i) j = (if i = j then 1 else 0) := by decide +kernel

private def basisStepChecked (k : Fin 128) : Prop :=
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
    ∀ k : Fin 128, basisStepChecked k := by
  unfold basisStepChecked
  decide +kernel

set_option maxHeartbeats 4000000 in
-- The kernel checks the coefficient identity for all 128 coordinates.
private theorem basis_norm_cert : ∀ k : Fin 128,
    (∑ i : Fin 7, basisCoef k i * (rayNat (liftCoord (basisRoot i)) : ℤ)) =
      (rayNat (liftCoord k) : ℤ) := by decide +kernel

private def basisResidual (i : Fin 126) (j : Fin 7) : ℤ :=
  basisCoef (foldedA i) j + basisCoef (foldedB i) j - basisCoef (foldedU i) j

set_option maxHeartbeats 4000000 in
-- This proof eliminates the coordinates and solves the six remaining equations.
/-- One hundred and twenty-six tight subadditivity equations determine the pure vector.
The first 120 equations express the remaining coordinates in terms of seven basis values.
Six residual equations determine those values from the first one. -/
private theorem tight_coordinates
    (f : Finset (Fin 8) → ℝ) (hzero : f ∅ = 0)
    (hpure : ∀ X, f Xᶜ = f X)
    (htight : ∀ a b : Fin 256,
      Disjoint (coalition a) (coalition b) →
      rayNat a + rayNat b = rayNat (witnessJoin a b) →
      f (coalition a) + f (coalition b) = f (coalition (witnessJoin a b))) :
    ∀ X, f X = (f (coalition 1) / 1) * ray X := by
  let c (k : Fin 128) := f (coalition (liftCoord k))
  have hfold (x : Fin 256) : c (representative x) = f (coalition x) := by
    rcases lift_representative_choice x with h | h
    · simp [c, h]
    · simp [c, h, coalition_witnessCompl, hpure]
  have tight (i : Fin 126) :
      let a := (witnessRow i).1
      let b := (witnessRow i).2
      c (representative a) + c (representative b) = c (representative (witnessJoin a b)) := by
    simpa only [hfold] using htight (witnessRow i).1 (witnessRow i).2
      (witness_disjoint (witness_active_tight i).1) (witness_active_tight i).2
  -- The 120 successive equations express new coordinates in terms of the seven basis coordinates.
  let val (k : Fin 128) : ℝ := ∑ j : Fin 7, (basisCoef k j : ℝ) * c (basisRoot j)
  have hbaseAt : ∀ n, ∀ k : Fin 128, basisRank k = n → c k = val k := by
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
        have lower (x : Fin 128) (h : basisRank x < basisRank k) : c x = val x :=
          ih _ (hk ▸ h) x rfl
        rcases hstep with ⟨e, hb, hu⟩ | ⟨e, ha, hu⟩ | ⟨e, ha, hb⟩
        · rw [e]
          linarith only [ht, hv, lower b hb, lower u hu]
        · rw [e]
          linarith only [ht, hv, lower a ha, lower u hu]
        · rw [e]
          linarith only [ht, hv, lower a ha, lower b hb]
  have hbase (k : Fin 128) : c k = val k := hbaseAt _ k rfl
  have hr (i : Fin 126) :
      ∑ j : Fin 7, (basisResidual i j : ℝ) * c (basisRoot j) = 0 := by
    have he : c (foldedA i) + c (foldedB i) = c (foldedU i) := tight i
    simp only [hbase] at he
    simp only [basisResidual, Int.cast_sub, Int.cast_add, sub_mul, add_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    exact sub_eq_zero.mpr he
  have u0 := hr 120
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at u0
  change (((2 : ℤ) : ℝ) * c 1 + (((0 : ℤ) : ℝ) * c 2 + (((0 : ℤ) : ℝ) * c 4 + (((-2 : ℤ) : ℝ) * c 16 + (((0 : ℤ) : ℝ) * c 32 + (((0 : ℤ) : ℝ) * c 127 + (((0 : ℤ) : ℝ) * c 8 + 0))))))) = 0 at u0
  norm_num at u0
  have e16 : c 16 = (1 : ℝ) * (c 1 / 1) := by
    linarith only [u0]
  have u1 := hr 121
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at u1
  change (((2 : ℤ) : ℝ) * c 1 + (((0 : ℤ) : ℝ) * c 2 + (((0 : ℤ) : ℝ) * c 4 + (((0 : ℤ) : ℝ) * c 16 + (((0 : ℤ) : ℝ) * c 32 + (((-2 : ℤ) : ℝ) * c 127 + (((0 : ℤ) : ℝ) * c 8 + 0))))))) = 0 at u1
  norm_num at u1
  have e127 : c 127 = (1 : ℝ) * (c 1 / 1) := by
    linarith only [u1]
  have u2 := hr 122
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at u2
  change (((2 : ℤ) : ℝ) * c 1 + (((0 : ℤ) : ℝ) * c 2 + (((0 : ℤ) : ℝ) * c 4 + (((2 : ℤ) : ℝ) * c 16 + (((0 : ℤ) : ℝ) * c 32 + (((0 : ℤ) : ℝ) * c 127 + (((-2 : ℤ) : ℝ) * c 8 + 0))))))) = 0 at u2
  norm_num at u2
  have e8 : c 8 = (2 : ℝ) * (c 1 / 1) := by
    linarith only [u2, e16]
  have u3 := hr 123
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at u3
  change (((2 : ℤ) : ℝ) * c 1 + (((0 : ℤ) : ℝ) * c 2 + (((0 : ℤ) : ℝ) * c 4 + (((0 : ℤ) : ℝ) * c 16 + (((2 : ℤ) : ℝ) * c 32 + (((-2 : ℤ) : ℝ) * c 127 + (((-2 : ℤ) : ℝ) * c 8 + 0))))))) = 0 at u3
  norm_num at u3
  have e32 : c 32 = (2 : ℝ) * (c 1 / 1) := by
    linarith only [u3, e127, e8]
  have u4 := hr 124
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at u4
  change (((0 : ℤ) : ℝ) * c 1 + (((2 : ℤ) : ℝ) * c 2 + (((0 : ℤ) : ℝ) * c 4 + (((-2 : ℤ) : ℝ) * c 16 + (((0 : ℤ) : ℝ) * c 32 + (((0 : ℤ) : ℝ) * c 127 + (((0 : ℤ) : ℝ) * c 8 + 0))))))) = 0 at u4
  norm_num at u4
  have e2 : c 2 = (1 : ℝ) * (c 1 / 1) := by
    linarith only [u4, e16]
  have u5 := hr 125
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at u5
  change (((0 : ℤ) : ℝ) * c 1 + (((0 : ℤ) : ℝ) * c 2 + (((2 : ℤ) : ℝ) * c 4 + (((-2 : ℤ) : ℝ) * c 16 + (((0 : ℤ) : ℝ) * c 32 + (((-2 : ℤ) : ℝ) * c 127 + (((0 : ℤ) : ℝ) * c 8 + 0))))))) = 0 at u5
  norm_num at u5
  have e4 : c 4 = (2 : ℝ) * (c 1 / 1) := by
    linarith only [u5, e16, e127]
  have hroot (i : Fin 7) : c (basisRoot i) =
      (rayNat (liftCoord (basisRoot i)) : ℝ) * (c 1 / 1) := by
    fin_cases i
    · change c 1 = ((1 : ℕ) : ℝ) * (c 1 / 1)
      norm_num
    · change c 2 = ((1 : ℕ) : ℝ) * (c 1 / 1)
      simpa only [Nat.cast_one] using e2
    · change c 4 = ((2 : ℕ) : ℝ) * (c 1 / 1)
      exact e4
    · change c 16 = ((1 : ℕ) : ℝ) * (c 1 / 1)
      simpa only [Nat.cast_one] using e16
    · change c 32 = ((2 : ℕ) : ℝ) * (c 1 / 1)
      exact e32
    · change c 127 = ((1 : ℕ) : ℝ) * (c 1 / 1)
      simpa only [Nat.cast_one] using e127
    · change c 8 = ((2 : ℕ) : ℝ) * (c 1 / 1)
      exact e8
  have hcoords (k : Fin 128) : c k = (rayNat (liftCoord k) : ℝ) * (c 1 / 1) := by
    calc
      c k = val k := hbase k
      _ = (↑(∑ j : Fin 7, basisCoef k j * (rayNat (liftCoord (basisRoot j)) : ℤ)) : ℝ) * (c 1 / 1) := by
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
private structure SatisfiesSAC (S : Finset (Fin 8) → ℝ) : Prop where
  nonneg : ∀ X, 0 ≤ S X
  empty : S ∅ = 0
  pure : ∀ X, S Xᶜ = S X
  subadd : ∀ X Y, Disjoint X Y → S (X ∪ Y) ≤ S X + S Y

private theorem entropy_satisfiesSAC (G : GraphModel 7) : SatisfiesSAC (entropy G) :=
  ⟨entropy_nonneg, entropy_empty, entropy_compl, fun X Y _ => entropy_subadd X Y⟩

private theorem ray_SAC_decomposition (S₁ S₂ : Finset (Fin 8) → ℝ)
    (h₁ : SatisfiesSAC S₁) (h₂ : SatisfiesSAC S₂)
    (hsum : ∀ X, ray X = S₁ X + S₂ X) :
    ∃ c₁ ≥ 0, ∃ c₂ ≥ 0, (∀ X, S₁ X = c₁ * ray X) ∧ (∀ X, S₂ X = c₂ * ray X) := by
  have tight (a b : Fin 256)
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
  exact ⟨S₁ (coalition 1) / 1, div_nonneg (h₁.nonneg _) (by norm_num),
    S₂ (coalition 1) / 1, div_nonneg (h₂.nonneg _) (by norm_num),
    tight_coordinates S₁ h₁.empty h₁.pure fun a b hd h => (tight a b hd h).1,
    tight_coordinates S₂ h₂.empty h₂.pure fun a b hd h => (tight a b hd h).2⟩

theorem ray_extreme : IsExtremeRayHEC 7 ray := by
  refine ⟨⟨rayGraph, ray_graph_entropy⟩, ?_⟩
  intro S₁ S₂ h₁ h₂ hsum
  obtain ⟨G₁, hG₁⟩ := h₁
  obtain ⟨G₂, hG₂⟩ := h₂
  have h₁' : entropy G₁ = S₁ := funext hG₁
  have h₂' : entropy G₂ = S₂ := funext hG₂
  exact ray_SAC_decomposition _ _
    (h₁' ▸ entropy_satisfiesSAC G₁) (h₂' ▸ entropy_satisfiesSAC G₂) hsum

end RayWitness

end D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation.SevenParty
