/- GID: D5/S3/Combinatorics/Graph/ZeroForcing/MojallalBoundedDegreeGap
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/ZeroForcing/MojallalBoundedDegreeGap
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Connected graphs of degree at most fifteen with equal forcing numbers have an unbounded forcing-packing gap. -/

import D5.S3.Combinatorics.Graph.Forts.ApexConnections
import D5.S3.Combinatorics.Graph.Forts.DisjointCopyParameters
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Colex
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Init.Data.Nat.Power2.Bitwise

/-! A connected degree-bounded family for Mojallal, arXiv:2612.08785v1, Question 6.2. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.ZeroForcing.MojallalBoundedDegreeGap

open D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThree (zeroForcingNumber)
open D5.S3.Combinatorics.Graph.Forts
open D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThreeFinite (IsFort finiteNeighbors)
open MojallalQuestion61 (FeasibleWeight fractionalZeroForcing)
open scoped BigOperators

private def edges : Finset (Fin 11 × Fin 11) :=
  {(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 5), (5, 2),
    (1, 6), (6, 7), (7, 8), (8, 2), (0, 9), (1, 10)}

/-- Mojallal's graph from §4.1 and Figure 2, with vertices ordered
as a, b, c, x₁, x₂, x₃, y₁, y₂, y₃, α, β. -/
private def seed : SimpleGraph (Fin 11) where
  Adj x y := x ≠ y ∧ ((x, y) ∈ edges ∨ (y, x) ∈ edges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance : DecidableRel seed.Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ ((x, y) ∈ edges ∨ (y, x) ∈ edges)))

/-- Bit positions are numbered by the vertices of the seed graph. -/
private def decode (m : Nat) : Finset (Fin 11) :=
  Finset.univ.filter fun v => m.testBit v.val

private theorem mem_decode {m : Nat} {v : Fin 11} :
    v ∈ decode m ↔ m.testBit v.val = true := by
  simp [decode]

private theorem decode_and (m n : Nat) : decode (m &&& n) = decode m ∩ decode n := by
  ext v
  simp only [mem_decode, Nat.testBit_and, Bool.and_eq_true, Finset.mem_inter]

private theorem decode_zero : decode 0 = ∅ := by
  ext v
  simp [mem_decode]

private theorem decode_inj {m n : Nat} (hm : m < 2048) (hn : n < 2048)
    (h : decode m = decode n) : m = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 11
  · exact Bool.eq_iff_iff.mpr ((mem_decode (v := ⟨i, hi⟩)).symm.trans
      ((Finset.ext_iff.mp h ⟨i, hi⟩).trans mem_decode))
  · have hp : 2048 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : 11 ≤ i)
    rw [Nat.testBit_eq_false_of_lt (hm.trans_le hp), Nat.testBit_eq_false_of_lt (hn.trans_le hp)]

private theorem decode_nonempty {m : Nat} (hm : m < 2048) : (decode m).Nonempty ↔ m ≠ 0 := by
  rw [Finset.nonempty_iff_ne_empty, ← decode_zero]
  exact not_congr ⟨decode_inj hm (by decide), congrArg decode⟩

private def encode (F : Finset (Fin 11)) : Nat :=
  ∑ i ∈ F.image Fin.val, 2 ^ i

private theorem decode_encode (F : Finset (Fin 11)) : decode (encode F) = F := by
  ext v
  rw [mem_decode, ← Nat.mem_bitIndices, ← List.mem_toFinset, encode,
    Finset.toFinset_bitIndices_sum_two_pow, Finset.mem_image]
  exact ⟨fun ⟨w, hw, he⟩ => (Fin.ext he) ▸ hw, fun hv => ⟨v, hv, rfl⟩⟩

private theorem encode_lt (F : Finset (Fin 11)) : encode F < 2048 := by
  have hs : F.image Fin.val ⊆ Finset.range 11 := by
    intro i hi
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr v.isLt
  exact (Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => Nat.zero_le (2 ^ i))).trans_lt
    (by decide : (∑ i ∈ Finset.range 11, 2 ^ i) < 2048)

private theorem decode_pow (i : Fin 11) : decode (2 ^ i.val) = {i} := by
  ext v
  simp [mem_decode, Nat.testBit_two_pow, Fin.ext_iff, eq_comm]

private theorem card_decode_eq_one {m : Nat} (hm : m < 2048) :
    (decode m).card = 1 ↔ m.isPowerOfTwo := by
  rw [Finset.card_eq_one, Nat.isPowerOfTwo]
  constructor
  · rintro ⟨v, hv⟩
    have hlt : 2 ^ v.val < 2048 := Nat.pow_lt_pow_right (by decide) v.isLt
    exact ⟨v.val, decode_inj hm hlt (hv.trans (decode_pow v).symm)⟩
  · rintro ⟨i, rfl⟩
    have hi : i < 11 := by
      by_contra! h
      exact (Nat.not_le_of_lt hm) (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) h)
    exact ⟨⟨i, hi⟩, decode_pow ⟨i, hi⟩⟩

private def neighborMask : Fin 11 → Nat :=
  ![526, 1093, 291, 17, 40, 20, 130, 320, 132, 1, 2]

private def isFortMask (m : Nat) : Bool :=
  (m != 0) && (List.finRange 11).all fun v =>
    m.testBit v.val || decide (¬ (m &&& neighborMask v).isPowerOfTwo)

private theorem isFortMask_spec
    (hneighbors : ∀ v, decode (neighborMask v) = finiteNeighbors seed v)
    {m : Nat} (hm : m < 2048) :
    isFortMask m = true ↔ IsFort seed (decode m) := by
  rw [isFortMask, Bool.and_eq_true, bne_iff_ne, List.all_eq_true, IsFort]
  refine and_congr (decode_nonempty hm).symm ?_
  have hv (v : Fin 11) :
      (m.testBit v.val || decide (¬ (m &&& neighborMask v).isPowerOfTwo)) = true ↔
        (v ∉ decode m → (finiteNeighbors seed v ∩ decode m).card ≠ 1) := by
    have hlt := Nat.and_le_left (n := m) (m := neighborMask v) |>.trans_lt hm
    rw [Bool.or_eq_true, decide_eq_true_eq, ← mem_decode, ← card_decode_eq_one hlt,
      decode_and, hneighbors, Finset.inter_comm]
    exact or_iff_not_imp_left
  simp only [List.mem_finRange, true_implies, hv]

/-- Masks used to certify intersection and transversality in the seed. -/
private def fortMasks : List Nat :=
  [220, 236, 348, 364, 725, 853, 873, 881, 1182, 1198, 1386, 1450, 1577, 1585,
    1687, 1858, 1896, 1922]

private def blockCovered (block : Fin 32) : Bool :=
  (List.range 64).all fun offset =>
    let mask := 64 * block.val + offset
    !isFortMask mask || fortMasks.any (fun basis => (basis &&& mask) == basis)

private def basisRowOK (m : Nat) : Bool :=
  decide (m < 2048) && isFortMask m && (m &&& 520 != 0) &&
    fortMasks.all (fun n => m &&& n != 0)

private def fa : Finset (Fin 11) := {0, 9, 10, 4, 5}
private def fb : Finset (Fin 11) := {1, 9, 10, 7, 8}
private def f0 : Finset (Fin 11) := {2, 3, 6, 4, 7}
private def f1 : Finset (Fin 11) := {2, 3, 6, 5, 8}

private def transversal : Finset (Fin 11) := {9, 3}

abbrev Vertex (k : ℕ) := ApexConnections.Vertex (Fin k) (Fin 11)

/-- The path on the connector indices. -/
def connectorPath (k : ℕ) : SimpleGraph (Fin k) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h => h.elim Or.inr Or.inl⟩
  loopless := ⟨fun i h => by
    change i.val + 1 = i.val ∨ i.val + 1 = i.val at h
    omega⟩

instance (k : ℕ) : DecidableRel (connectorPath k).Adj :=
  fun i j => inferInstanceAs (Decidable (i.val + 1 = j.val ∨ j.val + 1 = i.val))

def graph (k : ℕ) : SimpleGraph (Vertex k) :=
  ApexConnections.graph (connectorPath k) seed

instance (k : ℕ) : DecidableRel (graph k).Adj :=
  inferInstanceAs (DecidableRel (ApexConnections.graph (connectorPath k) seed).Adj)

set_option maxRecDepth 4096 in
/-- The three values are obtained by lifting the seed values of Corollary 4.6
through the apex gadgets and the connector path. -/
theorem graph_values (k : ℕ) :
    fortPackingNumber (graph k) = 2 * k ∧
      fractionalZeroForcing (graph k) = (3 * k : ℝ) ∧
      zeroForcingNumber (graph k) = 3 * k := by
  -- Verify the finite seed premises used to compute the family values.
  have seed_no_isolates : ∀ v : Fin 11, ∃ u, seed.Adj v u := by
    decide +kernel
  have hneighbors : ∀ v, decode (neighborMask v) = finiteNeighbors seed v := by
    decide +kernel
  have blockCovered_true (block : Fin 32) : blockCovered block = true := by
    fin_cases block <;> decide +kernel
  have fortBasis_complete {F : Finset (Fin 11)} (hF : IsFort seed F) :
      ∃ m ∈ fortMasks, decode m ⊆ F := by
    let mask := encode F
    let block : Fin 32 := ⟨mask / 64, by have := encode_lt F; dsimp [mask]; omega⟩
    have hfort : isFortMask mask = true := (isFortMask_spec hneighbors (encode_lt F)).mpr
      (by simpa only [mask, decode_encode] using hF)
    have hcovered := blockCovered_true block
    rw [blockCovered, List.all_eq_true] at hcovered
    have h := hcovered (mask % 64) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    have hmask : 64 * block.val + mask % 64 = mask := Nat.div_add_mod mask 64
    simp only [hmask, hfort, Bool.not_true, Bool.false_or, List.any_eq_true,
      beq_iff_eq] at h
    obtain ⟨m, hm, hsub⟩ := h
    refine ⟨m, hm, ?_⟩
    rw [← Finset.inter_eq_left, ← decode_encode F, ← decode_and, hsub]
  have basis_checked : fortMasks.all basisRowOK = true := by
    decide +kernel
  have basis_row {m : Nat} (hm : m ∈ fortMasks) :
      IsFort seed (decode m) ∧
        (decode m ∩ decode 520).Nonempty ∧
        ∀ n ∈ fortMasks, (decode m ∩ decode n).Nonempty := by
    have h := List.all_eq_true.mp basis_checked m hm
    simp only [basisRowOK, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
      List.all_eq_true] at h
    obtain ⟨⟨⟨hlt, hfort⟩, hhit⟩, hpairs⟩ := h
    have hinter (n : Nat) (hn : m &&& n ≠ 0) : (decode m ∩ decode n).Nonempty := by
      rw [← decode_and]
      exact (decode_nonempty (Nat.and_le_left.trans_lt hlt)).mpr hn
    exact ⟨(isFortMask_spec hneighbors hlt).mp hfort, hinter 520 hhit,
      fun n hn => hinter n (hpairs n hn)⟩
  have forts_intersect {F T : Finset (Fin 11)} (hF : IsFort seed F) (hT : IsFort seed T) :
      (F ∩ T).Nonempty := by
    obtain ⟨m, hm, hmF⟩ := fortBasis_complete hF
    obtain ⟨n, hn, hnT⟩ := fortBasis_complete hT
    obtain ⟨x, hx⟩ := (basis_row hm).2.2 n hn
    exact ⟨x, Finset.mem_inter.mpr ⟨hmF (Finset.mem_inter.mp hx).1,
      hnT (Finset.mem_inter.mp hx).2⟩⟩
  have htransversal : decode 520 = transversal := by decide +kernel
  have transversal_card : transversal.card = 2 := by decide
  have transversal_hits : IsFortTransversal seed transversal := by
    intro F hF
    obtain ⟨m, hm, hmF⟩ := fortBasis_complete hF
    obtain ⟨x, hx⟩ := (basis_row hm).2.1
    rw [htransversal] at hx
    exact ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2, hmF (Finset.mem_inter.mp hx).1⟩⟩
  have fa_isFort : IsFort seed fa := by
    have hdecode : decode 1585 = fa := by decide +kernel
    rw [← hdecode]
    exact (basis_row (m := 1585) (by decide)).1
  have fb_isFort : IsFort seed fb := by
    have hdecode : decode 1922 = fb := by decide +kernel
    rw [← hdecode]
    exact (basis_row (m := 1922) (by decide)).1
  have f0_isFort : IsFort seed f0 := by
    have hdecode : decode 220 = f0 := by decide +kernel
    rw [← hdecode]
    exact (basis_row (m := 220) (by decide)).1
  have f1_isFort : IsFort seed f1 := by
    have hdecode : decode 364 = f1 := by decide +kernel
    rw [← hdecode]
    exact (basis_row (m := 364) (by decide)).1
  have cover_cost_ge_two (w : Fin 11 → ℝ) (hw : FeasibleWeight seed w) :
      2 ≤ ∑ v, w v := by
    have ha := hw.2 fa fa_isFort
    have hb := hw.2 fb fb_isFort
    have hc := hw.2 f0 f0_isFort
    have hd := hw.2 f1 f1_isFort
    have h0 := hw.1 0
    have h1 := hw.1 1
    simp (disch := decide) only [fa, fb, f0, f1, Finset.sum_insert, Finset.sum_singleton]
      at ha hb hc hd
    have hcost : (∑ v, w v) =
        w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 := by
      simp only [Fin.sum_univ_succ, Fintype.sum_empty, add_zero, add_assoc]
      rfl
    rw [hcost]
    linarith only [ha, hb, hc, hd, h0, h1]
  have seed_values :
      fortPackingNumber seed = 1 ∧
      fractionalZeroForcing seed = 2 ∧ zeroForcingNumber seed = 2 := by
    have hz := zeroForcingNumber_le_transversal_card seed transversal_hits
    rw [transversal_card] at hz
    have hfrac := le_fractionalZeroForcingNumber seed cover_cost_ge_two
    have hgap := fractionalZeroForcingNumber_le_zeroForcingNumber seed
    have hzlower : 2 ≤ zeroForcingNumber seed := by
      exact_mod_cast (hfrac.trans hgap)
    refine ⟨le_antisymm (fortPackingNumber_le seed ?_) ?_,
      le_antisymm (hgap.trans (by exact_mod_cast hz)) hfrac, le_antisymm hz hzlower⟩
    · intro P hP
      apply Finset.card_le_one.mpr
      intro F hF T hT
      by_contra hne
      obtain ⟨v, hv⟩ := forts_intersect (hP.1 F hF) (hP.1 T hT)
      exact Finset.disjoint_left.mp (hP.2 hF hT hne)
        (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2
    · have hP : IsFortPacking seed ({Finset.univ} : Finset (Finset (Fin 11))) := by
        constructor
        · intro F hF
          rw [Finset.mem_singleton.mp hF]
          exact univ_isFort seed
        · simp
      simpa using packing_card_le_fortPackingNumber seed hP
  let G := ApexTwoLeaves.graph seed
  let H := DisjointCopies.graph (Fin k) G
  have hp : fortPackingNumber G = 2 := by
    change fortPackingNumber (ApexTwoLeaves.graph seed) = _
    rw [ApexTwoLeaves.fortPackingNumber_graph seed seed_no_isolates,
      seed_values.1]
  have hf : fractionalZeroForcing G = 3 := by
    change fractionalZeroForcing (ApexTwoLeaves.graph seed) = _
    rw [ApexTwoLeaves.fractionalZeroForcingNumber_graph seed seed_no_isolates,
      seed_values.2.1]
    norm_num
  have hz : zeroForcingNumber G = 3 := by
    change zeroForcingNumber (ApexTwoLeaves.graph seed) = _
    rw [ApexTwoLeaves.zeroForcingNumber_graph seed seed_no_isolates,
      seed_values.2.2]
  have he : fractionalZeroForcing G = (zeroForcingNumber G : ℝ) := by
    rw [hf, hz]
    norm_num
  have hpack := DisjointCopies.fortPackingNumber_graph (ι := Fin k) G
  obtain ⟨hfrac, hzero⟩ := DisjointCopies.integral_forcingNumbers_graph (ι := Fin k) G he
  have hmin (F : Finset (Vertex k)) : IsMinimalFort (graph k) F ↔ IsMinimalFort H F :=
    ApexConnections.isMinimalFort_iff_disjointCopies (connectorPath k) seed F
  obtain ⟨hP, hF, hZ⟩ := parameters_eq_of_minimalForts (graph k) H hmin
  refine ⟨hP.trans ?_, hF.trans ?_, hZ.trans ?_⟩
  · change fortPackingNumber (DisjointCopies.graph (Fin k) G) = _
    rw [hpack, hp, Fintype.card_fin, Nat.mul_comm]
  · change fractionalZeroForcing (DisjointCopies.graph (Fin k) G) = _
    rw [hfrac, hf, Fintype.card_fin, mul_comm]
  · change zeroForcingNumber (DisjointCopies.graph (Fin k) G) = _
    rw [hzero, hz, Fintype.card_fin, Nat.mul_comm]

theorem graph_connected (k : ℕ) (hk : 0 < k) : (graph k).Connected := by
  let root : Fin k := ⟨0, hk⟩
  have pathReach (n : ℕ) : ∀ hn : n < k,
      (graph k).Reachable (root, none) (⟨n, hn⟩, none) := by
    induction n with
    | zero =>
      intro hn
      exact .refl _
    | succ n ih =>
      intro hn
      have hn' : n < k := by omega
      have edge : (graph k).Adj (⟨n, hn'⟩, none) (⟨n + 1, hn⟩, none) :=
        (ApexConnections.adj_iff (connectorPath k) seed _ _).mpr
          (Or.inr ⟨rfl, rfl, Or.inl rfl⟩)
      exact (ih hn').trans edge.reachable
  have reach (x : Vertex k) : (graph k).Reachable (root, none) x := by
    rcases x with ⟨i, v⟩
    have hi := pathReach i.val i.isLt
    cases v with
    | none => exact hi
    | some v =>
      have edge : (graph k).Adj (i, none) (i, some v) :=
        (ApexConnections.adj_iff (connectorPath k) seed _ _).mpr
          (Or.inl ⟨show (ApexTwoLeaves.graph seed).Adj none (some v) from trivial, rfl⟩)
      exact hi.trans edge.reachable
  apply (SimpleGraph.connected_iff_exists_forall_reachable (graph k)).mpr
  exact ⟨(root, none), reach⟩

private def apexEmbedding (k : ℕ) : Fin k ↪ Vertex k :=
  ⟨fun i => (i, none), fun _ _ h => congrArg Prod.fst h⟩

private theorem path_neighbor_card_le (k : ℕ) (i : Fin k) :
    ((Finset.univ : Finset (Fin k)).filter ((connectorPath k).Adj i)).card ≤ 2 := by
  let S := (Finset.univ : Finset (Fin k)).filter ((connectorPath k).Adj i)
  let side (j : {j // j ∈ S}) : Bool := decide (i.val + 1 = j.val.val)
  have hinj : Function.Injective side := by
    intro j t he
    have hj : i.val + 1 = j.val.val ∨ j.val.val + 1 = i.val :=
      (Finset.mem_filter.mp j.property).2
    have ht : i.val + 1 = t.val.val ∨ t.val.val + 1 = i.val :=
      (Finset.mem_filter.mp t.property).2
    change decide (i.val + 1 = j.val.val) = decide (i.val + 1 = t.val.val) at he
    apply Subtype.ext
    apply Fin.ext
    by_cases hj' : i.val + 1 = j.val.val <;> by_cases ht' : i.val + 1 = t.val.val
    · omega
    · simpa [hj'] using he
    · have he' : t.val.val = j.val.val := by simpa [ht'] using he
      exact he'.symm
    · omega
  simpa only [Fintype.card_coe, Fintype.card_bool] using
    Fintype.card_le_of_injective side hinj

/-- There are at most thirteen vertices distinct from x in its gadget and at
most two neighbouring apices in the connector path. -/
theorem graph_degree_le (k : ℕ) (x : Vertex k) : (graph k).degree x ≤ 15 := by
  classical
  let localSet : Finset (Vertex k) :=
    (Finset.univ.erase x.2).map (DisjointCopies.vertex x.1)
  let crossSet : Finset (Vertex k) :=
    ((Finset.univ : Finset (Fin k)).filter ((connectorPath k).Adj x.1)).map
      (apexEmbedding k)
  have hlocal : localSet.card = 13 := by
    dsimp only [localSet]
    rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ x.2), Finset.card_univ]
    simp [ApexTwoLeaves.Vertex, Fintype.card_sum]
  have hcross : crossSet.card ≤ 2 := by
    simpa [crossSet] using path_neighbor_card_le k x.1
  have hsub : (graph k).neighborFinset x ⊆ localSet ∪ crossSet := by
    intro y hy
    have hadj : (graph k).Adj x y := ((graph k).mem_neighborFinset x y).mp hy
    rcases (ApexConnections.adj_iff (connectorPath k) seed x y).mp hadj with
      ⟨hxy, hij⟩ | ⟨_, hy', hpath⟩
    · apply Finset.mem_union.mpr
      left
      exact Finset.mem_map.mpr ⟨y.2, Finset.mem_erase.mpr
        ⟨((ApexTwoLeaves.graph seed).ne_of_adj hxy).symm, Finset.mem_univ _⟩,
          Prod.ext hij rfl⟩
    · apply Finset.mem_union.mpr
      right
      exact Finset.mem_map.mpr ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpath⟩,
        Prod.ext rfl hy'.symm⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

/-- The bounded-degree strengthening of Question 6.2. -/
theorem unbounded_connected_degree_le_fifteen_zeroForcing_sub_fortPacking :
    ∀ B : ℝ, ∃ (V : Type) (f : Fintype V) (d : DecidableEq V)
      (G : SimpleGraph V) (a : DecidableRel G.Adj),
      letI : Fintype V := f
      letI : DecidableEq V := d
      letI : DecidableRel G.Adj := a
      G.Connected ∧ (∀ v, G.degree v ≤ 15) ∧
      @fractionalZeroForcing V f d G a = (zeroForcingNumber G : ℝ) ∧
      B < (zeroForcingNumber G : ℝ) - (@fortPackingNumber V f d G a : ℝ) := by
  intro B
  obtain ⟨n, hn⟩ := exists_nat_gt B
  let k := n + 1
  have hk : 0 < k := by dsimp [k]; omega
  obtain ⟨hp, hf, hz⟩ := graph_values k
  refine ⟨Vertex k, inferInstance, inferInstance, graph k, inferInstance,
    graph_connected k hk, graph_degree_le k, ?_, ?_⟩
  · rw [hf, hz, Nat.cast_mul]
    norm_num
  · rw [hp, hz]
    push_cast
    dsimp [k]
    push_cast
    linarith

end D5.S3.Combinatorics.Graph.ZeroForcing.MojallalBoundedDegreeGap
