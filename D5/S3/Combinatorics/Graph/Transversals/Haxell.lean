/- GID: D5/S3/Combinatorics/Graph/Transversals/Haxell
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Transversals/Haxell
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Local degree-sum bounds give an independent exact transversal. -/

/-
Source: google-deepmind/formal-papers, revision 658b2fbcb57f796710fef90180ea45e5f169d282,
PaperLib/Combinatorics/SimpleGraph/VertexStability/King.lean, lines 49-614.
https://github.com/google-deepmind/formal-papers/blob/658b2fbcb57f796710fef90180ea45e5f169d282/PaperLib/Combinatorics/SimpleGraph/VertexStability/King.lean
Released under the Apache License, Version 2.0; the complete license is retained at
 docs/reports/haxell-supplier/LICENSE.txt.
MODIFIED FILE: imports and module organization target the host Mathlib; the weaker
intersection theorem is private. The augmentation, cluster-growth and finite-weight
proof and the strongest exact-transversal statement are retained from the source.
Retire this port when this repository's pinned Mathlib supplies an equivalent
full-scope theorem, and replace callers with direct applications of that theorem.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs

/-! # Lopsided Haxell independent transversals

Local degree bounds and part sizes give an independent exact transversal, including
empty families and zero-degree parts.
-/

@[expose] public section

open scoped Finset
namespace SimpleGraph

section LopsidedHaxell

private def IsPartialTrans {V : Type*} [DecidableEq V] (H : SimpleGraph V) {ι : Type*}
    (P : ι → Finset V) (i₀ : ι) (T : Finset V) : Prop :=
  H.IsIndepSet (T : Set V) ∧ (∀ x ∈ T, ∃ i, i ≠ i₀ ∧ x ∈ P i) ∧
  T ∩ P i₀ = ∅ ∧ ∀ i, i ≠ i₀ → #(T ∩ P i) = 1

private def IsFullTrans {V : Type*} [DecidableEq V] (H : SimpleGraph V) {ι : Type*}
    (P : ι → Finset V) (I : Finset V) : Prop :=
  H.IsIndepSet (I : Set V) ∧ (∀ x ∈ I, ∃ i, x ∈ P i) ∧ ∀ i, #(I ∩ P i) = 1

private def lopsidedClusters {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset V) (i₀ : ι)
    (T : Finset V) : List V → Finset ι
  | [] => {i₀}
  | w :: ws =>
    lopsidedClusters H P i₀ T ws ∪ Finset.univ.filter (fun i ↦ ∃ x ∈ T ∩ P i, H.Adj w x)

private def lopsidedC {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset V) (i₀ : ι)
    (T : Finset V) (W : List V) (k : ℕ) : Finset ι :=
  lopsidedClusters H P i₀ T (W.take k).reverse

private lemma lopsidedC_succ {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset V) (i₀ : ι) (T : Finset V)
    (W : List V) {k : ℕ} (hk : k < W.length) :
    lopsidedC H P i₀ T W (k + 1) =
      lopsidedC H P i₀ T W k ∪ Finset.univ.filter (fun i ↦ ∃ x ∈ T ∩ P i, H.Adj W[k] x) := by
  simp only [lopsidedC, List.take_succ_eq_append_getElem hk, List.reverse_append,
    List.reverse_singleton, List.singleton_append, lopsidedClusters]

private lemma lopsidedC_mono {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset V) (i₀ : ι) (T : Finset V)
    (W : List V) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ W.length) :
    lopsidedC H P i₀ T W j ⊆ lopsidedC H P i₀ T W k := by
  induction k with
  | zero => exact (by omega : j = 0) ▸ Finset.Subset.refl _
  | succ k ih =>
    by_cases hjeq : j = k + 1
    · exact hjeq ▸ Finset.Subset.refl _
    · rw [lopsidedC_succ H P i₀ T W (by omega)]
      exact (ih (by omega) (by omega)).trans Finset.subset_union_left

private def IsFeasibleSeq {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset V) (i₀ : ι)
    (T : Finset V) (W : List V) : Prop :=
  W.Nodup ∧ (∀ a ∈ W, ∀ b ∈ W, ¬ H.Adj a b) ∧
  ∀ (k : ℕ) (hk : k < W.length),
    (∃ i ∈ lopsidedC H P i₀ T W k, W[k] ∈ P i) ∧
    (∀ i ∈ lopsidedC H P i₀ T W k, ∀ x ∈ T ∩ P i, ¬ H.Adj W[k] x) ∧
    (∃ i ∉ lopsidedC H P i₀ T W k, ∃ x ∈ T ∩ P i, H.Adj W[k] x)

private lemma lopsidedC_card_gt {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset V) (i₀ : ι)
    (T : Finset V) (W : List V) (hfeas : IsFeasibleSeq H P i₀ T W) :
    ∀ k ≤ W.length, k + 1 ≤ #(lopsidedC H P i₀ T W k) := by
  intro k hk; induction k with
  | zero => simp [lopsidedC, lopsidedClusters]
  | succ k ih =>
    have hlt : k < W.length := by omega
    rw [lopsidedC_succ H P i₀ T W hlt]
    obtain ⟨i, hi_nmem, x, hx, hadj⟩ := (hfeas.2.2 k hlt).2.2
    have hss : lopsidedC H P i₀ T W k ⊂ lopsidedC H P i₀ T W k ∪
        Finset.univ.filter (fun j ↦ ∃ y ∈ T ∩ P j, H.Adj W[k] y) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun heq ↦ hi_nmem <|
        heq ▸ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, hadj⟩)⟩
    have := Finset.card_lt_card hss; have := ih (by omega); omega

private def lopsidedDigit {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset V) (i₀ : ι)
    (T : Finset V) (W : List V) (k : ℕ) : ℕ :=
  if k < W.length then #(lopsidedC H P i₀ T W (k + 1)) else Fintype.card ι + 1

private def lopsidedWeight {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset V) (i₀ : ι)
    (T : Finset V) (W : List V) : ℕ :=
  ∑ k ∈ Finset.range (Fintype.card ι),
    lopsidedDigit H P i₀ T W k * (Fintype.card ι + 2) ^ (Fintype.card ι - 1 - k)

private lemma weight_lt_of_prefix_lt (m : ℕ) (f g : ℕ → ℕ) (j : ℕ)
    (hj : j < m) (hpre : ∀ k < j, f k = g k) (hgt : f j < g j)
    (hbound : ∀ k < m, f k ≤ m + 1) :
    ∑ k ∈ Finset.range m, f k * (m + 2) ^ (m - 1 - k) <
      ∑ k ∈ Finset.range m, g k * (m + 2) ^ (m - 1 - k) := by
  set B := m + 2; set L := m - 1 - j
  have hsplit : ∀ h : ℕ → ℕ, ∑ k ∈ Finset.range m, h k * B ^ (m - 1 - k) =
      (∑ k ∈ Finset.range j, h k * B ^ (m - 1 - k)) + h j * B ^ L +
      ∑ k ∈ Finset.Ico (j + 1) m, h k * B ^ (m - 1 - k) := fun h ↦ by
    rw [show Finset.range m = Finset.range (j + 1) ∪ Finset.Ico (j + 1) m by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega), Finset.sum_range_succ]
  rw [hsplit f, hsplit g, Finset.sum_congr rfl fun k hk ↦ by rw [hpre k (Finset.mem_range.mp hk)]]
  have htail : ∑ k ∈ Finset.Ico (j + 1) m, f k * B ^ (m - 1 - k) ≤
      ∑ t ∈ Finset.range L, (B - 1) * B ^ t :=
    (Finset.sum_le_sum fun k hk ↦ Nat.mul_le_mul_right _
      (by have := hbound k (Finset.mem_Ico.mp hk).2; omega)).trans_eq <|
      Finset.sum_bij (fun k _ ↦ m - 1 - k)
        (fun k hk ↦ by simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range]; omega)
        (fun _ h1 _ h2 _ ↦ by simp only [Finset.mem_Ico] at h1 h2; omega)
        (fun t ht ↦ by
          simp only [Finset.mem_range] at ht
          exact ⟨m - 1 - t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩) (fun _ _ ↦ rfl)
  have hgeom : ∑ t ∈ Finset.range L, (B - 1) * B ^ t = B ^ L - 1 := by
    clear htail hsplit; induction L with
    | zero => simp
    | succ l ihl =>
      rw [Finset.sum_range_succ, ihl]
      have hpos : 1 ≤ B ^ l := Nat.one_le_pow l B (by omega)
      have hpow : B ^ (l + 1) = B ^ l + (B - 1) * B ^ l := by
        calc B ^ (l + 1) = (1 + (B - 1)) * B ^ l := by rw [pow_succ', show 1 + (B - 1) = B by omega]
          _ = B ^ l + (B - 1) * B ^ l := by rw [add_mul, one_mul]
      omega
  have hpos : 1 ≤ B ^ L := Nat.one_le_pow L B (by omega)
  have hstep : f j * B ^ L + B ^ L ≤ g j * B ^ L :=
    (show f j * B ^ L + B ^ L = (f j + 1) * B ^ L by ring).le.trans (Nat.mul_le_mul_right _ hgt)
  omega

private lemma first_step_mem {V : Type*} [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset V) (i₀ : ι) (T : Finset V) (W : List V)
    {i : ι} (hi_ne : i ≠ i₀) (hi_C : i ∈ lopsidedC H P i₀ T W W.length) :
    ∃ j < W.length, i ∉ lopsidedC H P i₀ T W j ∧ i ∈ lopsidedC H P i₀ T W (j + 1) := by
  classical
  have hex : ∃ n, n ≤ W.length ∧ i ∈ lopsidedC H P i₀ T W n := ⟨W.length, le_rfl, hi_C⟩
  have hn_spec := Nat.find_spec hex
  have hn_pos : 0 < Nat.find hex := by
    by_contra h0; have hmem0 := hn_spec.2; rw [show Nat.find hex = 0 by omega] at hmem0
    exact hi_ne (Finset.mem_singleton.mp (hmem0 : i ∈ ({i₀} : Finset ι)))
  refine ⟨Nat.find hex - 1, by omega, fun hm ↦ Nat.find_min hex (by omega) ⟨by omega, hm⟩,
    by rw [Nat.sub_add_cancel hn_pos]; exact hn_spec.2⟩

private lemma exists_next_vertex_of_feasible {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ℕ} {d : ι → ℕ} (P : ι → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hd_pos : ∀ i, 1 ≤ d i) (hd_le : ∀ i, d i ≤ D)
    (hdeg : ∀ i, ∀ v ∈ P i, H.degree v ≤ d i)
    (hcard : ∀ i, D + d i ≤ #(P i))
    (i₀ : ι) (T : Finset V) (hT : IsPartialTrans H P i₀ T)
    (W : List V) (hfeas : IsFeasibleSeq H P i₀ T W) :
    ∃ v ∈ (lopsidedC H P i₀ T W W.length).biUnion P,
      v ∉ W ∧ (∀ w ∈ W, ¬ H.Adj v w) ∧
      (∀ i ∈ lopsidedC H P i₀ T W W.length, ∀ x ∈ T ∩ P i, ¬ H.Adj v x) := by
  classical
  set C := lopsidedC H P i₀ T W W.length; set U := C.biUnion P
  set Wset : Finset V := W.toFinset; set NW : Finset V := Wset.biUnion (fun w ↦ H.neighborFinset w)
  set NT_in : Finset V :=
    (C.erase i₀).biUnion (fun i ↦ (T ∩ P i).biUnion (fun x ↦ H.neighborFinset x \ Wset))
  set Bad : Finset V := Wset ∪ NW ∪ NT_in
  have hU_card : ∑ i ∈ C, (D + d i) ≤ #U := by
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hdisj hij)]
    exact Finset.sum_le_sum fun i _ ↦ hcard i
  have hC_ge : W.length + 1 ≤ #C := lopsidedC_card_gt H P i₀ T W hfeas W.length le_rfl
  have hWset_card : #Wset = W.length := List.toFinset_card_of_nodup hfeas.1
  have hNW_card : #NW ≤ D * W.length := calc
    #NW ≤ ∑ w ∈ Wset, #(H.neighborFinset w) := Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ Wset, D := Finset.sum_le_sum fun w hw ↦ by
      rw [card_neighborFinset_eq_degree]
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hw)
      obtain ⟨i, _, hwkP⟩ := (hfeas.2.2 k hk).1
      exact (hdeg i W[k] hwkP).trans (hd_le i)
    _ = D * W.length := by rw [Finset.sum_const, smul_eq_mul, hWset_card, mul_comm]
  have hi₀_mem : i₀ ∈ C := lopsidedC_mono H P i₀ T W (Nat.zero_le _) le_rfl
    (by change i₀ ∈ ({i₀} : Finset ι); exact Finset.mem_singleton_self i₀)
  have hNTin_card : #NT_in ≤ ∑ i ∈ C.erase i₀, (d i - 1) := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i hi ↦ ?_)
    obtain ⟨hi_ne, hi_C⟩ := Finset.mem_erase.mp hi
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp (hT.2.2.2 i hi_ne)
    have hxTP : x ∈ T ∩ P i := hx_eq ▸ Finset.mem_singleton_self x
    have hxP : x ∈ P i := (Finset.mem_inter.mp hxTP).2
    obtain ⟨j, hj_lt, hj_not, hj_in⟩ := first_step_mem P i₀ T W hi_ne hi_C
    rw [lopsidedC_succ H P i₀ T W hj_lt] at hj_in
    obtain ⟨y, hyTP, hadj_y⟩ :=
      (Finset.mem_filter.mp ((Finset.mem_union.mp hj_in).resolve_left hj_not)).2
    have hy_eq : y = x := Finset.mem_singleton.mp (hx_eq ▸ hyTP)
    have hwk_W : W[j] ∈ Wset := List.mem_toFinset.mpr (List.getElem_mem _)
    have hwk_nbr : W[j] ∈ H.neighborFinset x :=
      (mem_neighborFinset H x _).mpr (hy_eq ▸ hadj_y).symm
    rw [hx_eq, Finset.singleton_biUnion]
    calc #(H.neighborFinset x \ Wset)
        ≤ #((H.neighborFinset x).erase W[j]) :=
          Finset.card_le_card fun z hz ↦ Finset.mem_erase.mpr
            ⟨fun heq ↦ (Finset.mem_sdiff.mp hz).2 (heq ▸ hwk_W), (Finset.mem_sdiff.mp hz).1⟩
      _ = H.degree x - 1 := by rw [Finset.card_erase_of_mem hwk_nbr, card_neighborFinset_eq_degree]
      _ ≤ d i - 1 := Nat.sub_le_sub_right (hdeg i x hxP) 1
  have hBad_card : #Bad < #U := by
    have h1 : #Bad ≤ #Wset + #NW + #NT_in :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have h2 : #Wset + #NW ≤ (D + 1) * (#C - 1) := by
      calc #Wset + #NW ≤ W.length + D * W.length := by omega
        _ = (D + 1) * W.length := by ring
        _ ≤ (D + 1) * (#C - 1) := Nat.mul_le_mul_left (D + 1) (by omega)
    have h3 : (D + 1) * (#C - 1) = ∑ _i ∈ C.erase i₀, (D + 1) := by
      rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hi₀_mem, mul_comm]
    have h4 : (∑ _i ∈ C.erase i₀, (D + 1)) + ∑ i ∈ C.erase i₀, (d i - 1) =
        ∑ i ∈ C.erase i₀, (D + d i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by have := hd_pos i; omega
    have h5 := Finset.add_sum_erase C (fun i ↦ D + d i) hi₀_mem; have h6 := hd_pos i₀; omega
  obtain ⟨v, hvU, hvBad⟩ := Finset.exists_mem_notMem_of_card_lt_card hBad_card
  have hv_nW : v ∉ Wset := fun h ↦ hvBad (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hv_nNW : v ∉ NW := fun h ↦ hvBad (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hv_nNT : v ∉ NT_in := fun h ↦ hvBad (Finset.mem_union_right _ h)
  refine ⟨v, hvU, fun h ↦ hv_nW (List.mem_toFinset.mpr h), fun w hw hadj ↦
    hv_nNW (Finset.mem_biUnion.mpr ⟨w, List.mem_toFinset.mpr hw,
      (mem_neighborFinset H w v).mpr hadj.symm⟩), fun i hi x hxTP hadj ↦ ?_⟩
  by_cases hii₀ : i = i₀
  · subst hii₀; rw [hT.2.2.1] at hxTP; exact (Finset.notMem_empty _ hxTP).elim
  · exact hv_nNT (Finset.mem_biUnion.mpr ⟨i, Finset.mem_erase.mpr ⟨hii₀, hi⟩,
      Finset.mem_biUnion.mpr ⟨x, hxTP,
        Finset.mem_sdiff.mpr ⟨(mem_neighborFinset H x v).mpr hadj.symm, hv_nW⟩⟩⟩)

private lemma lopsided_insert_i0 {V : Type*} [DecidableEq V] {H : SimpleGraph V} {ι : Type*}
    (P : ι → Finset V) (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j)) (i₀ : ι)
    {T : Finset V} (hT : IsPartialTrans H P i₀ T) {v : V} (hv_P₀ : v ∈ P i₀)
    (hv_nadjT : ∀ x ∈ T, ¬ H.Adj v x) : IsFullTrans H P (insert v T) := by
  refine ⟨fun a ha b hb hab hadj ↦ ?_, fun x hx ↦
      (Finset.mem_insert.mp hx).elim (fun h ↦ ⟨i₀, h ▸ hv_P₀⟩)
        fun hxT ↦ let ⟨i, _, hxi⟩ := hT.2.1 x hxT; ⟨i, hxi⟩, fun i ↦ ?_⟩
  · rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | ha' <;>
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hb'
    · exact hab rfl
    · exact hv_nadjT b hb' hadj
    · exact hv_nadjT a ha' hadj.symm
    · exact hT.1 ha' hb' hab hadj
  · by_cases hii : i = i₀
    · rw [hii, show insert v T ∩ P i₀ = {v} from by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun ⟨h, hxP⟩ ↦ h.resolve_right fun hxT ↦ ?_, fun h ↦ ⟨Or.inl h, h ▸ hv_P₀⟩⟩
        have : x ∈ T ∩ P i₀ := Finset.mem_inter.mpr ⟨hxT, hxP⟩
        rw [hT.2.2.1] at this; exact Finset.notMem_empty _ this, Finset.card_singleton]
    · have hv_nP : v ∉ P i := Finset.disjoint_left.mp (hdisj (Ne.symm hii)) hv_P₀
      rw [show insert v T ∩ P i = T ∩ P i from by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨h, hxP⟩ ↦ ⟨h.resolve_left (fun heq ↦ hv_nP (heq ▸ hxP)), hxP⟩,
          fun ⟨hxT, hxP⟩ ↦ ⟨Or.inr hxT, hxP⟩⟩]
      exact hT.2.2.2 i hii

private lemma lopsided_insert_free {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j)) (i₀ : ι) :
    ∀ (r : ℕ) (T : Finset V) (W : List V) (v : V),
      W.length = r → IsPartialTrans H P i₀ T → IsFeasibleSeq H P i₀ T W →
      v ∈ (lopsidedC H P i₀ T W W.length).biUnion P →
      (∀ w ∈ W, ¬ H.Adj v w) → (∀ x ∈ T, ¬ H.Adj v x) →
      (∃ I : Finset V, IsFullTrans H P I) ∨
      (∃ (T' : Finset V) (W' : List V) (k₀ : ℕ),
        IsPartialTrans H P i₀ T' ∧ IsFeasibleSeq H P i₀ T' W' ∧ k₀ < r ∧
        (∀ k < k₀, lopsidedDigit H P i₀ T' W' k = lopsidedDigit H P i₀ T W k) ∧
        lopsidedDigit H P i₀ T' W' k₀ < lopsidedDigit H P i₀ T W k₀) := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ihr =>
    intro T W v hlen hT hfeas hvU hv_nadjW hv_nadjT
    obtain ⟨i_v, hi_v_C, hv_P⟩ := Finset.mem_biUnion.mp hvU
    by_cases hi_v_eq : i_v = i₀
    · exact Or.inl ⟨insert v T, lopsided_insert_i0 P hdisj i₀ hT (hi_v_eq ▸ hv_P) hv_nadjT⟩
    · obtain ⟨x_old, hx_old_eq⟩ := Finset.card_eq_one.mp (hT.2.2.2 i_v hi_v_eq)
      have hx_old_P : x_old ∈ P i_v :=
        (Finset.mem_inter.mp (hx_old_eq ▸ Finset.mem_singleton_self x_old)).2
      obtain ⟨j, hj_lt, hi_v_notCj, hmem_j1⟩ := first_step_mem P i₀ T W hi_v_eq hi_v_C
      let T' : Finset V := insert v (T.erase x_old)
      have hT'_inter : ∀ i, i ≠ i_v → T' ∩ P i = T ∩ P i := fun i hii ↦ by
        have hv_nP : v ∉ P i := Finset.disjoint_left.mp (hdisj hii.symm) hv_P
        have hx_nP : x_old ∉ P i := Finset.disjoint_left.mp (hdisj hii.symm) hx_old_P
        ext y; simp only [T', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        exact ⟨fun ⟨h, hyP⟩ ↦ h.elim (fun heq ↦ (hv_nP (heq ▸ hyP)).elim)
            fun ⟨_, hyT⟩ ↦ ⟨hyT, hyP⟩,
          fun ⟨hyT, hyP⟩ ↦ ⟨Or.inr ⟨fun heq ↦ hx_nP (heq ▸ hyP), hyT⟩, hyP⟩⟩
      have hT'_iv : T' ∩ P i_v = {v} := by
        ext y
        simp only [T', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        exact ⟨fun ⟨h, hyP⟩ ↦ h.resolve_right fun ⟨hne, hyT⟩ ↦
            hne (Finset.mem_singleton.mp (hx_old_eq ▸ Finset.mem_inter.mpr ⟨hyT, hyP⟩)),
          fun hy ↦ ⟨Or.inl hy, hy ▸ hv_P⟩⟩
      have hT' : IsPartialTrans H P i₀ T' :=
        ⟨fun a ha b hb hab hadj ↦ by
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | ha' <;>
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hb'
            · exact hab rfl
            · exact hv_nadjT b (Finset.mem_of_mem_erase hb') hadj
            · exact hv_nadjT a (Finset.mem_of_mem_erase ha') hadj.symm
            · exact hT.1 (Finset.mem_of_mem_erase ha') (Finset.mem_of_mem_erase hb') hab hadj,
          fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ ⟨i_v, hi_v_eq, h ▸ hv_P⟩)
            fun hx' ↦ hT.2.1 x (Finset.mem_of_mem_erase hx'),
          by rw [hT'_inter i₀ (Ne.symm hi_v_eq), hT.2.2.1],
          fun i hi ↦ by
            by_cases hii : i = i_v
            · rw [hii, hT'_iv, Finset.card_singleton]
            · rw [hT'_inter i hii]; exact hT.2.2.2 i hi⟩
      have hC_eq : ∀ k ≤ j, lopsidedC H P i₀ T' W k = lopsidedC H P i₀ T W k := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ihk =>
          rw [lopsidedC_succ H P i₀ T' W (by omega), lopsidedC_succ H P i₀ T W (by omega),
            ihk (by omega)]
          congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hii : i = i_v
          · rw [hii]; refine ⟨fun ⟨x, hx, hadj⟩ ↦ ?_, fun ⟨x, hx, hadj⟩ ↦ ?_⟩
            · rw [hT'_iv, Finset.mem_singleton] at hx
              exact (hv_nadjW W[k] (List.getElem_mem _) (hx ▸ hadj.symm)).elim
            · exact (hi_v_notCj (lopsidedC_mono H P i₀ T W hk hj_lt.le <| by
                rw [lopsidedC_succ H P i₀ T W (by omega)]
                exact Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, hadj⟩))).elim
          · rw [hT'_inter i hii]
      have hC_take : ∀ {L k : ℕ}, k ≤ L →
          lopsidedC H P i₀ T' (W.take L) k = lopsidedC H P i₀ T' W k := fun hkl ↦ by
        simp only [lopsidedC, List.take_take, Nat.min_eq_left hkl]
      have hfeas_take : ∀ (L : ℕ), L ≤ j + 1 →
          (L = j + 1 → ∃ i ∉ lopsidedC H P i₀ T' W j, ∃ x ∈ T' ∩ P i, H.Adj W[j] x) →
          IsFeasibleSeq H P i₀ T' (W.take L) := fun L hL htop ↦ by
        refine ⟨hfeas.1.sublist (List.take_sublist _ _),
          fun a ha b hb ↦ hfeas.2.1 a (List.mem_of_mem_take ha) b (List.mem_of_mem_take hb),
          fun k hk ↦ ?_⟩
        rw [List.length_take_of_le (by omega)] at hk
        have hkW : k < W.length := by omega
        rw [List.getElem_take, hC_take (by omega), hC_eq k (by omega)]
        have hfk := hfeas.2.2 k hkW
        refine ⟨hfk.1, fun i hi x hxTP ↦ hfk.2.1 i hi x (hT'_inter i (fun heq ↦
            hi_v_notCj (lopsidedC_mono H P i₀ T W (by omega : k ≤ j) hj_lt.le (heq ▸ hi))) ▸ hxTP),
          ?_⟩
        by_cases hkj : k = j
        · subst hkj; rw [← hC_eq k le_rfl]; exact htop (by omega)
        · obtain ⟨i, hi_notCk, x, hxTP, hadj⟩ := hfk.2.2
          have hii : i ≠ i_v := fun heq ↦ hi_v_notCj <|
            lopsidedC_mono H P i₀ T W (by omega : k + 1 ≤ j) hj_lt.le <| by
              rw [lopsidedC_succ H P i₀ T W hkW]
              exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, heq ▸ hxTP, hadj⟩)
          exact ⟨i, hi_notCk, x, (hT'_inter i hii).symm ▸ hxTP, hadj⟩
      by_cases hwj_has : ∃ i ∉ lopsidedC H P i₀ T' W j, ∃ x ∈ T' ∩ P i, H.Adj W[j] x
      · right
        let W' : List V := W.take (j + 1)
        have hW'_len : W'.length = j + 1 := List.length_take_of_le (by omega)
        refine ⟨T', W', j, hT', hfeas_take (j + 1) le_rfl (fun _ ↦ hwj_has), by omega,
          fun k hk ↦ ?_, ?_⟩
        · simp only [lopsidedDigit, show k < W.length by omega, show k < W'.length by omega,
            ↓reduceIte]
          rw [hC_take (by omega : k + 1 ≤ j + 1), hC_eq (k + 1) hk]
        · simp only [lopsidedDigit, hj_lt, show j < W'.length by omega, ↓reduceIte]
          rw [hC_take le_rfl, show lopsidedC H P i₀ T' W (j + 1) =
              (lopsidedC H P i₀ T W (j + 1)).erase i_v from by
            rw [lopsidedC_succ H P i₀ T' W hj_lt, lopsidedC_succ H P i₀ T W hj_lt, hC_eq j le_rfl]
            ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_erase]
            by_cases hii : i = i_v
            · rw [hii]; simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_or]
              refine ⟨hi_v_notCj, fun ⟨x, hx, hadj⟩ ↦ ?_⟩
              rw [hT'_iv, Finset.mem_singleton] at hx
              exact hv_nadjW W[j] (List.getElem_mem _) (hx ▸ hadj.symm)
            · simp only [hii, ne_eq, not_false_eq_true, true_and, hT'_inter i hii],
            Finset.card_erase_of_mem hmem_j1]
          have := Finset.card_pos.mpr ⟨i_v, hmem_j1⟩; omega
      · push Not at hwj_has
        let Wj : List V := W.take j
        have hWj_len : Wj.length = j := List.length_take_of_le hj_lt.le
        have hwj_U : W[j] ∈ (lopsidedC H P i₀ T' Wj Wj.length).biUnion P := by
          rw [hWj_len, hC_take le_rfl, hC_eq j le_rfl]
          obtain ⟨i_w, hi_w, hwP⟩ := (hfeas.2.2 j hj_lt).1
          exact Finset.mem_biUnion.mpr ⟨i_w, hi_w, hwP⟩
        have hwj_nT' : ∀ x ∈ T', ¬ H.Adj W[j] x := fun x hxT' ↦ by
          obtain ⟨i, _, hxP⟩ := hT'.2.1 x hxT'
          by_cases hiC : i ∈ lopsidedC H P i₀ T' W j
          · exact (hfeas.2.2 j hj_lt).2.1 i (hC_eq j le_rfl ▸ hiC) x
              (hT'_inter i (fun heq ↦ hi_v_notCj (hC_eq j le_rfl ▸ heq ▸ hiC)) ▸
                Finset.mem_inter.mpr ⟨hxT', hxP⟩)
          · exact hwj_has i hiC x (Finset.mem_inter.mpr ⟨hxT', hxP⟩)
        rcases ihr j (by omega) T' Wj W[j] hWj_len hT'
            (hfeas_take j (by omega) (fun h ↦ by omega)) hwj_U
            (fun w hw ↦ hfeas.2.1 W[j] (List.getElem_mem _) w (List.mem_of_mem_take hw))
            hwj_nT' with hdone | ⟨T'', W'', k₀, h1, h2, hk₀j, hpre, hlt⟩
        · exact Or.inl hdone
        · right
          have hdig : ∀ k < j, lopsidedDigit H P i₀ T' Wj k = lopsidedDigit H P i₀ T W k :=
            fun k hk ↦ by
              simp only [lopsidedDigit, show k < W.length by omega, show k < Wj.length by omega,
                ↓reduceIte]
              rw [hC_take (by omega : k + 1 ≤ j), hC_eq (k + 1) hk]
          exact ⟨T'', W'', k₀, h1, h2, by omega,
            fun k hk ↦ (hpre k hk).trans (hdig k (by omega)),
            lt_of_lt_of_eq hlt (hdig k₀ hk₀j)⟩

private lemma lopsided_augment {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℕ} {d : ι → ℕ}
    (P : ι → Finset V) (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hd_pos : ∀ i, 1 ≤ d i) (hd_le : ∀ i, d i ≤ D)
    (hdeg : ∀ i, ∀ v ∈ P i, H.degree v ≤ d i) (hcard : ∀ i, D + d i ≤ #(P i)) (i₀ : ι) :
    ∀ (w : ℕ) (T : Finset V) (W : List V),
      lopsidedWeight H P i₀ T W = w → IsPartialTrans H P i₀ T → IsFeasibleSeq H P i₀ T W →
      ∃ I : Finset V, IsFullTrans H P I := by
  intro w; induction w using Nat.strongRecOn with
  | ind w ih =>
    intro T W hw hT hfeas; set m := Fintype.card ι
    have hlt_len : W.length < m := by
      have h1 := lopsidedC_card_gt H P i₀ T W hfeas W.length le_rfl
      have h2 : #(lopsidedC H P i₀ T W W.length) ≤ m := Finset.card_le_univ _; omega
    obtain ⟨v, hvU, hv_notW, hv_nadjW, hv_nadjC⟩ :=
      exists_next_vertex_of_feasible P hdisj hd_pos hd_le hdeg hcard i₀ T hT W hfeas
    obtain ⟨i_v, hi_v_C, hv_P⟩ := Finset.mem_biUnion.mp hvU
    have hdig_bound : ∀ (T' : Finset V) (W' : List V) (k : ℕ),
        lopsidedDigit H P i₀ T' W' k ≤ m + 1 := fun T' W' k ↦ by
      simp only [lopsidedDigit]; split_ifs
      · exact (Finset.card_le_univ _).trans (Nat.le_succ m)
      · exact le_rfl
    by_cases hnbrT : ∃ x ∈ T, H.Adj v x
    · obtain ⟨x₀, hx₀T, hvx₀⟩ := hnbrT
      obtain ⟨i_x, _, hx₀P⟩ := hT.2.1 x₀ hx₀T
      have hi_x_notC : i_x ∉ lopsidedC H P i₀ T W W.length := fun hmem ↦
        hv_nadjC i_x hmem x₀ (Finset.mem_inter.mpr ⟨hx₀T, hx₀P⟩) hvx₀
      let W' : List V := W ++ [v]
      have hW'_len : W'.length = W.length + 1 := by simp [W']
      have htake_eq : ∀ k ≤ W.length, lopsidedC H P i₀ T W' k = lopsidedC H P i₀ T W k :=
        fun k hk ↦ by simp only [lopsidedC, W', List.take_append_of_le_length hk]
      have hfeas' : IsFeasibleSeq H P i₀ T W' := by
        refine ⟨List.nodup_append.mpr ⟨hfeas.1, List.nodup_singleton v, fun a ha b hb heq ↦
            hv_notW (List.mem_singleton.mp hb ▸ heq ▸ ha)⟩,
          fun a ha b hb hadj ↦ ?_, fun k hk ↦ ?_⟩
        · simp only [W', List.mem_append, List.mem_singleton] at ha hb
          rcases ha with ha | rfl <;> rcases hb with hb | rfl
          · exact hfeas.2.1 a ha b hb hadj
          · exact hv_nadjW a ha hadj.symm
          · exact hv_nadjW b hb hadj
          · exact H.loopless.irrefl _ hadj
        · rw [hW'_len] at hk
          by_cases hklt : k < W.length
          · rw [htake_eq k hklt.le, List.getElem_append_left hklt]; exact hfeas.2.2 k hklt
          · have hkeq : k = W.length := by omega
            subst hkeq; rw [htake_eq W.length le_rfl, show W'[W.length] = v by simp [W']]
            exact ⟨⟨i_v, hi_v_C, hv_P⟩, hv_nadjC,
              ⟨i_x, hi_x_notC, x₀, Finset.mem_inter.mpr ⟨hx₀T, hx₀P⟩, hvx₀⟩⟩
      have hwt_lt : lopsidedWeight H P i₀ T W' < w := by
        rw [← hw]
        refine weight_lt_of_prefix_lt m _ _ W.length hlt_len (fun k hk ↦ ?_) ?_
          (fun k _ ↦ hdig_bound T W' k)
        · simp only [lopsidedDigit, hk, show k < W'.length by omega, ↓reduceIte]
          rw [htake_eq (k + 1) hk]
        · simp only [lopsidedDigit, lt_irrefl, show W.length < W'.length by omega, ↓reduceIte]
          have : #(lopsidedC H P i₀ T W' (W.length + 1)) ≤ m := Finset.card_le_univ _
          omega
      exact ih _ hwt_lt T W' rfl hT hfeas'
    · push Not at hnbrT
      rcases lopsided_insert_free P hdisj i₀ W.length T W v rfl hT hfeas hvU hv_nadjW hnbrT with
          hdone | ⟨T', W', k₀, hT', hfeas', hk₀, hpre, hlt⟩
      · exact hdone
      · exact ih _ (hw ▸ weight_lt_of_prefix_lt m _ _ k₀ (lt_trans hk₀ hlt_len) hpre hlt
          fun k _ ↦ hdig_bound T' W' k) T' W' rfl hT' hfeas'

private lemma lopsided_haxell_fin {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {D : ℕ} :
    ∀ (n : ℕ) (d : Fin n → ℕ) (P : Fin n → Finset V),
      (Pairwise fun i j ↦ Disjoint (P i) (P j)) →
      (∀ i, 1 ≤ d i) → (∀ i, d i ≤ D) →
      (∀ i, ∀ v ∈ P i, H.degree v ≤ d i) → (∀ i, D + d i ≤ #(P i)) →
      ∃ I : Finset V, IsFullTrans H P I := by
  intro n; induction n with
  | zero => intro _ P _ _ _ _ _; exact ⟨∅, by simp, by simp, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    intro d P hdisj hd_pos hd_le hdeg hcard
    obtain ⟨T, hT_ind, hT_sub, hT_card⟩ :=
      ih (fun i ↦ d i.castSucc) (fun i ↦ P i.castSucc)
        (fun i j hij ↦ hdisj (fun h ↦ hij (Fin.castSucc_injective n h)))
        (fun i ↦ hd_pos i.castSucc) (fun i ↦ hd_le i.castSucc)
        (fun i v hv ↦ hdeg i.castSucc v hv) (fun i ↦ hcard i.castSucc)
    have hT_sub' : ∀ x ∈ T, ∃ i : Fin (n + 1), i ≠ Fin.last n ∧ x ∈ P i := fun x hx ↦
      let ⟨j, hj⟩ := hT_sub x hx; ⟨j.castSucc, Fin.castSucc_ne_last j, hj⟩
    refine lopsided_augment P hdisj hd_pos hd_le hdeg hcard (Fin.last n) _ T [] rfl
      ⟨hT_ind, hT_sub', Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
          let ⟨_, hi_ne, hxi⟩ := hT_sub' x (Finset.mem_inter.mp hx).1
          Finset.disjoint_left.mp (hdisj hi_ne) hxi (Finset.mem_inter.mp hx).2,
        fun i hi ↦ let ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hi; hj ▸ hT_card j⟩
      ⟨List.nodup_nil, by simp, fun k hk ↦ (Nat.not_lt_zero k hk).elim⟩

/-- **Lopsided Haxell Independent Transversal Theorem** (Haxell 1995, 2001): let `H` be a finite
simple graph and let `(P i)_{i : ι}` be a finite family of pairwise disjoint nonempty vertex sets.
If `D : ℕ` and `d : ι → ℕ` satisfy `H.degree v ≤ d i ≤ D` for all `i` and `v ∈ P i`, and
`D + d i ≤ #(P i)` whenever `1 ≤ d i`, then `H` admits an independent set intersecting every
`P i`. -/
private theorem exists_isIndepSet_inter_nonempty_of_degree_add_max_le
    {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {ι : Type*} [Finite ι] {D : ℕ} {d : ι → ℕ} (P : ι → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hne : ∀ i, (P i).Nonempty)
    (hd_le : ∀ i, d i ≤ D)
    (hdeg : ∀ i, ∀ v ∈ P i, H.degree v ≤ d i)
    (hcard : ∀ i, 1 ≤ d i → D + d i ≤ #(P i)) :
    ∃ I : Finset V, H.IsIndepSet (I : Set V) ∧ ∀ i, (I ∩ P i).Nonempty := by
  classical
  have := Fintype.ofFinite ι
  let IdxPos := {i : ι // 1 ≤ d i}
  let e : Fin (Fintype.card IdxPos) ≃ IdxPos := (Fintype.equivFin IdxPos).symm
  obtain ⟨Ipos, hIpos_ind, _, hIpos_card⟩ :=
    lopsided_haxell_fin (D := D) (Fintype.card IdxPos) (fun a ↦ d (e a).1) (fun a ↦ P (e a).1)
      (fun a b hab ↦ hdisj (fun h ↦ hab (e.injective (Subtype.ext h))))
      (fun a ↦ (e a).2) (fun a ↦ hd_le (e a).1)
      (fun a v hv ↦ hdeg (e a).1 v hv) (fun a ↦ hcard (e a).1 (e a).2)
  let I₀ : Finset V := (Finset.univ.filter fun i : ι ↦ d i = 0).image (fun i ↦ (hne i).choose)
  have hI₀_iso : ∀ v ∈ I₀, ∀ w : V, ¬ H.Adj v w := fun v hv w hadj ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    have hd0 : d i = 0 := (Finset.mem_filter.mp hi).2
    have hdv : H.degree (hne i).choose ≤ 0 := hd0 ▸ hdeg i _ (hne i).choose_spec
    have hpos : 0 < H.degree (hne i).choose := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset H _ w).mpr hadj⟩
    omega
  refine ⟨Ipos ∪ I₀, fun a ha b hb hab hadj ↦ ?_, fun i ↦ ?_⟩
  · rcases Finset.mem_union.mp (Finset.mem_coe.mp ha) with ha' | ha'
    · rcases Finset.mem_union.mp (Finset.mem_coe.mp hb) with hb' | hb'
      · exact hIpos_ind ha' hb' hab hadj
      · exact hI₀_iso b hb' a hadj.symm
    · exact hI₀_iso a ha' b hadj
  · by_cases hdi : d i = 0
    · refine ⟨(hne i).choose, Finset.mem_inter.mpr ⟨Finset.mem_union_right _ ?_,
        (hne i).choose_spec⟩⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi⟩)
    · have hi_pos : 1 ≤ d i := by omega
      have h1 := hIpos_card (e.symm ⟨i, hi_pos⟩)
      simp only [Equiv.apply_symm_apply] at h1
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #(Ipos ∩ P i))
      exact ⟨x, Finset.mem_inter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩⟩

/-- Exact-transversal form of `SimpleGraph.exists_isIndepSet_inter_nonempty_of_degree_add_max_le`:
under the same per-part degree and cardinality hypotheses over a `Fintype` index set `ι`, there
exists an `H`-independent set `I ⊆ Finset.univ.biUnion P` intersecting each part `P i` in
exactly one vertex (`#(I ∩ P i) = 1`). -/
theorem exists_isIndepSet_card_inter_eq_one_of_degree_add_max_le
    {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {ι : Type*} [Fintype ι] {D : ℕ} {d : ι → ℕ} (P : ι → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hne : ∀ i, (P i).Nonempty)
    (hd_le : ∀ i, d i ≤ D)
    (hdeg : ∀ i, ∀ v ∈ P i, H.degree v ≤ d i)
    (hcard : ∀ i, 1 ≤ d i → D + d i ≤ #(P i)) :
    ∃ I : Finset V, H.IsIndepSet (I : Set V) ∧
      I ⊆ Finset.univ.biUnion P ∧ ∀ i, #(I ∩ P i) = 1 := by
  classical
  obtain ⟨I₀, hI₀_ind, hinter⟩ :=
    exists_isIndepSet_inter_nonempty_of_degree_add_max_le P hdisj hne hd_le hdeg hcard
  let f : ι → V := fun i ↦ (hinter i).choose
  have hf_I₀ : ∀ i, f i ∈ I₀ := fun i ↦ (Finset.mem_inter.mp (hinter i).choose_spec).1
  have hf_P : ∀ i, f i ∈ P i := fun i ↦ (Finset.mem_inter.mp (hinter i).choose_spec).2
  let I : Finset V := Finset.univ.image f
  have hI_sub_I₀ : (I : Set V) ⊆ (I₀ : Set V) := fun x hx ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact Finset.mem_coe.mpr (hf_I₀ i)
  refine ⟨I, hI₀_ind.mono hI_sub_I₀, fun x hx ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hf_P j⟩
  · have heq : I ∩ P i = {f i} := by
      ext x; simp only [I, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      refine ⟨fun ⟨⟨j, hxj⟩, hxPi⟩ ↦ ?_, fun hx ↦ ⟨⟨i, hx.symm⟩, hx ▸ hf_P i⟩⟩
      have hji : j = i := by
        by_contra hne_ji; exact Finset.disjoint_left.mp (hdisj hne_ji) (hf_P j) (hxj ▸ hxPi)
      exact hxj.symm.trans (congrArg f hji)
    rw [heq, Finset.card_singleton]

end LopsidedHaxell

end SimpleGraph
