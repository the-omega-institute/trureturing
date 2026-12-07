/- GID: D5/S3/Quantum/Dynamics/OpenIntegrableCircuitMinDepth
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/OpenIntegrableCircuitMinDepth
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The minimum depth of the open-boundary integrable quantum circuits of Garcia Fernandez, Paletta and Retore with kappa sites carrying -kappa among N sites is floor(N/(kappa + 1)) + 1 whenever 1 <= kappa and 2 kappa <= N. For every placement the exact layer cap bounds all constant-sign edge intervals, and the full-cardinality minimum is floor(N/(min(kappa,N-kappa)+1))+1. The optimum is unique precisely when min(kappa,N-kappa)+1 divides N+1. -/

/-
proof_shape: result: content
escape_witness: form (2), the public conclusion `result` itself: the circuit is the path of sites
  0, 1, ..., N read in the order given by `pathOrder` (`circuit_eq_pathOrder`, `pathOrder_sorted`),
  so it fits in L layers exactly when some labelling of the sites below L increases along each
  step k -> k + 1 into S and decreases along each other step (`runsIn_iff_pathLayers`); such a
  labelling forces N < (|S| + 1) L (`pathLayers_lower`), and a balanced choice of S admits one with
  L = floor(N/(kappa + 1)) + 1 (`exists_pathLayers`)
admission_basis: escape-witness (issue #10393)
Direct frozen dependencies: D5/S3/Quantum/Dynamics/OpenIntegrableCircuitDepthRefutation: `Gate`,
  `Gate.sites`, `circuit`, `RunsIn`, `depth`, `minDepth`
-/

import D5.S3.Quantum.Dynamics.OpenIntegrableCircuitDepthRefutation
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Dynamics.OpenIntegrableCircuitMinDepth

open D5.S3.Quantum.Dynamics.OpenIntegrableCircuitDepthRefutation

/-!
García Fernández, Paletta and Retore, *Open-boundary integrable quantum circuits with different
geometries*, arXiv:2607.02093v1, conjecture minimum depths linear in the number `κ` of sites
carrying `-κ`; `OpenIntegrableCircuitDepthRefutation` refutes both formulas. This module proves the
correct value `⌊N/(κ + 1)⌋ + 1` for `1 ≤ κ ≤ N/2`, with the circuits, layerings and depth of that
module.
-/

/-- Site `0` stands for the boundary gate `K1`, site `N` for `KN`, and site `k` in between for the
two-site gate `U k`. -/
private def pathGate (N k : ℕ) : Gate :=
  if k = 0 then Gate.K1 else if k = N then Gate.KN else Gate.U k

/-- The sites `0, …, N` in the time order of the circuit: the sites outside `S` in decreasing order,
then `0`, then the sites of `S` in increasing order. -/
private def pathOrder (N : ℕ) (S : Finset ℕ) : List ℕ :=
  ((List.range' 1 N).filter fun k => k ∉ S).reverse ++ [0] ++
    ((List.range' 1 N).filter fun k => k ∈ S)

/-- A number increasing along `pathOrder`. -/
private def timeKey (N : ℕ) (S : Finset ℕ) (k : ℕ) : ℕ :=
  if k = 0 then N + 1 else if k ∈ S then N + 1 + k else N - k

/-- For a positive chain the actual gate list admits a schedule precisely when its
path vertices admit a layer map respecting the orientation of every edge. -/
theorem runsIn_iff_pathLayers (N : ℕ) (hN1 : 1 ≤ N) (S : Finset ℕ) (L : ℕ) :
    RunsIn N (circuit N S) L ↔ ∃ g : ℕ → ℕ, (∀ k ≤ N, g k < L) ∧
      ∀ k < N, if k + 1 ∈ S then g k < g (k + 1) else g (k + 1) < g k := by
  have mem_pathOrder : ∀ (S : Finset ℕ) (k : ℕ), k ∈ pathOrder N S ↔ k ≤ N := by
    intro S k
    simp only [pathOrder, List.mem_append, List.mem_reverse, List.mem_filter,
      List.mem_singleton, decide_eq_true_eq, List.mem_range'_1]
    by_cases h : k ∈ S <;> simp [h] <;> omega
  -- the circuit is the path of sites read in `pathOrder`
  have circuit_eq_pathOrder : ∀ S : Finset ℕ, circuit N S = (pathOrder N S).map (pathGate N) := by
    intro S
    have hr : List.range' 1 N = List.range' 1 (N - 1) ++ [N] := by
      simpa [show N - 1 + 1 = N by omega, show 1 + (N - 1) = N by omega]
        using (List.range'_1_concat (s := 1) (n := N - 1))
    have hm (p : ℕ → Bool) :
        ((List.range' 1 (N - 1)).filter p).map (pathGate N) =
          ((List.range' 1 (N - 1)).filter p).map Gate.U := by
      apply List.map_congr_left
      intro k hk
      have hk' := List.mem_range'_1.mp (List.mem_filter.mp hk).1
      simp [pathGate, show k ≠ 0 by omega, show k ≠ N by omega]
    have hmr (p : ℕ → Bool) :
        (((List.range' 1 (N - 1)).filter p).reverse).map (pathGate N) =
          (((List.range' 1 (N - 1)).filter p).reverse).map Gate.U := by
      simp only [List.map_reverse, hm]
    by_cases h : N ∈ S <;>
      simp [circuit, pathOrder, hr, h, pathGate, show N ≠ 0 by omega, hm, hmr,
        List.append_assoc]
  -- `timeKey` increases along `pathOrder`
  have pathOrder_sorted : ∀ S : Finset ℕ,
      (pathOrder N S).Pairwise (fun a b => timeKey N S a < timeKey N S b) := by
    intro S
    have hs : (List.range' 1 N).Pairwise (fun a b => a < b) := List.pairwise_lt_range'
    have hr : (((List.range' 1 N).filter fun k => k ∉ S).reverse).Pairwise
        (fun a b => timeKey N S a < timeKey N S b) := by
      rw [List.pairwise_reverse, List.pairwise_filter]
      apply hs.imp_of_mem
      intro a b ha hb hab hsa hsb
      have ha' := List.mem_range'_1.mp ha
      have hb' := List.mem_range'_1.mp hb
      simp only [decide_eq_true_eq] at hsa hsb
      simp [timeKey, show a ≠ 0 by omega, show b ≠ 0 by omega, hsa, hsb]
      omega
    have ht : ((List.range' 1 N).filter fun k => k ∈ S).Pairwise
        (fun a b => timeKey N S a < timeKey N S b) := by
      rw [List.pairwise_filter]
      apply hs.imp_of_mem
      intro a b ha hb hab hsa hsb
      have ha' := List.mem_range'_1.mp ha
      have hb' := List.mem_range'_1.mp hb
      simp only [decide_eq_true_eq] at hsa hsb
      simp [timeKey, show a ≠ 0 by omega, show b ≠ 0 by omega, hsa, hsb, hab]
    simp only [pathOrder, List.pairwise_append, hr, ht, List.pairwise_singleton,
      true_and, List.mem_append, List.mem_singleton, List.mem_reverse, List.mem_filter,
      decide_eq_true_eq, List.mem_range'_1]
    constructor
    · intro a ha b hb
      subst b
      simp [timeKey, show a ≠ 0 by omega, ha.2]
      omega
    · intro a ha b hb
      rcases ha with ha | rfl
      · simp [timeKey, show a ≠ 0 by omega, show b ≠ 0 by omega, ha.2, hb.2]
        omega
      · simp [timeKey, show b ≠ 0 by omega, hb.2]
        omega
  -- consecutive sites share a site of the chain, and only consecutive ones do
  have adjacent_overlap : ∀ k < N,
      ((pathGate N k).sites N ∩ (pathGate N (k + 1)).sites N).Nonempty := by
    intro k hk
    refine ⟨k + 1, ?_⟩
    simp only [Finset.mem_inter, pathGate]
    split_ifs <;> simp_all [Gate.sites]
  have overlap_adjacent : ∀ a b : ℕ, a ≤ N → b ≤ N → a ≠ b →
      ((pathGate N a).sites N ∩ (pathGate N b).sites N).Nonempty → a + 1 = b ∨ b + 1 = a := by
    intro a b ha hb hne h
    rcases h with ⟨x, hx⟩
    simp only [Finset.mem_inter, pathGate] at hx
    split_ifs at hx <;> simp_all [Gate.sites] <;> omega
  have timeKey_adjacent : ∀ (S : Finset ℕ) (k : ℕ), k < N →
      if k + 1 ∈ S then timeKey N S k < timeKey N S (k + 1)
      else timeKey N S (k + 1) < timeKey N S k := by
    intro S k hk
    by_cases h0 : k = 0 <;> by_cases hS : k ∈ S <;> by_cases hT : k + 1 ∈ S <;>
      simp_all [timeKey] <;> omega
  have pathOrder_index_lt : ∀ (S : Finset ℕ) (a b : ℕ), a ≤ N → b ≤ N →
      timeKey N S a < timeKey N S b → (pathOrder N S).idxOf a < (pathOrder N S).idxOf b := by
    intro S a b ha hb hab
    have ha' := List.idxOf_lt_length_of_mem ((mem_pathOrder S a).mpr ha)
    have hb' := List.idxOf_lt_length_of_mem ((mem_pathOrder S b).mpr hb)
    by_contra h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt h) with heq | hlt
    · have he : a = b := by
        calc
          a = (pathOrder N S)[(pathOrder N S).idxOf a] := (List.getElem_idxOf ha').symm
          _ = (pathOrder N S)[(pathOrder N S).idxOf b] := by simp [heq]
          _ = b := List.getElem_idxOf hb'
      simp [he] at hab
    · have ht := List.pairwise_iff_getElem.mp (pathOrder_sorted S) _ _ hb' ha' hlt
      simp only [List.getElem_idxOf] at ht
      omega
  -- a layering of the circuit is a labelling of the sites, increasing along each step `k → k + 1`
  -- into `S` and decreasing along each other step
  rw [circuit_eq_pathOrder S]
  have hget (i : ℕ) (hi : i < (pathOrder N S).length) :
      ((pathOrder N S).map (pathGate N)).getD i Gate.K1 =
        pathGate N (pathOrder N S)[i] := by
    rw [← List.getElem_eq_getD (h := by simpa using hi)]
    simp
  constructor
  · rintro ⟨f, hf, ho⟩
    simp only [List.length_map] at hf ho
    have hidx (k : ℕ) (hk : k ≤ N) :
        (pathOrder N S).idxOf k < (pathOrder N S).length :=
      List.idxOf_lt_length_of_mem ((mem_pathOrder S k).mpr hk)
    have hg (k : ℕ) (hk : k ≤ N) :
        ((pathOrder N S).map (pathGate N)).getD ((pathOrder N S).idxOf k) Gate.K1 =
          pathGate N k := by
      rw [hget _ (hidx k hk), List.getElem_idxOf]
    refine ⟨fun k => f ((pathOrder N S).idxOf k), ?_, ?_⟩
    · intro k hk
      exact hf _ (hidx k hk)
    · intro k hk
      have hk' : k ≤ N := by omega
      have hk1 : k + 1 ≤ N := by omega
      have ht := timeKey_adjacent S k hk
      have hov := adjacent_overlap k hk
      by_cases hm : k + 1 ∈ S
      · simp only [hm, ↓reduceIte] at ht ⊢
        apply ho _ (hidx (k + 1) hk1) _ (pathOrder_index_lt S k (k + 1) hk' hk1 ht)
        simpa only [hg k hk', hg (k + 1) hk1] using hov
      · simp only [hm, ↓reduceIte] at ht ⊢
        apply ho _ (hidx k hk') _ (pathOrder_index_lt S (k + 1) k hk1 hk' ht)
        simpa only [hg k hk', hg (k + 1) hk1, Finset.inter_comm] using hov
  · rintro ⟨g, hg⟩
    refine ⟨fun i => g ((pathOrder N S).getD i 0), ?_, ?_⟩
    · intro i hi
      have hi' : i < (pathOrder N S).length := by simpa using hi
      dsimp only
      rw [← List.getElem_eq_getD (h := hi') 0]
      exact hg.1 _ ((mem_pathOrder S _).mp (List.getElem_mem hi'))
    · intro j hj i hij hov
      have hj' : j < (pathOrder N S).length := by simpa using hj
      have hi' : i < (pathOrder N S).length := by omega
      rw [hget i hi', hget j hj'] at hov
      dsimp only
      rw [← List.getElem_eq_getD (h := hi') 0, ← List.getElem_eq_getD (h := hj') 0]
      have ht := List.pairwise_iff_getElem.mp (pathOrder_sorted S) i j hi' hj' hij
      have ha := (mem_pathOrder S _).mp (List.getElem_mem hi')
      have hb := (mem_pathOrder S _).mp (List.getElem_mem hj')
      have hne : (pathOrder N S)[i] ≠ (pathOrder N S)[j] := by
        intro he
        rw [he] at ht
        exact Nat.lt_irrefl _ ht
      rcases overlap_adjacent _ _ ha hb hne hov with he | he
      · have hk : (pathOrder N S)[i] < N := by omega
        have ht' := timeKey_adjacent S (pathOrder N S)[i] hk
        have hh := hg.2 (pathOrder N S)[i] hk
        rw [he] at ht' hh
        split_ifs at ht' hh with hm
        · exact hh
        · omega
      · have hk : (pathOrder N S)[j] < N := by omega
        have ht' := timeKey_adjacent S (pathOrder N S)[j] hk
        have hh := hg.2 (pathOrder N S)[j] hk
        rw [he] at ht' hh
        split_ifs at ht' hh with hm
        · omega
        · exact hh

private theorem extend_pathLayers (q κ n M d : ℕ) (hd : 1 ≤ d) (hdq : d ≤ q)
    (hMN : M + 1 + d = n) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 M)
    (hc : S.card = κ) (g : ℕ → ℕ)
    (hg : (∀ k ≤ M, g k < q + 1) ∧
      ∀ k < M, if k + 1 ∈ S then g k < g (k + 1) else g (k + 1) < g k)
    (hgM : g M = 0) :
    ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 n ∧ T.card = κ + 1 ∧
      M + 1 ∈ T ∧ (∀ j ∈ T, j ≤ M + 1) ∧ ∃ g : ℕ → ℕ,
      ((∀ k ≤ n, g k < q + 1) ∧
        ∀ k < n, if k + 1 ∈ T then g k < g (k + 1) else g (k + 1) < g k) ∧ g n = 0 := by
  have hnot : M + 1 ∉ S := by
    intro h
    have := (Finset.mem_Icc.mp (hS h)).2
    omega
  refine ⟨insert (M + 1) S, ?_, by simp [hnot, hc], by simp, ?_,
    (fun k => if k ≤ M then g k else n - k), ?_, ?_⟩
  · intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · simp only [Finset.mem_Icc]
      omega
    · have := Finset.mem_Icc.mp (hS hk)
      simp only [Finset.mem_Icc]
      omega
  · intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · omega
    · have := (Finset.mem_Icc.mp (hS hk)).2
      omega
  · constructor
    · intro k hk
      dsimp
      split_ifs with hh
      · exact hg.1 k hh
      · omega
    · intro k hk
      by_cases hkm : k < M
      · have he : k + 1 ∈ insert (M + 1) S ↔ k + 1 ∈ S := by
          simp [show k ≠ M by omega]
        simpa only [he, if_pos (show k ≤ M by omega), if_pos (show k + 1 ≤ M by omega)]
          using hg.2 k hkm
      · by_cases he : k = M
        · subst k
          simp [hgM, show ¬M + 1 ≤ M by omega]
          omega
        · have hks : k + 1 ∉ insert (M + 1) S := by
            intro hh
            rcases Finset.mem_insert.mp hh with hh | hh
            · omega
            · have := (Finset.mem_Icc.mp (hS hh)).2
              omega
          simp only [hks, ↓reduceIte, if_neg (show ¬k ≤ M by omega),
            if_neg (show ¬k + 1 ≤ M by omega)]
          omega
  · simp [show ¬n ≤ M by omega]

-- upper bound: a balanced configuration admits a labelling below `q + 1`
private theorem exists_pathLayers : ∀ q κ n : ℕ, 1 ≤ q → 2 * κ ≤ n → n ≤ (κ + 1) * q + κ →
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧ S.card = κ ∧ ∃ g : ℕ → ℕ,
      ((∀ k ≤ n, g k < q + 1) ∧
        ∀ k < n, if k + 1 ∈ S then g k < g (k + 1) else g (k + 1) < g k) ∧ g n = 0 := by
  intro q κ
  induction κ with
  | zero =>
    intro n hq hlo hhi
    refine ⟨∅, by simp, by simp, (fun k => n - k), ?_, by simp⟩
    constructor
    · intro k hk
      dsimp
      simp only [Nat.zero_add, Nat.one_mul] at hhi
      omega
    · intro k hk
      simp only [Finset.notMem_empty, ↓reduceIte]
      omega
  | succ κ ih =>
    intro n hq hlo hhi
    let d := min q (n - 2 * κ - 1)
    let M := n - d - 1
    have hd : 1 ≤ d := by dsimp [d]; omega
    have hdq : d ≤ q := min_le_left _ _
    have hdN : d ≤ n - 2 * κ - 1 := min_le_right _ _
    have hMN : M + 1 + d = n := by dsimp [M]; omega
    have hMlo : 2 * κ ≤ M := by omega
    have hMhi : M ≤ (κ + 1) * q + κ := by
      by_cases hh : q ≤ n - 2 * κ - 1
      · have he : d = q := min_eq_left hh
        nlinarith
      · have he : d = n - 2 * κ - 1 := min_eq_right (by omega)
        have heM : M = 2 * κ := by omega
        rw [heM]
        nlinarith
    rcases ih M hq hMlo hMhi with ⟨S, hS, hc, g, hg, hgM⟩
    rcases extend_pathLayers q κ n M d hd hdq hMN S hS hc g hg hgM with
      ⟨T, hT, hcT, _, _, h⟩
    exact ⟨T, hT, hcT, h⟩

/-- For `1 ≤ κ` and `2κ ≤ N`, the least depth over the configurations of `κ` sites is
`⌊N/(κ + 1)⌋ + 1`. -/
theorem result (N κ : ℕ) (hκ : 1 ≤ κ) (hN : 2 * κ ≤ N) : minDepth N κ = N / (κ + 1) + 1 := by
  have hN1 : 1 ≤ N := by omega
  -- lower bound: every labelling with values below `L` forces `N < (|S| + 1) L`
  have pathLayers_lower : ∀ (S : Finset ℕ) (L : ℕ) (g : ℕ → ℕ), S ⊆ Finset.Icc 1 N →
      ((∀ k ≤ N, g k < L) ∧ ∀ k < N, if k + 1 ∈ S then g k < g (k + 1) else g (k + 1) < g k) →
      N < (S.card + 1) * L := by
    intro S L g hS hg
    have hind : ∀ n ≤ N, n + g n ≤ (S.filter fun k => k ≤ n).card * L + g 0 := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        have hnN : n < N := by omega
        have hp := ih (by omega)
        have hs := hg.2 n hnN
        have hb := hg.1 (n + 1) (by omega)
        by_cases hm : n + 1 ∈ S
        · have he : S.filter (fun k => k ≤ n + 1) =
              insert (n + 1) (S.filter fun k => k ≤ n) := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hk, hkn⟩
              by_cases h : k = n + 1
              · exact Or.inl h
              · exact Or.inr ⟨hk, by omega⟩
            · rintro (rfl | ⟨hk, hkn⟩)
              · exact ⟨hm, le_rfl⟩
              · exact ⟨hk, by omega⟩
          rw [he, Finset.card_insert_of_notMem (by simp)]
          simp only [Nat.add_mul, one_mul]
          omega
        · have he : S.filter (fun k => k ≤ n + 1) = S.filter (fun k => k ≤ n) := by
            ext k
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hk, hkn⟩
              refine ⟨hk, ?_⟩
              by_contra hh
              have heq : k = n + 1 := by omega
              exact hm (heq ▸ hk)
            · rintro ⟨hk, hkn⟩
              exact ⟨hk, by omega⟩
          simp only [hm, ↓reduceIte] at hs
          simpa only [show n.succ = n + 1 from rfl, he] using (by omega :
            n + 1 + g (n + 1) ≤ (S.filter fun k => k ≤ n).card * L + g 0)
    have hf : S.filter (fun k => k ≤ N) = S := by
      apply Finset.filter_eq_self.mpr
      intro k hk
      exact (Finset.mem_Icc.mp (hS hk)).2
    have hh := hind N le_rfl
    rw [hf] at hh
    have h0 := hg.1 0 (Nat.zero_le N)
    nlinarith
  -- the depth is attained
  have runsIn_depth : ∀ w : List Gate, RunsIn N w (depth N w) := by
    intro w
    change sInf {L | RunsIn N w L} ∈ {L | RunsIn N w L}
    exact Nat.sInf_mem ⟨w.length, id, fun _ h => h, fun _ _ _ h _ => h⟩
  have depth_lower : ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      N / (S.card + 1) + 1 ≤ depth N (circuit N S) := by
    intro S hS
    rcases (runsIn_iff_pathLayers N hN1 S _).mp (runsIn_depth (circuit N S)) with ⟨g, hg⟩
    have h := pathLayers_lower S _ g hS hg
    have hdiv : N / (S.card + 1) < depth N (circuit N S) :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [Nat.mul_comm] using h)
    omega
  have hq : 1 ≤ N / (κ + 1) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hmod := Nat.mod_lt N (show 0 < κ + 1 by omega)
  have hdiv := Nat.mod_add_div N (κ + 1)
  have hhi : N ≤ (κ + 1) * (N / (κ + 1)) + κ := by omega
  rcases exists_pathLayers (N / (κ + 1)) κ N hq hN hhi with ⟨S, hS, hc, g, hg, _⟩
  have hr : RunsIn N (circuit N S) (N / (κ + 1) + 1) :=
    (runsIn_iff_pathLayers N hN1 S _).mpr ⟨g, hg⟩
  have hm : depth N (circuit N S) ∈
      {d | ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 N ∧ T.card = κ ∧ depth N (circuit N T) = d} :=
    ⟨S, hS, hc, rfl⟩
  apply le_antisymm
  · exact (Nat.sInf_le hm).trans (Nat.sInf_le hr)
  · apply le_csInf ⟨_, hm⟩
    rintro d ⟨T, hT, hcard, rfl⟩
    simpa only [hcard] using depth_lower T hT

/-- Every constant-sign interval of edges has length strictly below the layer cap. -/
def RunCap (N : ℕ) (S : Finset ℕ) (L : ℕ) : Prop :=
  ∀ a b : ℕ, a ≤ b → b ≤ N →
    ((∀ j, a < j → j ≤ b → j ∈ S) ∨ (∀ j, a < j → j ≤ b → j ∉ S)) →
      b - a < L

private def plusSuffix (S : Finset ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if i + 1 ∈ S then plusSuffix S i + 1 else 0

private def minusPrefix (S : Finset ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if i + 1 ∈ S then 0 else minusPrefix S (i + 1) n + 1

private theorem plusSuffix_spec (S : Finset ℕ) (i : ℕ) :
    plusSuffix S i ≤ i ∧
    ∀ j, i - plusSuffix S i < j → j ≤ i → j ∈ S := by
  induction i with
  | zero => simp [plusSuffix]; omega
  | succ i ih =>
    simp only [plusSuffix]
    split_ifs with h
    · constructor
      · omega
      · intro j hj hj'
        by_cases he : j = i + 1
        · simpa [he] using h
        · apply ih.2 j <;> omega
    · simp; omega

private theorem minusPrefix_spec (S : Finset ℕ) (i n : ℕ) :
    minusPrefix S i n ≤ n ∧
    ∀ j, i < j → j ≤ i + minusPrefix S i n → j ∉ S := by
  induction n generalizing i with
  | zero => simp [minusPrefix]; omega
  | succ n ih =>
    simp only [minusPrefix]
    split_ifs with h
    · simp; omega
    · have hp := ih (i + 1)
      constructor
      · omega
      · intro j hj hj'
        by_cases he : j = i + 1
        · simpa [he] using h
        · apply hp.2 j <;> omega

private theorem runCap_iff_pathLayers (N : ℕ) (S : Finset ℕ) (L : ℕ) :
    RunCap N S L ↔ ∃ g : ℕ → ℕ, (∀ k ≤ N, g k < L) ∧
      ∀ k < N, if k + 1 ∈ S then g k < g (k + 1) else g (k + 1) < g k := by
  constructor
  · intro h
    refine ⟨fun i => max (plusSuffix S i) (minusPrefix S i (N - i)), ?_, ?_⟩
    · intro i hi
      have hp := plusSuffix_spec S i
      have hm := minusPrefix_spec S i (N-i)
      have hp' := h (i - plusSuffix S i) i (by omega) hi (Or.inl hp.2)
      have hm' := h i (i + minusPrefix S i (N-i)) (by omega) (by omega) (Or.inr hm.2)
      exact max_lt (by omega) (by omega)
    · intro k hk
      have he : N - k = (N - (k + 1)) + 1 := by omega
      by_cases hs : k + 1 ∈ S
      · simp only [hs, ↓reduceIte, plusSuffix, he, minusPrefix, max_eq_left (Nat.zero_le _)]
        exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
      · simp only [hs, ↓reduceIte, plusSuffix, he, minusPrefix, zero_max]
        exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  · rintro ⟨g, hg, ho⟩ a b hab hb hr
    rcases hr with hp | hm
    · have chain : ∀ d, a + d ≤ b → g a + d ≤ g (a + d) := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          intro hd
          have he := ho (a + d) (by omega)
          rw [if_pos (hp _ (by omega) (by omega))] at he
          have hi := ih (by omega)
          have heq : a + (d + 1) = a + d + 1 := by omega
          rw [heq]
          omega
      have h := chain (b-a) (by omega)
      have he : a + (b-a) = b := by omega
      rw [he] at h
      have := hg b hb
      omega
    · have chain : ∀ d, a + d ≤ b → g (a + d) + d ≤ g a := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          intro hd
          have he := ho (a + d) (by omega)
          rw [if_neg (hm _ (by omega) (by omega))] at he
          have hi := ih (by omega)
          have heq : a + (d + 1) = a + d + 1 := by omega
          rw [heq]
          omega
      have h := chain (b-a) (by omega)
      have := hg a (by omega)
      omega

private theorem runsIn_zero (S : Finset ℕ) (L : ℕ) :
    RunsIn 0 (circuit 0 S) L ↔ 0 < L := by
  have aux (w : List Gate) (hw : w = [Gate.K1, Gate.KN] ∨ w = [Gate.KN, Gate.K1]) :
      RunsIn 0 w L ↔ 0 < L := by
    constructor
    · rintro ⟨f, hf, _⟩
      have h : 0 < w.length := by rcases hw with h|h <;> simp [h]
      exact Nat.zero_lt_of_lt (hf 0 h)
    · intro h
      refine ⟨fun _ => 0, fun _ _ => h, ?_⟩
      rcases hw with rfl | rfl <;> intro j hj i hij hov <;>
        have hj' : j = 1 := by simp at hj; omega
      all_goals have hi' : i = 0 := by omega
      all_goals subst j; subst i; simp [Gate.sites] at hov
  apply aux
  by_cases h : 0 ∈ S <;> simp [circuit, h]

/-- The fixed circuit fits in L layers exactly when every constant-sign interval of
edges has length below L. The empty interval requires a positive layer count. -/
theorem runsIn_iff_runCap (N : ℕ) (S : Finset ℕ) (L : ℕ) :
    RunsIn N (circuit N S) L ↔ RunCap N S L := by
  by_cases h : N = 0
  · subst N
    rw [runsIn_zero]
    constructor
    · intro h a b hab hb _
      omega
    · intro h
      simpa using h 0 0 (by omega) (by omega) (Or.inl (by omega))
  · exact (runsIn_iff_pathLayers N (by omega) S L).trans
      (runCap_iff_pathLayers N S L).symm

/-- Exact depth in terms of all constant-sign intervals, including the empty interval. -/
theorem depth_le_iff_runCap (N : ℕ) (S : Finset ℕ) (L : ℕ) :
    depth N (circuit N S) ≤ L ↔ RunCap N S L := by
  constructor
  · intro h
    have hr : RunsIn N (circuit N S) (depth N (circuit N S)) := by
      change sInf {l | RunsIn N (circuit N S) l} ∈ {l | RunsIn N (circuit N S) l}
      exact Nat.sInf_mem ⟨_, id, fun _ h => h, fun _ _ _ h _ => h⟩
    have hc := (runsIn_iff_runCap N S _).mp hr
    intro a b hab hb hs
    exact (hc a b hab hb hs).trans_le h
  · intro h
    exact Nat.sInf_le ((runsIn_iff_runCap N S L).mpr h)

private theorem mem_complement_edge (N : ℕ) (S : Finset ℕ) (j : ℕ)
    (hj : 1 ≤ j) (hjN : j ≤ N) :
    j ∈ Finset.Icc 1 N \ S ↔ j ∉ S := by
  simp [Finset.mem_sdiff, Finset.mem_Icc, hj, hjN]

/-- Exchanging the two signs preserves the depth of the actual fixed schedule. -/
theorem depth_complement (N : ℕ) (S : Finset ℕ) :
    depth N (circuit N (Finset.Icc 1 N \ S)) = depth N (circuit N S) := by
  have hc (L : ℕ) : RunCap N (Finset.Icc 1 N \ S) L ↔ RunCap N S L := by
    constructor <;> intro h a b ha hb hs <;> apply h a b ha hb
    · rcases hs with hs | hs
      · exact Or.inr fun j hj hjb hm =>
          (mem_complement_edge N S j (by omega) (by omega)).mp hm (hs j hj hjb)
      · exact Or.inl fun j hj hjb =>
          (mem_complement_edge N S j (by omega) (by omega)).mpr (hs j hj hjb)
    · rcases hs with hs | hs
      · exact Or.inr fun j hj hjb => (mem_complement_edge N S j (by omega) (by omega)).mp (hs j hj hjb)
      · exact Or.inl fun j hj hjb => by
          by_contra hn
          exact hs j hj hjb ((mem_complement_edge N S j (by omega) (by omega)).mpr hn)
  apply le_antisymm
  · apply (depth_le_iff_runCap N _ _).mpr
    exact (hc _).mpr ((depth_le_iff_runCap N _ _).mp le_rfl)
  · apply (depth_le_iff_runCap N _ _).mpr
    exact (hc _).mp ((depth_le_iff_runCap N _ _).mp le_rfl)

private theorem card_complement (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N) :
    (Finset.Icc 1 N \ S).card = N - S.card := by
  rw [Finset.card_sdiff_of_subset hS, Nat.card_Icc]
  congr 1

private theorem minDepth_complement (N κ : ℕ) (hκ : κ ≤ N) :
    minDepth N (N - κ) = minDepth N κ := by
  unfold minDepth
  congr 1
  ext d
  constructor <;> rintro ⟨S, hS, hc, hd⟩
  all_goals
    refine ⟨Finset.Icc 1 N \ S, Finset.sdiff_subset, ?_, ?_⟩
    · rw [card_complement N S hS, hc] <;> omega
    · exact (depth_complement N S).trans hd

private theorem depth_empty (N : ℕ) : depth N (circuit N ∅) = N + 1 := by
  apply le_antisymm
  · apply (depth_le_iff_runCap N _ _).mpr
    intro a b hab hb _
    omega
  · have h := (depth_le_iff_runCap N ∅ _).mp le_rfl
    have hh := h 0 N (by omega) le_rfl (Or.inr (by simp))
    omega

private theorem minDepth_zero (N : ℕ) : minDepth N 0 = N + 1 := by
  have hm : N + 1 ∈ {d | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧
      S.card = 0 ∧ depth N (circuit N S) = d} :=
    ⟨∅, by simp, by simp, depth_empty N⟩
  apply le_antisymm (Nat.sInf_le hm)
  apply le_csInf ⟨_, hm⟩
  rintro d ⟨S, _, hc, rfl⟩
  rw [Finset.card_eq_zero.mp hc, depth_empty]

/-- Minimum depth at every feasible cardinality, including either monochromatic chain
and the zero-edge chain. -/
theorem minDepth_all (N κ : ℕ) (hκ : κ ≤ N) :
    minDepth N κ = N / (min κ (N - κ) + 1) + 1 := by
  by_cases h : κ ≤ N - κ
  · rw [min_eq_left h]
    by_cases hz : κ = 0
    · subst κ
      simpa using minDepth_zero N
    · exact result N κ (by omega) (by omega)
  · rw [min_eq_right (by omega : N - κ ≤ κ), ← minDepth_complement N κ hκ]
    by_cases hz : N - κ = 0
    · rw [hz]
      simpa using minDepth_zero N
    · exact result N (N - κ) (by omega) (by omega)

private theorem prefix_card_step (S : Finset ℕ) (n : ℕ) :
    (S.filter fun k => k ≤ n + 1).card =
      (S.filter fun k => k ≤ n).card + if n + 1 ∈ S then 1 else 0 := by
  by_cases hm : n + 1 ∈ S
  · have he : S.filter (fun k => k ≤ n + 1) =
        insert (n + 1) (S.filter fun k => k ≤ n) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hk, hkn⟩
        by_cases h : k = n + 1
        · exact Or.inl h
        · exact Or.inr ⟨hk, by omega⟩
      · rintro (rfl | ⟨hk, hkn⟩)
        · exact ⟨hm, le_rfl⟩
        · exact ⟨hk, by omega⟩
    simp [he, hm]
  · have he : S.filter (fun k => k ≤ n + 1) = S.filter (fun k => k ≤ n) := by
      ext k
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hk, hkn⟩
        refine ⟨hk, ?_⟩
        by_contra hh
        exact hm ((show k = n + 1 by omega) ▸ hk)
      · rintro ⟨hk, hkn⟩
        exact ⟨hk, by omega⟩
    simp [he, hm]

private theorem saturated_placement (N q : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N) (hN : N = S.card * (q + 1) + q)
    (hcap : RunCap N S (q + 1)) :
    S = (Finset.Icc 1 N).filter (fun j => (q+1) ∣ j) := by
  rcases (runCap_iff_pathLayers N S _).mp hcap with ⟨g, hg, ho⟩
  let c (n : ℕ) := (S.filter fun k => k ≤ n).card
  have c0 : c 0 = 0 := by
    have he : S.filter (fun k => k ≤ 0) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hk, hkn⟩
      have := (Finset.mem_Icc.mp (hS hk)).1
      omega
    change (S.filter (fun k => k ≤ 0)).card = 0
    rw [he]
    simp
  have cN : c N = S.card := by
    have he : S.filter (fun k => k ≤ N) = S :=
      Finset.filter_eq_self.mpr (fun k hk => (Finset.mem_Icc.mp (hS hk)).2)
    simp [c, he]
  have cStep (k : ℕ) : c (k+1) = c k + if k+1 ∈ S then 1 else 0 :=
    prefix_card_step S k
  have step (k : ℕ) (hk : k < N) :
      k+1 + g (k+1) + c k * (q+1) ≤ k + g k + c (k+1) * (q+1) := by
    have hb := hg (k+1) (by omega)
    have he := ho k hk
    by_cases hm : k+1 ∈ S
    · rw [cStep, if_pos hm, Nat.add_mul, one_mul]
      omega
    · simp only [cStep k, if_neg hm, Nat.add_zero]
      simp [hm] at he
      omega
  have hinterval (a b : ℕ) (hab : a ≤ b) (hb : b ≤ N) :
      b + g b + c a * (q+1) ≤ a + g a + c b * (q+1) := by
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst a
      omega
    | succ b ih =>
      by_cases h : a = b+1
      · subst a; omega
      · have h1 := ih (by omega) (by omega)
        have h2 := step b (by omega)
        omega
  have hg0 := hg 0 (by omega)
  have equality (k : ℕ) (hk : k ≤ N) : k + g k = c k * (q+1) + q := by
    have h1 := hinterval 0 k (by omega) hk
    have h2 := hinterval k N hk le_rfl
    rw [c0, zero_mul, zero_add] at h1
    rw [cN] at h2
    omega
  have mark (k : ℕ) (hk : k < N) : k+1 ∈ S ↔ g (k+1) = q := by
    have h1 := equality k (by omega)
    have h2 := equality (k+1) (by omega)
    have hbk := hg k (by omega)
    have hb := hg (k+1) (by omega)
    by_cases hm : k+1 ∈ S
    · rw [cStep, if_pos hm, Nat.add_mul, one_mul] at h2
      simp only [hm, true_iff]
      omega
    · simp only [cStep k, if_neg hm, Nat.add_zero] at h2
      simp only [hm, false_iff]
      omega
  ext j
  simp only [Finset.mem_filter]
  constructor
  · intro hj
    have hj' := Finset.mem_Icc.mp (hS hj)
    refine ⟨hS hj, ?_⟩
    have he := equality j hj'.2
    have hm := (mark (j-1) (by omega)).mp (by simpa [show j-1+1=j by omega] using hj)
    rw [show j-1+1=j by omega] at hm
    exact ⟨c j, by rw [Nat.mul_comm]; omega⟩
  · rintro ⟨hj, hd⟩
    have hj' := Finset.mem_Icc.mp hj
    rcases hd with ⟨t, ht⟩
    have he := equality j hj'.2
    have hbound := hg j hj'.2
    have hEq : c j = t := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with hl | hl
      · have hmul := Nat.mul_le_mul_right (q+1) (show c j+1 ≤ t by omega)
        rw [Nat.add_mul, one_mul, Nat.mul_comm t] at hmul
        omega
      · have hmul := Nat.mul_le_mul_right (q+1) (show t+1 ≤ c j by omega)
        rw [Nat.add_mul, one_mul, Nat.mul_comm t] at hmul
        omega
    have hgj : g j = q := by rw [hEq, Nat.mul_comm t] at he; omega
    have hm := (mark (j-1) (by omega)).mpr (by simpa [show j-1+1=j by omega] using hgj)
    simpa [show j-1+1=j by omega] using hm


/-- An optimizer is a feasible placement attaining the actual minimum depth. -/
def OptimalPlacement (N κ : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ Finset.Icc 1 N ∧ S.card = κ ∧ depth N (circuit N S) = minDepth N κ

private theorem optimal_of_cap (N κ : ℕ) (hκ : κ ≤ N) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N) (hc : S.card = κ)
    (hcap : RunCap N S (N / (min κ (N-κ) + 1) + 1)) :
    OptimalPlacement N κ S := by
  refine ⟨hS, hc, le_antisymm ?_ ?_⟩
  · rw [minDepth_all N κ hκ]
    exact (depth_le_iff_runCap N S _).mpr hcap
  · exact Nat.sInf_le ⟨S, hS, hc, rfl⟩

private theorem optimal_complement (N κ : ℕ) (hκ : κ ≤ N) (S : Finset ℕ)
    (h : OptimalPlacement N κ S) :
    OptimalPlacement N (N-κ) (Finset.Icc 1 N \ S) := by
  refine ⟨Finset.sdiff_subset, ?_, ?_⟩
  · rw [card_complement N S h.1, h.2.1]
  · rw [depth_complement, h.2.2, minDepth_complement N κ hκ]

private theorem optimal_exists (N κ : ℕ) (hκ : κ ≤ N) (hm : κ ≤ N-κ) :
    ∃ S, OptimalPlacement N κ S := by
  by_cases hz : κ = 0
  · subst κ
    exact ⟨∅, by simp, by simp, (depth_empty N).trans (minDepth_zero N).symm⟩
  let q := N/(κ+1)
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hhi : N ≤ (κ+1)*q+κ := by
    have h := Nat.mod_add_div N (κ+1)
    have h' := Nat.mod_lt N (show 0 < κ+1 by omega)
    dsimp [q]
    omega
  rcases exists_pathLayers q κ N hq (by omega) hhi with ⟨S, hS, hc, g, hg, _⟩
  refine ⟨S, optimal_of_cap N κ hκ S hS hc ?_⟩
  rw [min_eq_left hm]
  exact (runCap_iff_pathLayers N S (q+1)).mpr ⟨g,hg⟩

private theorem divisible_iff_saturated (N κ : ℕ) :
    κ+1 ∣ N+1 ↔ N = κ * (N/(κ+1)+1) + N/(κ+1) := by
  let q := N/(κ+1)
  have hr := Nat.mod_lt N (show 0 < κ+1 by omega)
  have hd := Nat.mod_add_div N (κ+1)
  have hN : N = (κ+1)*q + N%(κ+1) := by dsimp [q]; omega
  have hadd : (N+1)%(κ+1) = (N%(κ+1)+1)%(κ+1) := by
    exact (Nat.mod_add_mod N (κ+1) 1).symm
  constructor
  · intro h
    have hz := Nat.mod_eq_zero_of_dvd h
    rw [hadd] at hz
    have he : N%(κ+1) = κ := by
      by_contra hn
      have hlt : N%(κ+1)+1 < κ+1 := by omega
      rw [Nat.mod_eq_of_lt hlt] at hz
      omega
    change N = κ*(q+1)+q
    rw [Nat.mul_add, Nat.mul_one]
    rw [Nat.add_mul, one_mul] at hN
    omega
  · intro h
    refine ⟨q+1, ?_⟩
    change N = κ*(q+1)+q at h
    rw [Nat.add_mul, one_mul]
    omega

private theorem nonunique_minority (N κ : ℕ) (hκ : κ ≤ N) (hm : κ ≤ N-κ)
    (hd : ¬ (κ+1 ∣ N+1)) :
    ∃ S T, OptimalPlacement N κ S ∧ OptimalPlacement N κ T ∧ S ≠ T := by
  have hp : 0 < κ := by
    by_contra hn
    have : κ = 0 := by omega
    simp [this] at hd
  let q := N/(κ+1)
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hlo : (κ+1)*q ≤ N := Nat.mul_div_le N (κ+1)
  have hhi : N < (κ+1)*q+κ := by
    have h := Nat.mod_add_div N (κ+1)
    have hr := Nat.mod_lt N (show 0 < κ+1 by omega)
    have hh := (divisible_iff_saturated N κ).not.mp hd
    change N ≠ κ*(q+1)+q at hh
    change N%(κ+1)+(κ+1)*q=N at h
    rw [Nat.add_mul, one_mul] at hlo
    rw [Nat.mul_add, Nat.mul_one] at hh
    rw [Nat.add_mul, one_mul] at h
    change N < (κ+1)*q+κ
    rw [Nat.add_mul, one_mul]
    omega
  by_cases hq1 : q = 1
  · have ht : N-κ = κ := by
      rw [hq1, Nat.mul_one] at hhi
      omega
    obtain ⟨S, hS⟩ := optimal_exists N κ hκ hm
    have hT := optimal_complement N κ hκ S hS
    rw [ht] at hT
    refine ⟨S, _, hS, hT, ?_⟩
    intro he
    have hmem : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h := mem_complement_edge N S 1 (by omega) (by omega)
    rw [← he] at h
    tauto
  · obtain ⟨t, ht⟩ : ∃ t, κ = t+1 := ⟨κ-1, by omega⟩
    subst κ
    have construct (d : ℕ) (hd1 : 1 ≤ d) (hdq : d ≤ q) (hdlo : q-1 ≤ d) :
        ∃ S, OptimalPlacement N (t+1) S ∧ N-d ∈ S ∧
          ∀ j ∈ S, j ≤ N-d := by
      let M := N-d-1
      have hMN : M+1+d = N := by
        have hqN : q ≤ N := Nat.div_le_self _ _
        have hmul := Nat.mul_le_mul_right q (show 2 ≤ t+1+1 by omega)
        simp only [Nat.two_mul] at hmul
        omega
      have hMlo : 2*t ≤ M := by
        have hmul := Nat.mul_le_mul_left (t+1) (show 2 ≤ q by omega)
        rw [Nat.add_mul, one_mul] at hlo
        nlinarith
      have hMhi : M ≤ (t+1)*q+t := by
        rw [Nat.add_mul, one_mul] at hhi
        omega
      rcases exists_pathLayers q t M hq hMlo hMhi with ⟨S,hS,hc,g,hg,hgM⟩
      rcases extend_pathLayers q t N M d hd1 hdq hMN S hS hc g hg hgM with
        ⟨T,hT,hcard,hmem,hmax,f,hf,_⟩
      refine ⟨T, optimal_of_cap N (t+1) hκ T hT hcard ?_, ?_, ?_⟩
      · rw [min_eq_left hm]
        exact (runCap_iff_pathLayers N T (q+1)).mpr ⟨f,hf⟩
      · simpa [show N-d=M+1 by omega] using hmem
      · simpa [show N-d=M+1 by omega] using hmax
    obtain ⟨S, hS, hs, hsmax⟩ := construct q (by omega) le_rfl (by omega)
    obtain ⟨T, hT, ht, htmax⟩ := construct (q-1) (by omega) (by omega) le_rfl
    refine ⟨S,T,hS,hT,?_⟩
    intro he
    rw [← he] at ht
    have hh := hsmax _ ht
    have hqN : q ≤ N := Nat.div_le_self _ _
    omega

private theorem unique_minority (N κ : ℕ) (hκ : κ ≤ N) (hm : κ ≤ N-κ)
    (hd : κ+1 ∣ N+1) (S : Finset ℕ) (hS : OptimalPlacement N κ S) :
    S = (Finset.Icc 1 N).filter (fun j => (N/(κ+1)+1) ∣ j) := by
  have hs := (divisible_iff_saturated N κ).mp hd
  have hc : RunCap N S (N/(κ+1)+1) := by
    apply (depth_le_iff_runCap N S _).mp
    rw [hS.2.2, minDepth_all N κ hκ, min_eq_left hm]
  exact saturated_placement N _ S hS.1 (by rw [hS.2.1]; exact hs) hc

/-- At a feasible cardinality, the optimizer is unique precisely when the smaller
cardinality plus one divides N+1. -/
theorem unique_optimizer_iff (N κ : ℕ) (hκ : κ ≤ N) :
    (∃! S, OptimalPlacement N κ S) ↔ min κ (N-κ)+1 ∣ N+1 := by
  by_cases hm : κ ≤ N-κ
  · rw [min_eq_left hm]
    constructor
    · rintro ⟨S,hS,hu⟩
      by_contra hd
      obtain ⟨A,B,hA,hB,hne⟩ := nonunique_minority N κ hκ hm hd
      exact hne ((hu A hA).trans (hu B hB).symm)
    · intro hd
      obtain ⟨S,hS⟩ := optimal_exists N κ hκ hm
      exact ⟨S,hS,fun T hT => (unique_minority N κ hκ hm hd T hT).trans
        (unique_minority N κ hκ hm hd S hS).symm⟩
  · have hrev : N-(N-κ) = κ := by omega
    have hm' : N-κ ≤ N-(N-κ) := by omega
    rw [min_eq_right (by omega : N-κ ≤ κ)]
    constructor
    · rintro ⟨S,hS,hu⟩
      by_contra hd
      obtain ⟨A,B,hA,hB,hne⟩ := nonunique_minority N (N-κ) (by omega) hm' hd
      have hAc := optimal_complement N (N-κ) (by omega) A hA
      have hBc := optimal_complement N (N-κ) (by omega) B hB
      rw [hrev] at hAc hBc
      have he := (hu _ hAc).trans (hu _ hBc).symm
      apply hne
      simpa only [Finset.sdiff_sdiff_eq_self hA.1, Finset.sdiff_sdiff_eq_self hB.1]
        using congrArg (fun T => Finset.Icc 1 N \ T) he
    · intro hd
      obtain ⟨A,hA⟩ := optimal_exists N (N-κ) (by omega) hm'
      have hAc := optimal_complement N (N-κ) (by omega) A hA
      rw [hrev] at hAc
      refine ⟨_, hAc, ?_⟩
      intro T hT
      have hTc := optimal_complement N κ hκ T hT
      have he := (unique_minority N (N-κ) (by omega) hm' hd _ hTc).trans
        (unique_minority N (N-κ) (by omega) hm' hd A hA).symm
      simpa only [Finset.sdiff_sdiff_eq_self hT.1] using
        congrArg (fun U => Finset.Icc 1 N \ U) he

/-- In the unique case the minority sites are precisely the positive multiples of the
optimal layer count. If the marked sites are the majority, take their complement. -/
theorem optimizer_eq_of_dvd (N κ : ℕ) (hκ : κ ≤ N) (S : Finset ℕ)
    (hS : OptimalPlacement N κ S) (hd : min κ (N-κ)+1 ∣ N+1) :
    S = if κ ≤ N-κ then (Finset.Icc 1 N).filter (fun j => (N/(κ+1)+1) ∣ j)
        else Finset.Icc 1 N \ (Finset.Icc 1 N).filter (fun j => (N/(N-κ+1)+1) ∣ j) := by
  split_ifs with hm
  · rw [min_eq_left hm] at hd
    exact unique_minority N κ hκ hm hd S hS
  · rw [min_eq_right (by omega : N-κ ≤ κ)] at hd
    have he := unique_minority N (N-κ) (by omega) (by omega) hd _
      (optimal_complement N κ hκ S hS)
    simpa only [Finset.sdiff_sdiff_eq_self hS.1] using
      congrArg (fun T => Finset.Icc 1 N \ T) he

end D5.S3.Quantum.Dynamics.OpenIntegrableCircuitMinDepth
