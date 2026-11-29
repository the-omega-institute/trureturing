/- GID: D5/S3/Combinatorics/Graph/DecayRamsey/Superexponential
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/DecayRamsey/Superexponential
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: A superexponential profile admits arbitrarily large triangle-free bounded colorings. -/

module

public import D5.S3.Combinatorics.Graph.DecayRamsey.Supplier.LogCoefficients
public import OmegaMath.Combinatorics.Graph.FirstDifferenceColoring
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Superexponential Decay-Ramsey sequences -/

@[expose] public section

open Filter Finset SimpleGraph
open ErdosProblems.MulticolourTriangleRamsey

namespace DecayRamsey

/-- The existence question after Proposition 1.5 of Di Braccio, Griffiths, Noohi and Versteegen.
Natural index `i` encodes the source's positive index and color `i + 1`. -/
def claim : Prop :=
  ∃ a : ℕ → ℝ,
    (∀ i, 0 < a i) ∧ Antitone a ∧ Summable a ∧ 1 < (∑' i, a i) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∃ I : ℕ, 2 ≤ I ∧
      ∀ i : ℕ, I ≤ i + 1 → a i ≤ ((i + 1 : ℕ) : ℝ) ^ (-δ * ((i + 1 : ℕ) : ℝ))) ∧
    ∀ N₀ : ℕ, ∃ n : ℕ, max N₀ 2 ≤ n ∧
      ∃ c : TopEdgeLabeling (Fin n) ℕ,
        (∀ i, (c.labelGraph i).CliqueFree 3) ∧
        ∀ i, ((c.labelGraph i).edgeSet.ncard : ℝ) ≤ a i * (n.choose 2 : ℝ)

private def exponent (q j : ℕ) : ℕ := 2 ^ (q + j)

private def paletteSize (q j : ℕ) : ℕ := 4 * exponent q j

private def factorSize (q j : ℕ) : ℕ := paletteSize q j ^ exponent q j

private def paletteStart (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => paletteStart q j + paletteSize q j

private def prefixSize (q j : ℕ) : ℕ := ∏ t ∈ range j, factorSize q t

private theorem exponent_pos (q j : ℕ) : 0 < exponent q j := by
  unfold exponent
  positivity

private theorem paletteSize_ge_four (q j : ℕ) : 4 ≤ paletteSize q j := by
  have := exponent_pos q j
  unfold paletteSize
  omega

private theorem paletteSize_succ (q j : ℕ) :
    paletteSize q (j + 1) = 2 * paletteSize q j := by
  simp only [paletteSize, exponent, ← Nat.add_assoc, pow_succ]
  ring

private theorem paletteSize_le_factorSize (q j : ℕ) : paletteSize q j ≤ factorSize q j := by
  calc
    paletteSize q j = paletteSize q j ^ 1 := (pow_one _).symm
    _ ≤ factorSize q j :=
      Nat.pow_le_pow_right (by have := paletteSize_ge_four q j; omega) (exponent_pos q j)

private theorem factorSize_ge_two (q j : ℕ) : 2 ≤ factorSize q j :=
  (by have := paletteSize_ge_four q j; omega : 2 ≤ paletteSize q j).trans
    (paletteSize_le_factorSize q j)

private theorem paletteStart_add (q j : ℕ) :
    paletteStart q j + paletteSize q 0 = paletteSize q j := by
  induction j with
  | zero => simp [paletteStart]
  | succ j ih => rw [paletteStart, paletteSize_succ]; omega

private theorem paletteStart_strictMono (q : ℕ) : StrictMono (paletteStart q) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have := paletteSize_ge_four q j
  rw [paletteStart]
  omega

private theorem index_lt_paletteEnd (q i : ℕ) :
    ∃ j, i < paletteStart q (j + 1) := by
  refine ⟨i, ?_⟩
  have h (k : ℕ) : k ≤ paletteStart q k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := paletteSize_ge_four q k
      rw [paletteStart]
      omega
  exact Nat.lt_of_succ_le (h (i + 1))

private def block (q i : ℕ) : ℕ := Nat.find (index_lt_paletteEnd q i)

private theorem block_bounds (q i : ℕ) :
    paletteStart q (block q i) ≤ i ∧ i < paletteStart q (block q i + 1) := by
  refine ⟨?_, Nat.find_spec (index_lt_paletteEnd q i)⟩
  cases h : block q i with
  | zero => exact Nat.zero_le _
  | succ j =>
    apply le_of_not_gt
    apply Nat.find_min (index_lt_paletteEnd q i)
    change j < block q i
    omega

private theorem block_eq (q i j : ℕ) (h₁ : paletteStart q j ≤ i)
    (h₂ : i < paletteStart q (j + 1)) : block q i = j := by
  refine le_antisymm (Nat.find_min' (index_lt_paletteEnd q i) h₂) ?_
  by_contra! h
  have hstart := (paletteStart_strictMono q).monotone (show block q i + 1 ≤ j by omega)
  exact (not_lt_of_ge (hstart.trans h₁)) (block_bounds q i).2

private theorem block_mono (q : ℕ) : Monotone (block q) :=
  fun _ _ hij => Nat.find_min' _ (hij.trans_lt (block_bounds q _).2)

private theorem prefixSize_pos (q j : ℕ) : 0 < prefixSize q j := by
  apply Finset.prod_pos
  intro t _
  exact (factorSize_ge_two q t).trans_lt' (by decide)

private theorem prefixSize_mono (q : ℕ) : Monotone (prefixSize q) := by
  intro j k hjk
  apply Finset.prod_le_prod_of_subset_of_one_le (range_subset_range.mpr hjk)
  intro t _ _
  exact (by decide : 1 ≤ 2).trans (factorSize_ge_two q t)

private theorem factorSize_le_prefixSize (q : ℕ) {j t : ℕ} (h : t < j) :
    factorSize q t ≤ prefixSize q j := by
  apply Finset.single_le_prod (f := factorSize q) ?_ (mem_range.mpr h)
  intro k _
  exact (by decide : 1 ≤ 2).trans (factorSize_ge_two q k)

private noncomputable def profile (q i : ℕ) : ℝ := (prefixSize q (block q i) : ℝ)⁻¹

private theorem profile_pos (q i : ℕ) : 0 < profile q i :=
  inv_pos.mpr (Nat.cast_pos.mpr (prefixSize_pos q _))

private theorem profile_antitone (q : ℕ) : Antitone (profile q) := by
  intro i j hij
  exact inv_anti₀ (Nat.cast_pos.mpr (prefixSize_pos q _))
    (by exact_mod_cast prefixSize_mono q (block_mono q hij))

private theorem profile_one_in_first_block (q i : ℕ) (hi : i < paletteSize q 0) :
    profile q i = 1 := by
  have hb : block q i = 0 := block_eq q i 0 (Nat.zero_le _) (by simpa [paletteStart] using hi)
  simp [profile, hb, prefixSize]

private theorem profile_decay (q i : ℕ) (hi : max 2 (paletteSize q 0 + 1) ≤ i + 1) :
    profile q i ≤ ((i + 1 : ℕ) : ℝ) ^ (-(1 / 32 : ℝ) * ((i + 1 : ℕ) : ℝ)) := by
  have hblock : block q i ≠ 0 := by
    intro hz
    have ht := (block_bounds q i).2
    rw [hz] at ht
    simp only [paletteStart, zero_add] at ht
    have := le_trans (le_max_right 2 (paletteSize q 0 + 1)) hi
    omega
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hblock
  let r : ℕ := paletteSize q t
  let x : ℕ := i + 1
  have hr : 4 ≤ r := paletteSize_ge_four q t
  have hxr : x ≤ 4 * r := by
    have hb := (block_bounds q i).2
    rw [ht] at hb
    change i < paletteStart q (t + 1 + 1) at hb
    have hp := paletteStart_add q (t + 1 + 1)
    rw [paletteSize_succ, paletteSize_succ] at hp
    dsimp [x, r]
    omega
  have hx : 0 < (x : ℝ) := by dsimp [x]; positivity
  have hr' : 4 ≤ (r : ℝ) := by exact_mod_cast hr
  have hrpos : 0 < (r : ℝ) := by linarith
  have hxr' : (x : ℝ) ≤ 4 * (r : ℝ) := by exact_mod_cast hxr
  have hlogr : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by linarith)
  have hlogx : Real.log (x : ℝ) ≤ 2 * Real.log (r : ℝ) := by
    have hsq : (x : ℝ) ≤ (r : ℝ) ^ 2 := by
      nlinarith [mul_nonneg hrpos.le (sub_nonneg.mpr hr')]
    calc
      _ ≤ Real.log ((r : ℝ) ^ (2 : ℕ)) := Real.log_le_log hx hsq
      _ = _ := by rw [Real.log_pow]; norm_num
  have hfactor :
      Real.log (factorSize q t : ℝ) = (r : ℝ) / 4 * Real.log (r : ℝ) := by
    simp only [factorSize, Nat.cast_pow, Real.log_pow]
    change (exponent q t : ℝ) * Real.log (r : ℝ) = _
    have hre : (r : ℝ) = 4 * (exponent q t : ℝ) := by simp [r, paletteSize]
    rw [hre]
    ring
  have hlog :
      (x : ℝ) * Real.log (x : ℝ) / 32 ≤ Real.log (prefixSize q (block q i) : ℝ) := by
    calc
      _ ≤ (x : ℝ) * (2 * Real.log (r : ℝ)) / 32 := by gcongr
      _ ≤ (r : ℝ) / 4 * Real.log (r : ℝ) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hxr') hlogr]
      _ = Real.log (factorSize q t : ℝ) := hfactor.symm
      _ ≤ _ := Real.log_le_log (by exact_mod_cast (factorSize_ge_two q t).trans_lt' (by decide))
        (by exact_mod_cast factorSize_le_prefixSize q (show t < block q i by omega))
  apply (Real.log_le_log_iff (profile_pos q i) (Real.rpow_pos_of_pos hx _)).mp
  change Real.log (profile q i) ≤ Real.log ((x : ℝ) ^ (-(1 / 32 : ℝ) * (x : ℝ)))
  rw [profile, Real.log_inv, Real.log_rpow hx]
  linarith

private theorem profile_summable (q : ℕ) : Summable (profile q) := by
  let I := max 2 (paletteSize q 0 + 1)
  let k : ℝ := -Real.log 2 / 32
  have hk : k < 0 := by dsimp [k]; linarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
  have hs : Summable (fun n : ℕ => (Real.exp k) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos k).le ((Real.exp_lt_one_iff).mpr hk)
  apply (summable_nat_add_iff I).mp
  refine Summable.of_nonneg_of_le (fun n => (profile_pos q (n + I)).le) (fun n => ?_) hs
  have hdec := profile_decay q (n + I) (show I ≤ n + I + 1 by omega)
  refine hdec.trans ?_
  have h₂ : (2 : ℝ) ≤ ((n + I + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ≤ n + I + 1 by have := le_max_left 2 (paletteSize q 0 + 1); omega)
  calc
    _ ≤ (2 : ℝ) ^ (-(1 / 32 : ℝ) * ((n + I + 1 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) h₂
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
    _ = Real.exp (((n + I + 1 : ℕ) : ℝ) * k) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1
      dsimp [k]
      ring
    _ ≤ Real.exp ((n : ℝ) * k) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_right (by exact_mod_cast (show n ≤ n + I + 1 by omega)) hk.le
    _ = _ := Real.exp_nat_mul k n

private theorem profile_sum_gt_one (q : ℕ) : 1 < ∑' i, profile q i := by
  have h₀ := profile_one_in_first_block q 0 (by have := paletteSize_ge_four q 0; omega)
  have h₁ := profile_one_in_first_block q 1 (by have := paletteSize_ge_four q 0; omega)
  have h := (profile_summable q).sum_le_tsum ({0, 1} : Finset ℕ)
    (fun i _ => (profile_pos q i).le)
  simp [h₀, h₁] at h
  linarith

private def paletteIndex (q L : ℕ) (p : Σ j : Fin L, Fin (paletteSize q j)) : ℕ :=
  paletteStart q p.1 + p.2

private theorem block_paletteIndex (q L : ℕ) (p : Σ j : Fin L, Fin (paletteSize q j)) :
    block q (paletteIndex q L p) = p.1 := by
  apply block_eq
  · exact Nat.le_add_right _ _
  · rw [paletteStart]
    exact Nat.add_lt_add_left p.2.isLt _

private theorem paletteIndex_injective (q L : ℕ) : Function.Injective (paletteIndex q L) := by
  rintro ⟨j, x⟩ ⟨k, y⟩ h
  have heq : j = k := Fin.ext ((block_paletteIndex q L ⟨j, x⟩).symm.trans
    (h ▸ block_paletteIndex q L ⟨k, y⟩))
  subst k
  have hxy : x = y := Fin.ext (Nat.add_left_cancel h)
  subst y
  rfl

private theorem prefix_card (q L : ℕ) (j : Fin L) :
    Fintype.card (∀ i : {i : Fin L // i < j}, Fin (factorSize q i.1)) =
      prefixSize q j := by
  let e : Fin j ≃ {i : Fin L // i < j} :=
    { toFun := fun i => ⟨⟨i, i.isLt.trans j.isLt⟩, i.isLt⟩
      invFun := fun i => ⟨i.1, i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_congr (Equiv.piCongrLeft (fun i => Fin (factorSize q i.1)) e),
    Fintype.card_pi]
  simp only [Fintype.card_fin]
  change (∏ i : Fin j, factorSize q i) = ∏ i ∈ range j, factorSize q i
  exact Fin.prod_univ_eq_prod_range (factorSize q) j

private theorem product_card (q L : ℕ) :
    Fintype.card (∀ j : Fin L, Fin (factorSize q j)) = prefixSize q L := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact Fin.prod_univ_eq_prod_range (factorSize q) L

private theorem labelGraph_compRight_of_injective {V K K' : Type*}
    (C : TopEdgeLabeling V K) {f : K → K'} (hf : Function.Injective f) (k : K) :
    (C.compRight f).labelGraph (f k) = C.labelGraph k := by
  ext x y
  simp only [TopEdgeLabeling.labelGraph_adj, EdgeLabeling.compRight_get, hf.eq_iff]

private theorem labelGraph_compRight_of_notMem_range {V K K' : Type*}
    (C : TopEdgeLabeling V K) (f : K → K') {k : K'} (hk : k ∉ Set.range f) :
    (C.compRight f).labelGraph k = ⊥ := by
  ext x y
  simp only [TopEdgeLabeling.labelGraph_adj, EdgeLabeling.compRight_get, bot_adj, iff_false]
  rintro ⟨h, hcol⟩
  exact hk ⟨C.get x y h, hcol⟩

private theorem reindex_labelGraph {V W K : Type*}
    (C : TopEdgeLabeling V K) (e : W ≃ V) (k : K) :
    (C.pullback e.toEmbedding).labelGraph k = (C.labelGraph k).comap e := by
  ext x y
  simp only [TopEdgeLabeling.labelGraph_adj, comap_adj]
  constructor
  · rintro ⟨h, hc⟩
    exact ⟨e.injective.ne h, hc⟩
  · rintro ⟨h, hc⟩
    exact ⟨fun hxy => h (congrArg e hxy), hc⟩

private theorem product_coloring (q L : ℕ)
    (base : ∀ j : ℕ, TopEdgeLabeling (Fin (factorSize q j)) (Fin (paletteSize q j)))
    (hbase : ∀ j k, ((base j).labelGraph k).CliqueFree 3) :
    ∃ C : TopEdgeLabeling (Fin (prefixSize q L)) ℕ,
      (∀ i, (C.labelGraph i).CliqueFree 3) ∧
      ∀ i, ((C.labelGraph i).edgeSet.ncard : ℝ) ≤
        profile q i * ((prefixSize q L).choose 2 : ℝ) := by
  classical
  let V (j : Fin L) := Fin (factorSize q j)
  let K (j : Fin L) := Fin (paletteSize q j)
  let C := OmegaMath.FirstDifferenceColoring.labeling (V := V) (K := K) fun j => base j
  let e : Fin (prefixSize q L) ≃ (∀ j, V j) :=
    (Fintype.equivFinOfCardEq (product_card q L)).symm
  let D := C.compRight (paletteIndex q L)
  have htriangle (i : ℕ) : (D.labelGraph i).CliqueFree 3 := by
    by_cases hi : i ∈ Set.range (paletteIndex q L)
    · obtain ⟨p, rfl⟩ := hi
      change ((C.compRight (paletteIndex q L)).labelGraph (paletteIndex q L p)).CliqueFree 3
      rw [labelGraph_compRight_of_injective C (paletteIndex_injective q L)]
      exact OmegaMath.FirstDifferenceColoring.labelGraph_cliqueFree (fun j => base j)
        p.1 p.2 (hbase p.1 p.2)
    · change ((C.compRight (paletteIndex q L)).labelGraph i).CliqueFree 3
      rw [labelGraph_compRight_of_notMem_range C _ hi]
      exact cliqueFree_bot (by decide)
  refine ⟨TopEdgeLabeling.pullback D e.toEmbedding, ?_, ?_⟩
  · intro i
    rw [reindex_labelGraph]
    exact CliqueFree.comap (SimpleGraph.Iso.comap e (D.labelGraph i)).isContained (htriangle i)
  · intro i
    rw [reindex_labelGraph]
    have hcard :
        ((D.labelGraph i).comap e).edgeSet.ncard = (D.labelGraph i).edgeSet.ncard := by
      simp only [← Set.fintypeCard_eq_ncard, card_edgeSet]
      exact (SimpleGraph.Iso.comap e (D.labelGraph i)).card_edgeFinset_eq
    rw [hcard]
    by_cases hi : i ∈ Set.range (paletteIndex q L)
    · obtain ⟨p, rfl⟩ := hi
      let (j : Fin L) : Nonempty (V j) := ⟨⟨0, (factorSize_ge_two q j).trans_lt' (by decide)⟩⟩
      have h := OmegaMath.FirstDifferenceColoring.prefix_mul_labelGraph_card_le
        (V := V) (K := K) (fun j => base j) p.1 p.2
      change Fintype.card (∀ j : {j : Fin L // j < p.1}, Fin (factorSize q j.1)) *
        (C.labelGraph p).edgeSet.ncard ≤ (Fintype.card (∀ j, V j)).choose 2 at h
      change ((C.compRight (paletteIndex q L)).labelGraph (paletteIndex q L p)).edgeSet.ncard
        ≤ profile q (paletteIndex q L p) * ((prefixSize q L).choose 2 : ℝ)
      rw [labelGraph_compRight_of_injective C (paletteIndex_injective q L), profile,
        block_paletteIndex, inv_mul_eq_div]
      rw [prefix_card, product_card] at h
      apply (le_div_iff₀ (Nat.cast_pos.mpr (prefixSize_pos q _))).mpr
      exact_mod_cast (by simpa [mul_comm] using h)
    · change ((C.compRight (paletteIndex q L)).labelGraph i).edgeSet.ncard
        ≤ profile q i * ((prefixSize q L).choose 2 : ℝ)
      rw [labelGraph_compRight_of_notMem_range C _ hi, edgeSet_bot, Set.ncard_empty, Nat.cast_zero]
      exact mul_nonneg (profile_pos q i).le (Nat.cast_nonneg _)

private theorem eventually_base_colorings :
    ∃ q, ∀ j : ℕ, ∃ C : TopEdgeLabeling (Fin (factorSize q j)) (Fin (paletteSize q j)),
      ∀ k, (C.labelGraph k).CliqueFree 3 := by
  obtain ⟨q, hq⟩ := Filter.eventually_atTop.mp
    (triangleRamseyNumber_log_sharp_coefficients (1 / 24) (by norm_num))
  refine ⟨q, fun j => ?_⟩
  have hrq : q ≤ paletteSize q j := by
    have h : q ≤ 2 ^ (q + j) := by
      calc
        q ≤ q + j := Nat.le_add_right _ _
        _ ≤ 2 ^ (q + j) := Nat.le_of_lt Nat.lt_two_pow_self
    unfold paletteSize exponent
    omega
  have hlow := (hq (paletteSize q j) hrq).1
  by_contra hC
  have hforce : ForcesMonochromaticTriangle (factorSize q j) (paletteSize q j) :=
    fun C hfree => hC ⟨C, hfree⟩
  have hRamsey : triangleRamseyNumber (paletteSize q j) ≤ factorSize q j :=
    Nat.sInf_le hforce
  have hr : (1 : ℝ) < paletteSize q j := by exact_mod_cast
    (show 1 < paletteSize q j by have := paletteSize_ge_four q j; omega)
  have hpos : (0 : ℝ) < triangleRamseyNumber (paletteSize q j) := by
    have hlog : 0 < Real.log (triangleRamseyNumber (paletteSize q j) : ℝ) := by
      have h : 0 < ((1 / 3 : ℝ) - 1 / 24) * (paletteSize q j : ℝ) *
          Real.log (paletteSize q j : ℝ) :=
        mul_pos (mul_pos (by norm_num) (zero_lt_one.trans hr)) (Real.log_pos hr)
      exact h.trans_le hlow
    by_contra! hz
    have hzero : (triangleRamseyNumber (paletteSize q j) : ℝ) = 0 :=
      le_antisymm hz (Nat.cast_nonneg _)
    simp [hzero] at hlog
  have hhigh := Real.log_le_log hpos (by exact_mod_cast hRamsey :
    (triangleRamseyNumber (paletteSize q j) : ℝ) ≤ factorSize q j)
  rw [factorSize, Nat.cast_pow, Real.log_pow] at hhigh
  have hsize : (paletteSize q j : ℝ) = 4 * (exponent q j : ℝ) := by simp [paletteSize]
  have hmul : 0 < (exponent q j : ℝ) * Real.log (paletteSize q j : ℝ) :=
    mul_pos (by exact_mod_cast exponent_pos q j) (Real.log_pos hr)
  have hcompare : (exponent q j : ℝ) * Real.log (paletteSize q j : ℝ) <
      ((1 / 3 : ℝ) - 1 / 24) * (paletteSize q j : ℝ) *
        Real.log (paletteSize q j : ℝ) := by
    nth_rw 2 [hsize]
    nlinarith
  exact (not_lt_of_ge hhigh) (hcompare.trans_le hlow)

/-- The superexponential Decay-Ramsey existence question has an affirmative answer. -/
theorem result : claim := by
  classical
  obtain ⟨q, hq⟩ := eventually_base_colorings
  choose base hbase using hq
  refine ⟨profile q, profile_pos q, profile_antitone q, profile_summable q, profile_sum_gt_one q,
    ⟨1 / 32, by norm_num, max 2 (paletteSize q 0 + 1), le_max_left _ _, profile_decay q⟩,
    fun N₀ => ?_⟩
  let j := max N₀ 2
  have hj : j ≤ paletteSize q j := by
    have h : j < 2 ^ (q + j) := (Nat.le_add_left j q).trans_lt Nat.lt_two_pow_self
    unfold paletteSize exponent
    omega
  have hn : j ≤ prefixSize q (j + 1) :=
    hj.trans ((paletteSize_le_factorSize q j).trans
      (factorSize_le_prefixSize q (Nat.lt_succ_self j)))
  exact ⟨prefixSize q (j + 1), hn, product_coloring q (j + 1) base hbase⟩

end DecayRamsey
