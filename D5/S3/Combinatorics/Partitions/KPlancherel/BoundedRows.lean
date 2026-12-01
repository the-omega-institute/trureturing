/- GID: D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/KPlancherel/BoundedRows
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Bounded rows from short hooks and ranked abacus runners. -/

import D5.S3.Combinatorics.Partitions.KPlancherel.CoreAbacus

/-! Bounded rows from short hooks and ranked abacus runners. -/

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.Partitions.KPlancherelComplement

variable {k : ℕ}

def shortHookCount (κ : YoungDiagram) (k i : ℕ) : ℕ :=
  (κ.row i |>.filter fun c => hookLength κ c ≤ k).card

open Classical in
/-- The short hooks in a row correspond bijectively to occupied positions
in the preceding k steps of the abacus. -/
theorem shortHookCount_eq_abacus (κ : YoungDiagram) (k i : ℕ) :
    shortHookCount κ k i =
      ((Finset.range k).filter fun d : ℕ =>
        Occupied κ (abacusHole κ i - (d : ℤ) - 1)).card := by
  classical
  unfold shortHookCount
  refine Finset.card_bij (fun c _ => hookLength κ c - 1) ?_ ?_ ?_
  · rintro ⟨a, j⟩ hc
    obtain ⟨hrow, hle⟩ := Finset.mem_filter.mp hc
    obtain ⟨hcell, ha⟩ := YoungDiagram.mem_row_iff.mp hrow
    change a = i at ha
    subst a
    have hp : 0 < hookLength κ (i, j) := by
      simp [hookLength]
    have hg := abacus_hook_gap κ hcell
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by omega), j, ?_⟩
    omega
  · rintro ⟨a, j⟩ hc ⟨b, l⟩ ht he
    obtain ⟨hcell, ha⟩ := YoungDiagram.mem_row_iff.mp (Finset.mem_filter.mp hc).1
    obtain ⟨hother, hb⟩ := YoungDiagram.mem_row_iff.mp (Finset.mem_filter.mp ht).1
    change a = i at ha
    change b = i at hb
    subst a
    subst b
    have hg := abacus_hook_gap κ hcell
    have hh := abacus_hook_gap κ hother
    have hp : 0 < hookLength κ (i, j) := by simp [hookLength]
    have hq : 0 < hookLength κ (i, l) := by simp [hookLength]
    have hbead : abacusBead κ j = abacusBead κ l := by omega
    rw [(abacusBead_strictMono κ).injective hbead]
  · intro d hd
    obtain ⟨hdk, j, hj⟩ := Finset.mem_filter.mp hd
    have hlt : d < k := Finset.mem_range.mp hdk
    have hcell : (i, j) ∈ κ := (abacusBead_lt_hole_iff κ i j).mp (by omega)
    have hg := abacus_hook_gap κ hcell
    refine ⟨(i, j), Finset.mem_filter.mpr ⟨YoungDiagram.mk_mem_row_iff.mpr hcell, ?_⟩, ?_⟩
    · omega
    · omega

/-- The next vacancy on the same abacus runner is the first row excluded
by the raising bound for the present row. -/
theorem abacusHole_downRow (κ : YoungDiagram) (k : ℕ) (core : IsCore k κ) (i : ℕ) :
    abacusHole κ (i + k + 1 - shortHookCount κ k i) = abacusHole κ i - (k + 1 : ℤ) := by
  classical
  have hhole : ¬ Occupied κ (abacusHole κ i) :=
    (abacus_not_occupied_iff κ _).mpr ⟨i, rfl⟩
  have hdown : ¬ Occupied κ (abacusHole κ i - (k + 1 : ℤ)) := by
    intro h
    apply hhole
    convert (isCore_iff_abacus_closed κ k).mp core _ h using 1
    ring
  obtain ⟨j, hj⟩ := (abacus_not_occupied_iff κ _).mp hdown
  have hij : i < j := (abacusHole_strictAnti κ).lt_iff_gt.mp (by rw [hj]; omega)
  let C := (Finset.range k).filter fun d : ℕ =>
    ¬ Occupied κ (abacusHole κ i - (d : ℤ) - 1)
  have hc : shortHookCount κ k i + C.card = k := by
    rw [shortHookCount_eq_abacus]
    exact (Finset.card_filter_add_card_filter_not _).trans (Finset.card_range k)
  have hcard : (Finset.Ioo i j).card = C.card := by
    refine Finset.card_bij (fun r _ => (abacusHole κ i - abacusHole κ r - 1).toNat) ?_ ?_ ?_
    · intro r hr
      obtain ⟨hir, hrj⟩ := Finset.mem_Ioo.mp hr
      have h₁ := abacusHole_strictAnti κ hir
      have h₂ := abacusHole_strictAnti κ hrj
      have hindex : ((abacusHole κ i - abacusHole κ r - 1).toNat : ℤ) =
          abacusHole κ i - abacusHole κ r - 1 := Int.toNat_of_nonneg (by omega)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      exact (abacus_not_occupied_iff κ _).mpr ⟨r, by rw [hindex]; omega⟩
    · intro r hr s hs h
      have h₁ := abacusHole_strictAnti κ (Finset.mem_Ioo.mp hr).1
      have h₂ := abacusHole_strictAnti κ (Finset.mem_Ioo.mp hs).1
      exact (abacusHole_strictAnti κ).injective (by omega)
    · intro d hd
      obtain ⟨hdk, hh⟩ := Finset.mem_filter.mp hd
      have hlt := Finset.mem_range.mp hdk
      obtain ⟨r, hr⟩ := (abacus_not_occupied_iff κ _).mp hh
      have h₁ : i < r := (abacusHole_strictAnti κ).lt_iff_gt.mp (by rw [hr]; omega)
      have h₂ : r < j := (abacusHole_strictAnti κ).lt_iff_gt.mp (by rw [hr, hj]; omega)
      exact ⟨r, Finset.mem_Ioo.mpr ⟨h₁, h₂⟩, by rw [hr]; omega⟩
  rw [Nat.card_Ioo] at hcard
  have hidx : i + k + 1 - shortHookCount κ k i = j := by omega
  rwa [hidx]

noncomputable def tailMin (κ : YoungDiagram) (k : ℕ)
    (core : IsCore k κ) (r : Fin (k + 1)) : ℤ :=
  Classical.choose (abacus_residue_tail κ k core r)

theorem tailMin_spec (κ : YoungDiagram) (k : ℕ)
    (core : IsCore k κ) (r : Fin (k + 1)) :
    tailMin κ k core r % (k + 1 : ℤ) = r.val ∧
      ∀ x : ℤ, x % (k + 1 : ℤ) = r.val →
        (Occupied κ x ↔ tailMin κ k core r ≤ x) :=
  (Classical.choose_spec (abacus_residue_tail κ k core r)).1

/-- In particular the tail minima have distinct residues and hence distinct ranks. -/
theorem tailMin_injective (κ : YoungDiagram) (k : ℕ) (core : IsCore k κ) :
    Function.Injective (tailMin κ k core) := by
  intro r s h
  have hr := (tailMin_spec κ k core r).1
  have hs := (tailMin_spec κ k core s).1
  rw [h, hs] at hr
  exact Fin.ext (by omega)

def runner (k : ℕ) (x : ℤ) : Fin (k + 1) :=
  ⟨(x % (k + 1 : ℤ)).toNat, by
    have h := Int.emod_lt_of_pos x (show 0 < (k + 1 : ℤ) by omega)
    omega⟩

theorem runner_val (k : ℕ) (x : ℤ) :
    ((runner k x).val : ℤ) = x % (k + 1 : ℤ) := by
  unfold runner
  dsimp only
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem occupied_iff_tailMin (κ : YoungDiagram) (k : ℕ) (core : IsCore k κ)
    (x : ℤ) : Occupied κ x ↔ tailMin κ k core (runner k x) ≤ x :=
  (tailMin_spec κ k core (runner k x)).2 x (runner_val k x).symm

/-- A row's bounded length is its hole's rank among the tail minima.
Each smaller minimum supplies the unique occupied position of its residue
within the k positions immediately preceding the hole. -/
theorem shortHookCount_eq_tailRank (κ : YoungDiagram) (k : ℕ)
    (core : IsCore k κ) (i : ℕ) :
    shortHookCount κ k i =
      (Finset.univ.filter fun r : Fin (k + 1) =>
        tailMin κ k core r < abacusHole κ i).card := by
  classical
  let y := abacusHole κ i
  let K : ℤ := (k + 1 : ℤ)
  have hK : 0 < K := by dsimp [K]; omega
  have hy : ¬ Occupied κ y :=
    (abacus_not_occupied_iff κ y).mpr ⟨i, rfl⟩
  rw [shortHookCount_eq_abacus]
  refine Finset.card_bij (fun d _ => runner k (y - (d : ℤ) - 1)) ?_ ?_ ?_
  · intro d hd
    obtain ⟨_, hocc⟩ := Finset.mem_filter.mp hd
    have hmin := (occupied_iff_tailMin κ k core _).mp hocc
    change tailMin κ k core (runner k (y - (d : ℤ) - 1)) ≤ y - (d : ℤ) - 1 at hmin
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change tailMin κ k core (runner k (y - (d : ℤ) - 1)) < y
    omega
  · intro a ha b hb he
    have hal := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hbl := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have hm : (y - (a : ℤ) - 1) % K = (y - (b : ℤ) - 1) % K := by
      rw [← runner_val k, ← runner_val k, he]
    have hm' : (y - (y - (a : ℤ) - 1)) % K =
        (y - (y - (b : ℤ) - 1)) % K := by
      rw [Int.sub_emod, Int.sub_emod y (y - (b : ℤ) - 1), hm]
    have ea : y - (y - (a : ℤ) - 1) = (a : ℤ) + 1 := by omega
    have eb : y - (y - (b : ℤ) - 1) = (b : ℤ) + 1 := by omega
    rw [ea, eb, Int.emod_eq_of_lt (by omega) (by dsimp [K]; omega),
      Int.emod_eq_of_lt (by omega) (by dsimp [K]; omega)] at hm'
    omega
  · intro r hr
    let b := tailMin κ k core r
    have hb : b < y := (Finset.mem_filter.mp hr).2
    have hbr : b % K = r.val := (tailMin_spec κ k core r).1
    let δ := (y - b) % K
    have hδ₀ : 0 ≤ δ := Int.emod_nonneg _ hK.ne'
    have hδK : δ < K := Int.emod_lt_of_pos _ hK
    have hδ : 0 < δ := by
      by_contra! hn
      have heq : δ = 0 := by omega
      have hres : y % K = r.val :=
        (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr heq).trans hbr
      exact hy ((tailMin_spec κ k core r).2 y hres |>.mpr hb.le)
    let d := δ.toNat - 1
    have hd : (d : ℤ) + 1 = δ := by dsimp [d]; omega
    have hdk : d < k := by dsimp [K] at hδK; omega
    have hx : y - (d : ℤ) - 1 = b + K * ((y - b) / K) := by
      have hdiv := Int.emod_add_ediv_mul (y - b) K
      rw [mul_comm ((y - b) / K) K] at hdiv
      change δ + K * ((y - b) / K) = y - b at hdiv
      omega
    have hxres : (y - (d : ℤ) - 1) % K = r.val := by
      rw [hx, Int.add_mul_emod_self_left, hbr]
    have hxb : b ≤ y - (d : ℤ) - 1 := by
      rw [hx]
      have hq := Int.ediv_nonneg (show 0 ≤ y - b by omega) hK.le
      have := mul_nonneg hK.le hq
      omega
    refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hdk, ?_⟩, ?_⟩
    · exact (tailMin_spec κ k core r).2 _ hxres |>.mpr hxb
    · apply Fin.ext
      have hv := runner_val k (y - (d : ℤ) - 1)
      rw [hxres] at hv
      omega

noncomputable def sortedTail (κ : YoungDiagram) (k : ℕ)
    (core : IsCore k κ) : Fin (k + 1) ↪o ℤ :=
  (Finset.univ.image (tailMin κ k core)).orderEmbOfFin (by
    rw [Finset.card_image_of_injective _ (tailMin_injective κ k core)]
    simp)

private theorem sortedTail_runner (κ : YoungDiagram) (k : ℕ)
    (core : IsCore k κ) (l : Fin (k + 1)) :
    tailMin κ k core (runner k (sortedTail κ k core l)) = sortedTail κ k core l := by
  have hm : sortedTail κ k core l ∈ Finset.univ.image (tailMin κ k core) :=
    Finset.orderEmbOfFin_mem _ _ _
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hm
  have he : runner k (sortedTail κ k core l) = r := by
    apply Fin.ext
    have hv := runner_val k (sortedTail κ k core l)
    have hrmod : sortedTail κ k core l % (k + 1 : ℤ) = r.val := by
      rw [← hr, (tailMin_spec κ k core r).1]
    exact_mod_cast hv.trans hrmod
  rw [he, hr]

private theorem sortedTail_residue_bijective (κ : YoungDiagram) (k : ℕ)
    (core : IsCore k κ) : Function.Bijective
      (fun l : Fin (k + 1) => runner k (sortedTail κ k core l)) := by
  apply Function.Injective.bijective_of_finite
  intro a b h
  change runner k (sortedTail κ k core a) = runner k (sortedTail κ k core b) at h
  apply (sortedTail κ k core).injective
  rw [← sortedTail_runner κ k core a, ← sortedTail_runner κ k core b, h]

/-- Label the actual runners with their ranks in the increasing list of minima. -/
noncomputable def rankedRunner (κ : YoungDiagram) (k : ℕ)
    (core : IsCore k κ) : Equiv.Perm (Fin (k + 1)) :=
  Equiv.ofBijective _ (sortedTail_residue_bijective κ k core)

theorem rankedRunner_spec (κ : YoungDiagram) (k : ℕ)
    (core : IsCore k κ) (l : Fin (k + 1)) :
    tailMin κ k core (rankedRunner κ k core l) = sortedTail κ k core l :=
  sortedTail_runner κ k core l

/-- A bounded row has more than `l.val` hooks exactly when its hole lies above
 the tail minimum of label `l`. -/
theorem boundedRow_rank_threshold (κ : YoungDiagram) (k : ℕ)
    (core : IsCore k κ) (i : ℕ) (l : Fin (k + 1)) :
    l.val < shortHookCount κ k i ↔ sortedTail κ k core l < abacusHole κ i := by
  classical
  let e := rankedRunner κ k core
  have hc :
      ((Finset.univ : Finset (Fin (k + 1))).filter fun a =>
        sortedTail κ k core a < abacusHole κ i).card =
        ((Finset.univ : Finset (Fin (k + 1))).filter fun r =>
        tailMin κ k core r < abacusHole κ i).card := by
    refine Finset.card_bij (fun a _ => e a) ?_ ?_ ?_
    · intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [rankedRunner_spec κ k core a]
        exact (Finset.mem_filter.mp ha).2⟩
    · intro a _ b _ h
      exact e.injective h
    · intro r hr
      obtain ⟨a, rfl⟩ := e.surjective r
      refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [← rankedRunner_spec κ k core a]
      exact (Finset.mem_filter.mp hr).2
  rw [shortHookCount_eq_tailRank κ k core i, ← hc]
  exact Fin.lt_card_filter_univ_iff_apply_of_imp _ (fun a b h hab =>
    lt_of_le_of_lt ((sortedTail κ k core).monotone h) hab)

/-- Positive row length `l.val+1` is equivalent to a hole strictly between
 adjacent ranked minima. This is the exact interval to count for that digit. -/
theorem boundedRow_rank_interval (κ : YoungDiagram) (k : ℕ)
    (core : IsCore k κ) (i : ℕ) (l : Fin k) :
    shortHookCount κ k i = l.val + 1 ↔
      sortedTail κ k core l.castSucc < abacusHole κ i ∧
      abacusHole κ i < sortedTail κ k core l.succ := by
  have hlow := boundedRow_rank_threshold κ k core i l.castSucc
  have hhigh := boundedRow_rank_threshold κ k core i l.succ
  have hne : abacusHole κ i ≠ sortedTail κ k core l.succ := by
    intro h
    have hocc : Occupied κ (sortedTail κ k core l.succ) := by
      apply (occupied_iff_tailMin κ k core _).mpr
      rw [sortedTail_runner κ k core l.succ]
    exact (abacus_not_occupied_iff κ _).mpr ⟨i, h⟩ hocc
  constructor
  · intro h
    refine ⟨hlow.mp (by simp [h]), lt_of_le_of_ne ?_ hne⟩
    apply le_of_not_gt
    intro hh
    have hn := hhigh.mpr hh
    simp [h] at hn
  · rintro ⟨ha, hb⟩
    have hlo := hlow.mpr ha
    have hhi : ¬ l.succ.val < shortHookCount κ k i := fun h =>
      (not_lt.mpr hb.le) (hhigh.mp h)
    simp only [Fin.val_castSucc, Fin.val_succ] at hlo hhi
    omega

def boundedRows (k : ℕ) (κ : YoungDiagram) : List ℕ :=
  (((List.range (κ.colLen 0)).map (shortHookCount κ k)).filter (0 < ·))

theorem count_rows (m : Multiplicities k) (i : Fin k) :
    (rows m).count (i.val + 1) = m i := by
  classical
  have count (l : List (Fin k)) (hd : l.Nodup) :
      (l.flatMap fun j => List.replicate (m j) (j.val + 1)).count (i.val + 1) =
        if i ∈ l then m i else 0 := by
    induction l with
    | nil => simp
    | cons j l ih =>
      obtain ⟨hj, hl⟩ := List.nodup_cons.mp hd
      rw [List.flatMap_cons, List.count_append, ih hl]
      by_cases h : j = i
      · subst j
        simp [hj]
      · have hval : j.val ≠ i.val := fun he => h (Fin.ext he)
        simp [List.count_replicate, hval, Ne.symm h]
  simpa [rows] using count (List.finRange k).reverse
    (List.nodup_reverse.mpr (List.nodup_finRange k))

theorem shortHookCount_pos_lt_height {κ : YoungDiagram} {i k : ℕ}
    (h : 0 < shortHookCount κ k i) : i < κ.colLen 0 := by
  obtain ⟨⟨a, b⟩, hc⟩ := Finset.card_pos.mp h
  obtain ⟨hc', rfl⟩ := YoungDiagram.mem_row_iff.mp (Finset.mem_filter.mp hc).1
  exact YoungDiagram.mem_iff_lt_colLen.mp (κ.up_left_mem le_rfl (Nat.zero_le b) hc')

private theorem shortHookCount_antitone (κ : YoungDiagram) (core : IsCore k κ) :
    Antitone (shortHookCount κ k) := by
  classical
  intro i j hij
  rw [shortHookCount_eq_tailRank κ k core i, shortHookCount_eq_tailRank κ k core j]
  apply Finset.card_le_card
  intro l hl
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (Finset.mem_filter.mp hl).2.trans_le ((abacusHole_strictAnti κ).antitone hij)⟩

private theorem shortHookCount_pos_of_lt_height (κ : YoungDiagram) (hk : 0 < k)
    (core : IsCore k κ) {i : ℕ} (hi : i < κ.colLen 0) :
    0 < shortHookCount κ k i := by
  let b := κ.colLen 0 - 1
  let j := κ.rowLen b - 1
  have hb : b < κ.colLen 0 := by dsimp [b]; omega
  have h0 : (b, 0) ∈ κ := YoungDiagram.mem_iff_lt_colLen.mpr hb
  have hrow := YoungDiagram.mem_iff_lt_rowLen.mp h0
  have hc : (b, j) ∈ κ := YoungDiagram.mem_iff_lt_rowLen.mpr (by dsimp [j]; omega)
  have hl := YoungDiagram.mem_iff_lt_colLen.mp hc
  have hcol := κ.colLen_anti 0 j (Nat.zero_le j)
  have hone : hookLength κ (b, j) = 1 := by
    unfold hookLength
    dsimp [b, j] at *
    omega
  have hs : 0 < shortHookCount κ k b := by
    apply Finset.card_pos.mpr
    exact ⟨(b, j), Finset.mem_filter.mpr ⟨YoungDiagram.mk_mem_row_iff.mpr hc, hone ▸ hk⟩⟩
  exact hs.trans_le (shortHookCount_antitone κ core (by dsimp [b]; omega))

private theorem boundedRows_eq_map_shortHookCount (κ : YoungDiagram) (hk : 0 < k)
    (core : IsCore k κ) :
    boundedRows k κ = (List.range (κ.colLen 0)).map (shortHookCount κ k) := by
  unfold boundedRows
  apply List.filter_eq_self.mpr
  intro n hn
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
  exact decide_eq_true (shortHookCount_pos_of_lt_height κ hk core (List.mem_range.mp hi))

theorem boundedRows_length (κ : YoungDiagram) (hk : 0 < k) (core : IsCore k κ) :
    (boundedRows k κ).length = κ.colLen 0 := by
  rw [boundedRows_eq_map_shortHookCount κ hk core, List.length_map, List.length_range]

theorem boundedRows_get (κ : YoungDiagram) (hk : 0 < k) (core : IsCore k κ)
    (i : Fin (boundedRows k κ).length) :
    (boundedRows k κ).get i = shortHookCount κ k i.val := by
  match κ, boundedRows k κ, boundedRows_eq_map_shortHookCount κ hk core, i with
  | κ, _, rfl, ⟨i, hi⟩ =>
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]

private theorem abacusHole_eq_of_boundedRows_eq (κ τ : YoungDiagram) (hk : 0 < k)
    (hκ : IsCore k κ) (hτ : IsCore k τ) (hrows : boundedRows k κ = boundedRows k τ)
    (i : ℕ) : abacusHole κ i = abacusHole τ i := by
  classical
  have hheight : κ.colLen 0 = τ.colLen 0 := by
    rw [← boundedRows_length κ hk hκ, ← boundedRows_length τ hk hτ, hrows]
  have hbound (j : ℕ) (hj : j < κ.colLen 0) :
      shortHookCount κ k j = shortHookCount τ k j := by
    have hh : j < (boundedRows k κ).length := by rwa [boundedRows_length κ hk hκ]
    have hτj : j < (boundedRows k τ).length := hrows ▸ hh
    have he := congrArg (fun L : List ℕ => L[j]?) hrows
    rw [List.getElem?_eq_getElem hh, List.getElem?_eq_getElem hτj, Option.some.injEq] at he
    change (boundedRows k κ).get ⟨j, hh⟩ = (boundedRows k τ).get ⟨j, hτj⟩ at he
    rwa [boundedRows_get κ hk hκ, boundedRows_get τ hk hτ] at he
  generalize hm : κ.colLen 0 - i = N
  induction N using Nat.strong_induction_on generalizing i with
  | h N ih =>
    by_cases hi : i < κ.colLen 0
    · let j := i + k + 1 - shortHookCount κ k i
      have hle : shortHookCount κ k i ≤ k := by
        rw [shortHookCount_eq_abacus]
        exact (Finset.card_filter_le _ _).trans (Finset.card_range k).le
      have hij : i < j := by dsimp [j]; omega
      have hdown := ih (κ.colLen 0 - j) (by omega) j rfl
      have hleft := abacusHole_downRow κ k hκ i
      have hright := abacusHole_downRow τ k hτ i
      rw [← hbound i hi] at hright
      change abacusHole κ j = _ at hleft
      change abacusHole τ j = _ at hright
      omega
    · rw [abacusHole_of_ge_height κ (Nat.le_of_not_gt hi),
        abacusHole_of_ge_height τ (hheight ▸ Nat.le_of_not_gt hi)]

theorem core_eq_of_boundedRows_eq (κ τ : YoungDiagram) (hk : 0 < k)
    (hκ : IsCore k κ) (hτ : IsCore k τ) (hrows : boundedRows k κ = boundedRows k τ) : κ = τ := by
  have hlen (i : ℕ) : κ.rowLen i = τ.rowLen i := by
    have h := abacusHole_eq_of_boundedRows_eq κ τ hk hκ hτ hrows i
    unfold abacusHole at h
    omega
  apply SetLike.ext
  rintro ⟨i, j⟩
  change (i, j) ∈ κ ↔ (i, j) ∈ τ
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, hlen]

theorem boundedRows_count_at_height (κ : YoungDiagram) (height p : ℕ)
    (hp : 0 < p) (hh : κ.colLen 0 ≤ height) :
    (boundedRows k κ).count p =
      ((Finset.range height).filter fun i => shortHookCount κ k i = p).card := by
  classical
  rw [boundedRows, List.count_filter (by simp [hp]), List.count_eq_countP,
    List.countP_map, List.countP_eq_length_filter]
  let indices := (List.range (κ.colLen 0)).filter (fun j => shortHookCount κ k j == p)
  change indices.length = _
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ (List.nodup_range))]
  congr 1
  ext j
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq,
    Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => ⟨h.1.trans_le hh, h.2⟩, fun h =>
    ⟨shortHookCount_pos_lt_height (h.2.symm ▸ hp), h.2⟩⟩

theorem boundedRows_count (κ : YoungDiagram) (core : IsCore k κ)
    (m : Multiplicities k) (hm : boundedRows k κ = rows m) (i : Fin k) :
    m i = ((Finset.range (κ.colLen 0)).filter fun j =>
      sortedTail κ k core i.castSucc < abacusHole κ j ∧
      abacusHole κ j < sortedTail κ k core i.succ).card := by
  classical
  rw [← count_rows m i, ← hm, boundedRows_count_at_height κ _ _ (by omega) le_rfl]
  congr 1
  ext j
  simp [boundedRow_rank_interval κ k core j i]

theorem card_range_residue (gap period residue : ℕ) (hp : 0 < period)
    (hr : residue < period) :
    ((Finset.range gap).filter fun t => t % period = residue).card =
      gap / period + if residue < gap % period then 1 else 0 := by
  let q := gap / period
  let d := gap % period
  have hd : d < period := Nat.mod_lt _ hp
  have hg : period * q + d = gap := Nat.div_add_mod gap period
  let limit := q + if residue < d then 1 else 0
  have hcut (n : ℕ) : period * n + residue < gap ↔ n < limit := by
    have hbefore (hn : n < q) : period * n + residue < gap := by
      have hmul := Nat.mul_le_mul_left period (show n + 1 ≤ q by omega)
      rw [Nat.mul_succ] at hmul
      omega
    have hafter (hn : q < n) : gap ≤ period * n + residue := by
      have hmul := Nat.mul_le_mul_left period (show q + 1 ≤ n by omega)
      rw [Nat.mul_succ] at hmul
      omega
    rcases lt_trichotomy n q with hn | rfl | hn
    · simp [hbefore hn, show n < limit from lt_of_lt_of_le hn (Nat.le_add_right ..)]
    · by_cases h : residue < d <;> simp [limit, h, ← hg]
    · have hh : limit ≤ n := by
        dsimp [limit]
        split <;> omega
      simp [not_lt.mpr (hafter hn), not_lt.mpr hh]
  change _ = limit
  rw [← Finset.card_range limit]
  symm
  refine Finset.card_bij (fun n _ => period * n + residue) ?_ ?_ ?_
  · intro n hn
    simp [Nat.mod_eq_of_lt hr, hcut, Finset.mem_range.mp hn]
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hp (by omega)
  · intro t ht
    obtain ⟨ht, hmod⟩ := Finset.mem_filter.mp ht
    have ht' : period * (t / period) + residue = t := by
      rw [← hmod, Nat.div_add_mod]
    exact ⟨t / period, Finset.mem_range.mpr ((hcut _).mp (ht'.trans_lt (Finset.mem_range.mp ht))), ht'⟩

end D5.S3.Combinatorics.Partitions.KPlancherelComplement
