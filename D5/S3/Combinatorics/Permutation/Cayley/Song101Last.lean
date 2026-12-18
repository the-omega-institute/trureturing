/- GID: D5/S3/Combinatorics/Permutation/Cayley/Song101Last
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Permutation/Cayley/Song101Last
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Last-position equivalence and exact-block convolution for 1112 avoidance. -/

module

public import D5.S3.Combinatorics.Permutation.Cayley.MaximumAvoidanceRefutation
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sigma

/-!
# The exact-rank last-position decomposition for 1112

The two branches in Song, arXiv:2612.04388v1, Lemma 6.1 and Proposition 6.2.
-/

namespace D5.S3.Combinatorics.Permutation.Cayley.Song101Last

open MaximumAvoidanceRefutation
open Finset
set_option autoImplicit false

/-- The native zero-based pattern for 1112. -/
@[expose] public def word1112 : Fin 4 → Fin 2 := ![0, 0, 0, 1]

@[expose] public def pattern1112 : CayleyWord 4 := ⟨2, word1112, by decide⟩

public theorem contains_1112_iff {n k : ℕ} (w : Fin n → Fin k) :
    Contains pattern1112.2.1 w ↔
      ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ w a = w b ∧ w b = w c ∧ w c < w d := by
  constructor
  · rintro ⟨pos, hpos, hw⟩
    exact ⟨pos 0, pos 1, pos 2, pos 3, hpos (by decide), hpos (by decide),
      hpos (by decide), (hw 0 1 (by decide)).2.mpr rfl,
      (hw 1 2 (by decide)).2.mpr rfl, (hw 2 3 (by decide)).1.mpr (by decide)⟩
  · rintro ⟨a, b, c, d, hab, hbc, hcd, he, hf, hl⟩
    refine ⟨![a, b, c, d], ?_, ?_⟩
    · apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i <;> assumption
    · intro i j hij
      fin_cases i <;> fin_cases j <;> (simp [pattern1112, word1112] at *; all_goals grind)

/-- Every block of the word has at most two positions. -/
@[expose] public def SmallBlocks {n k : ℕ} (w : Fin n → Fin k) : Prop :=
  ∀ a : Fin k, ((univ : Finset (Fin n)).filter fun i => w i = a).card ≤ 2

private theorem smallBlocks_iff {n k : ℕ} (w : Fin n → Fin k) :
    SmallBlocks w ↔ ∀ i j l, i < j → j < l → w i = w j → w j ≠ w l := by
  classical
  constructor
  · intro h i j l hij hjl he hf
    have hsub : ({i, j, l} : Finset (Fin n)) ⊆ univ.filter (fun x => w x = w j) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [he, hf]
    have hc := card_le_card hsub
    have hs := h (w j)
    have hcard : ({i, j, l} : Finset (Fin n)).card = 3 := by
      simp [card_insert_of_notMem, ne_of_lt hij, ne_of_lt hjl, ne_of_lt (hij.trans hjl)]
    omega
  · intro h a
    by_contra hn
    let s := (univ : Finset (Fin n)).filter fun i => w i = a
    have hs : 3 ≤ s.card := by
      change ¬ s.card ≤ 2 at hn
      omega
    let e : Fin s.card ↪o Fin n := s.orderEmbOfFin rfl
    let i : Fin s.card := ⟨0, by omega⟩
    let j : Fin s.card := ⟨1, by omega⟩
    let l : Fin s.card := ⟨2, by omega⟩
    have hm (t : Fin s.card) : w (e t) = a := (mem_filter.mp (s.orderEmbOfFin_mem rfl t)).2
    exact h (e i) (e j) (e l) (e.strictMono (show 0 < 1 from by decide))
      (e.strictMono (show 1 < 2 from by decide)) ((hm i).trans (hm j).symm) ((hm j).trans (hm l).symm)

/-- Positions in a chosen set, enumerated in their inherited order. -/
noncomputable def positions {n : ℕ} (S : Finset (Fin n)) : Fin S.card ≃o S :=
  S.orderIsoOfFin rfl

private theorem pos_lt_iff {n : ℕ} (S : Finset (Fin n)) (i j : Fin S.card) :
    (positions S i).val < (positions S j).val ↔ i < j :=
  (positions S).lt_iff_lt

private theorem last_lt_impossible {n : ℕ} {i : Fin (n+1)} : ¬ Fin.last n < i := by
  exact not_lt_of_ge (Fin.le_last i)

private theorem old_of_ne_last {n : ℕ} {i : Fin (n+1)} (hi : i ≠ Fin.last n) :
    ∃ j : Fin n, j.castSucc = i := by
  refine ⟨⟨i.val, ?_⟩, Fin.ext rfl⟩
  have h := i.isLt
  have hne : i.val ≠ n := fun he => hi (Fin.ext he)
  omega

/-- The unshifted restriction of the old positions to one side of the mask. -/
noncomputable def readSide {n k : ℕ} (S : Finset (Fin n)) (w : Fin (n+1) → Fin k)
    (lo len : ℕ)
    (hlo : ∀ j ∈ S, lo ≤ (w j.castSucc).val)
    (hhi : ∀ j ∈ S, (w j.castSucc).val < lo + len) :
    Fin S.card → Fin len := fun i =>
  ⟨(w (positions S i).val.castSucc).val - lo, by
    have h := hhi _ (positions S i).prop
    have hl := hlo _ (positions S i).prop
    omega⟩

private theorem readSide_val {n k : ℕ} (S : Finset (Fin n)) (w : Fin (n+1) → Fin k)
    {lo len : ℕ} (hlo : ∀ j ∈ S, lo ≤ (w j.castSucc).val)
    (hhi : ∀ j ∈ S, (w j.castSucc).val < lo + len) (i : Fin S.card) :
    (readSide S w lo len hlo hhi i).val + lo = (w (positions S i).val.castSucc).val := by
  have h := hlo _ (positions S i).prop
  change _ - _ + _ = _
  omega

/-- On either last-letter branch, avoidance is exactly the block bound on
the lower side and avoidance on the remaining upper side. -/
theorem avoids_readSides_iff {n k b : ℕ} (w : Fin (n+1) → Fin k)
    (a : Fin k) (hlast : w (Fin.last n) = a) (S : Finset (Fin n))
    (hb₀ : a.val ≤ b) (hb₁ : b ≤ k)
    (hp : ∀ j ∈ S, (w j.castSucc).val < a.val)
    (ht : ∀ j ∈ Sᶜ, b ≤ (w j.castSucc).val) :
    ¬ Contains pattern1112.2.1 w ↔
      SmallBlocks (readSide S w 0 a.val (fun _ _ => Nat.zero_le _) (by simpa using hp)) ∧
      ¬ Contains pattern1112.2.1
        (readSide Sᶜ w b (k-b) ht (fun j _ => by have := (w j.castSucc).isLt; omega)) := by
  classical
  let p := readSide S w 0 a.val (fun _ _ => Nat.zero_le _) (by simpa using hp)
  let t := readSide Sᶜ w b (k-b) ht (fun j _ => by have := (w j.castSucc).isLt; omega)
  change _ ↔ SmallBlocks p ∧ ¬ Contains pattern1112.2.1 t
  rw [contains_1112_iff, contains_1112_iff, smallBlocks_iff]
  have pval (i : Fin S.card) :
      (p i).val = (w (positions S i).val.castSucc).val := by rfl
  have tval (i : Fin (Sᶜ : Finset (Fin n)).card) :
      (t i).val + b = (w (positions Sᶜ i).val.castSucc).val := readSide_val _ _ _ _ _
  constructor
  · intro hw
    constructor
    · intro i j l hij hjl he hf
      apply hw
      refine ⟨_, _, _, Fin.last n, ?_, ?_, Fin.castSucc_lt_last _,
        Fin.ext ((pval i).symm.trans ((congrArg Fin.val he).trans (pval j))),
        Fin.ext ((pval j).symm.trans ((congrArg Fin.val hf).trans (pval l))), ?_⟩
      · exact Fin.castSucc_lt_castSucc_iff.mpr ((pos_lt_iff S i j).mpr hij)
      · exact Fin.castSucc_lt_castSucc_iff.mpr ((pos_lt_iff S j l).mpr hjl)
      · rw [hlast]
        exact hp _ (positions S l).prop
    · rintro ⟨i, j, l, d, hij, hjl, hld, he, hf, hg⟩
      apply hw
      refine ⟨(positions Sᶜ i).val.castSucc, (positions Sᶜ j).val.castSucc,
        (positions Sᶜ l).val.castSucc, (positions Sᶜ d).val.castSucc, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact Fin.castSucc_lt_castSucc_iff.mpr ((pos_lt_iff Sᶜ i j).mpr hij)
      · exact Fin.castSucc_lt_castSucc_iff.mpr ((pos_lt_iff Sᶜ j l).mpr hjl)
      · exact Fin.castSucc_lt_castSucc_iff.mpr ((pos_lt_iff Sᶜ l d).mpr hld)
      · apply Fin.ext
        rw [← tval i, ← tval j, he]
      · apply Fin.ext
        rw [← tval j, ← tval l, hf]
      · change (t l).val < (t d).val at hg
        change (w (positions Sᶜ l).val.castSucc).val < (w (positions Sᶜ d).val.castSucc).val
        rw [← tval l, ← tval d]
        omega
  · rintro ⟨hp', ht'⟩ ⟨i, j, l, d, hij, hjl, hld, he, hf, hg⟩
    obtain ⟨i', rfl⟩ := old_of_ne_last (i := i) (fun h => last_lt_impossible (h ▸ hij))
    obtain ⟨j', rfl⟩ := old_of_ne_last (i := j) (fun h => last_lt_impossible (h ▸ hjl))
    obtain ⟨l', rfl⟩ := old_of_ne_last (i := l) (fun h => last_lt_impossible (h ▸ hld))
    have low (x : Fin n) : x ∈ S ↔ w x.castSucc < a := by
      constructor
      · exact hp x
      · intro hx
        by_contra hm
        have h := ht x (mem_compl.mpr hm)
        change _ < _ at hx
        omega
    by_cases hlow : i' ∈ S
    · have hlowJ : j' ∈ S := (low _).mpr (he ▸ (low _).mp hlow)
      have hlowL : l' ∈ S := (low _).mpr (hf ▸ (low _).mp hlowJ)
      let I := (positions S).symm ⟨i', hlow⟩
      let J := (positions S).symm ⟨j', hlowJ⟩
      let L := (positions S).symm ⟨l', hlowL⟩
      have hI : positions S I = ⟨i', hlow⟩ := (positions S).apply_symm_apply _
      have hJ : positions S J = ⟨j', hlowJ⟩ := (positions S).apply_symm_apply _
      have hL : positions S L = ⟨l', hlowL⟩ := (positions S).apply_symm_apply _
      apply hp' I J L
      · apply (pos_lt_iff S I J).mp
        rw [hI, hJ]
        exact Fin.castSucc_lt_castSucc_iff.mp hij
      · apply (pos_lt_iff S J L).mp
        rw [hJ, hL]
        exact Fin.castSucc_lt_castSucc_iff.mp hjl
      · apply Fin.ext
        rw [pval, pval, hI, hJ]
        exact congrArg Fin.val he
      · apply Fin.ext
        rw [pval, pval, hJ, hL]
        exact congrArg Fin.val hf
    · have hhighI : b ≤ (w i'.castSucc).val := ht _ (mem_compl.mpr hlow)
      have hhighJ : b ≤ (w j'.castSucc).val := he ▸ hhighI
      have hhighL : b ≤ (w l'.castSucc).val := hf ▸ hhighJ
      have hhighD : b < (w d).val := lt_of_le_of_lt hhighL hg
      obtain ⟨d', rfl⟩ := old_of_ne_last (i := d) (fun h => by rw [h, hlast] at hhighD; omega)
      have high (x : Fin n) (hx : b ≤ (w x.castSucc).val) : x ∈ Sᶜ :=
        mem_compl.mpr fun hm => by have := hp _ hm; omega
      let I := (positions Sᶜ).symm ⟨i', high _ hhighI⟩
      let J := (positions Sᶜ).symm ⟨j', high _ hhighJ⟩
      let L := (positions Sᶜ).symm ⟨l', high _ hhighL⟩
      let D := (positions Sᶜ).symm ⟨d', high _ hhighD.le⟩
      have hI : positions Sᶜ I = ⟨i', high _ hhighI⟩ := (positions Sᶜ).apply_symm_apply _
      have hJ : positions Sᶜ J = ⟨j', high _ hhighJ⟩ := (positions Sᶜ).apply_symm_apply _
      have hL : positions Sᶜ L = ⟨l', high _ hhighL⟩ := (positions Sᶜ).apply_symm_apply _
      have hD : positions Sᶜ D = ⟨d', high _ hhighD.le⟩ := (positions Sᶜ).apply_symm_apply _
      apply ht'
      refine ⟨I, J, L, D, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · apply (pos_lt_iff Sᶜ I J).mp
        rw [hI, hJ]
        exact Fin.castSucc_lt_castSucc_iff.mp hij
      · apply (pos_lt_iff Sᶜ J L).mp
        rw [hJ, hL]
        exact Fin.castSucc_lt_castSucc_iff.mp hjl
      · apply (pos_lt_iff Sᶜ L D).mp
        rw [hL, hD]
        exact Fin.castSucc_lt_castSucc_iff.mp hld
      · apply Fin.ext
        have h₁ := tval I
        have h₂ := tval J
        rw [hI] at h₁
        change _ = (w i'.castSucc).val at h₁
        rw [hJ] at h₂
        change _ = (w j'.castSucc).val at h₂
        have h₃ := congrArg Fin.val he
        omega
      · apply Fin.ext
        have h₁ := tval J
        have h₂ := tval L
        rw [hJ] at h₁
        change _ = (w j'.castSucc).val at h₁
        rw [hL] at h₂
        change _ = (w l'.castSucc).val at h₂
        have h₃ := congrArg Fin.val hf
        omega
      · change (t L).val < (t D).val
        have h₁ := tval L
        have h₂ := tval D
        rw [hL] at h₁
        change _ = (w l'.castSucc).val at h₁
        rw [hD] at h₂
        change _ = (w d'.castSucc).val at h₂
        change (w l'.castSucc).val < (w d'.castSucc).val at hg
        omega

/-- The two types carry exact alphabet sizes, including grade zero. -/
public abbrev SmallWord (n k : ℕ) := {w : RankedWord n k // SmallBlocks w.val}

public abbrev Avoid1112 (n k : ℕ) := {w : RankedWord n k // ¬ Contains pattern1112.2.1 w.val}

private theorem cut_le {k b : ℕ} (a : Fin k) (hb : b = a.val ∨ b = a.val + 1) : b ≤ k := by
  have := a.isLt
  omega

private theorem cut_ge {k b : ℕ} (a : Fin k) (hb : b = a.val ∨ b = a.val + 1) : a.val ≤ b := by
  omega

/-- Reinsert the last position and shift the upper alphabet by `b`. -/
noncomputable def assemble {n k b : ℕ} (a : Fin k) (hb : b = a.val ∨ b = a.val + 1)
    (S : Finset (Fin n)) (p : Fin S.card → Fin a.val)
    (t : Fin (Sᶜ : Finset (Fin n)).card → Fin (k-b)) : Fin (n+1) → Fin k :=
  Fin.lastCases a fun j =>
    if hj : j ∈ S then
      ⟨(p ((positions S).symm ⟨j, hj⟩)).val, lt_trans (Fin.isLt _) a.isLt⟩
    else
      ⟨b + (t ((positions Sᶜ).symm ⟨j, mem_compl.mpr hj⟩)).val, by
        have ht := (t ((positions Sᶜ).symm ⟨j, mem_compl.mpr hj⟩)).isLt
        have := cut_le a hb
        omega⟩

@[simp] private theorem assemble_last {n k b : ℕ} (a : Fin k)
    (hb : b = a.val ∨ b = a.val + 1) (S : Finset (Fin n)) (p t) :
    assemble a hb S p t (Fin.last n) = a := by
  simp [assemble]

private theorem assemble_left {n k b : ℕ} (a : Fin k)
    (hb : b = a.val ∨ b = a.val + 1) (S : Finset (Fin n)) (p t)
    (j : Fin n) (hj : j ∈ S) :
    (assemble a hb S p t j.castSucc).val = (p ((positions S).symm ⟨j, hj⟩)).val := by
  simp [assemble, hj]

private theorem assemble_right {n k b : ℕ} (a : Fin k)
    (hb : b = a.val ∨ b = a.val + 1) (S : Finset (Fin n)) (p t)
    (j : Fin n) (hj : j ∈ Sᶜ) :
    (assemble a hb S p t j.castSucc).val =
      b + (t ((positions Sᶜ).symm ⟨j, hj⟩)).val := by
  simp [assemble, mem_compl.mp hj]

/-- The old positions with letter strictly below the last letter. -/
def lowerPositions {n k : ℕ} (w : Fin (n+1) → Fin k) : Finset (Fin n) :=
  univ.filter fun j => w j.castSucc < w (Fin.last n)

/-- The last block survives deletion of the last position. -/
public def LastHasMate {n k : ℕ} (w : Fin (n+1) → Fin k) : Prop :=
  ∃ j : Fin n, w j.castSucc = w (Fin.last n)

/-- Both grades are fixed by the last letter and by the choice of branch.
The lower grade is `a.val` and the upper grade is `k-b`. -/
public abbrev Parts {k : ℕ} (n : ℕ) (a : Fin k) (b : ℕ) :=
  Σ S : Finset (Fin n), SmallWord S.card a.val × Avoid1112 (Sᶜ : Finset (Fin n)).card (k-b)

public abbrev LastFiber {k : ℕ} (n : ℕ) (a : Fin k) (b : ℕ) :=
  {w : Avoid1112 (n+1) k // w.val.val (Fin.last n) = a ∧ (LastHasMate w.val.val ↔ b = a.val)}

private theorem assemble_lowerPositions {n k b : ℕ} (a : Fin k)
    (hb : b = a.val ∨ b = a.val + 1) (S : Finset (Fin n)) (p t) :
    lowerPositions (assemble a hb S p t) = S := by
  ext j
  simp only [lowerPositions, mem_filter, mem_univ, true_and, assemble_last]
  by_cases hj : j ∈ S
  · simp only [hj, iff_true]
    change (assemble a hb S p t j.castSucc).val < a.val
    rw [assemble_left a hb S p t j hj]
    exact Fin.isLt _
  · simp only [hj, iff_false]
    change ¬ (assemble a hb S p t j.castSucc).val < a.val
    rw [assemble_right a hb S p t j (mem_compl.mpr hj)]
    have := cut_ge a hb
    omega

private theorem survives_iff {n k b : ℕ} (a : Fin k)
    (hb : b = a.val ∨ b = a.val + 1) (S : Finset (Fin n)) (p t)
    (hs : Function.Surjective t) :
    LastHasMate (assemble a hb S p t) ↔ b = a.val := by
  constructor
  · rintro ⟨j, hj⟩
    have he : (assemble a hb S p t j.castSucc).val = a.val := by
      simpa only [assemble_last] using congrArg Fin.val hj
    by_cases hm : j ∈ S
    · rw [assemble_left a hb S p t j hm] at he
      have := (p ((positions S).symm ⟨j, hm⟩)).isLt
      omega
    · rw [assemble_right a hb S p t j (mem_compl.mpr hm)] at he
      have := cut_ge a hb
      omega
  · intro he
    let z : Fin (k-b) := ⟨0, by have := a.isLt; omega⟩
    obtain ⟨i, hi⟩ := hs z
    refine ⟨(positions Sᶜ i).val, ?_⟩
    rw [assemble_last]
    apply Fin.ext
    rw [assemble_right a hb S p t _ (positions Sᶜ i).prop]
    have H := (positions Sᶜ).symm_apply_apply i
    rw [show (positions Sᶜ).symm ⟨(positions Sᶜ i).val, (positions Sᶜ i).prop⟩ = i from H, hi]
    simpa [z] using he

private theorem assemble_surjective {n k b : ℕ} (a : Fin k)
    (hb : b = a.val ∨ b = a.val + 1) (S : Finset (Fin n)) (p t)
    (hp : Function.Surjective p) (ht : Function.Surjective t) :
    Function.Surjective (assemble a hb S p t) := by
  intro c
  by_cases hc : c = a
  · exact ⟨Fin.last n, (assemble_last ..).trans hc.symm⟩
  by_cases hl : c < a
  · obtain ⟨i, hi⟩ := hp ⟨c.val, hl⟩
    refine ⟨(positions S i).val.castSucc, Fin.ext ?_⟩
    rw [assemble_left a hb S p t _ (positions S i).prop]
    have H := (positions S).symm_apply_apply i
    rw [show (positions S).symm ⟨(positions S i).val, (positions S i).prop⟩ = i from H, hi]
  · have hlt : a.val < c.val := Fin.lt_def.mp (lt_of_le_of_ne (le_of_not_gt hl) (Ne.symm hc))
    let z : Fin (k-b) := ⟨c.val-b, by have := c.isLt; omega⟩
    obtain ⟨i, hi⟩ := ht z
    refine ⟨(positions Sᶜ i).val.castSucc, Fin.ext ?_⟩
    rw [assemble_right a hb S p t _ (positions Sᶜ i).prop]
    have H := (positions Sᶜ).symm_apply_apply i
    rw [show (positions Sᶜ).symm ⟨(positions Sᶜ i).val, (positions Sᶜ i).prop⟩ = i from H, hi]
    change b + (c.val - b) = c.val
    omega

private theorem assemble_avoids {n k b : ℕ} (a : Fin k)
    (hb : b = a.val ∨ b = a.val + 1) (S : Finset (Fin n)) (p t)
    (hp : SmallBlocks p) (ht : ¬ Contains pattern1112.2.1 t) :
    ¬ Contains pattern1112.2.1 (assemble a hb S p t) := by
  let w := assemble a hb S p t
  have hw : w (Fin.last n) = a := assemble_last ..
  have hl : ∀ j ∈ S, (w j.castSucc).val < a.val := by
    intro j hj
    rw [assemble_left a hb S p t j hj]
    exact Fin.isLt _
  have hr : ∀ j ∈ Sᶜ, b ≤ (w j.castSucc).val := by
    intro j hj
    rw [assemble_right a hb S p t j hj]
    omega
  apply (avoids_readSides_iff w a hw S (cut_ge a hb) (cut_le a hb) hl hr).mpr
  constructor
  · convert hp using 1
    funext i
    apply Fin.ext
    change (w (positions S i).val.castSucc).val = (p i).val
    rw [assemble_left a hb S p t _ (positions S i).prop]
    have H := (positions S).symm_apply_apply i
    rw [show (positions S).symm ⟨(positions S i).val, (positions S i).prop⟩ = i from H]
  · convert ht using 2
    funext i
    apply Fin.ext
    change (w (positions Sᶜ i).val.castSucc).val - b = (t i).val
    rw [assemble_right a hb S p t _ (positions Sᶜ i).prop]
    have H := (positions Sᶜ).symm_apply_apply i
    rw [show (positions Sᶜ).symm ⟨(positions Sᶜ i).val, (positions Sᶜ i).prop⟩ = i from H]
    omega

private noncomputable def pack {n k b : ℕ} (a : Fin k)
    (hb : b = a.val ∨ b = a.val + 1) (x : Parts n a b) : LastFiber n a b :=
  ⟨⟨⟨assemble a hb x.1 x.2.1.val.val x.2.2.val.val,
      assemble_surjective a hb x.1 _ _ x.2.1.val.prop x.2.2.val.prop⟩,
    assemble_avoids a hb x.1 _ _ x.2.1.prop x.2.2.prop⟩,
    assemble_last a hb _ _ _, survives_iff a hb x.1 _ _ x.2.2.val.prop⟩

private theorem side_val_at {n k : ℕ} (w : Fin (n+1) → Fin k) (S : Finset (Fin n))
    {lo len : ℕ} (hlo : ∀ j ∈ S, lo ≤ (w j.castSucc).val)
    (hhi : ∀ j ∈ S, (w j.castSucc).val < lo + len)
    (j : Fin n) (hj : j ∈ S) :
    (readSide S w lo len hlo hhi ((positions S).symm ⟨j, hj⟩)).val + lo =
      (w j.castSucc).val := by
  rw [readSide_val, (positions S).apply_symm_apply]

private theorem side_surjective {n k : ℕ} (w : Fin (n+1) → Fin k) (S : Finset (Fin n))
    {lo len : ℕ} (hlo : ∀ j ∈ S, lo ≤ (w j.castSucc).val)
    (hhi : ∀ j ∈ S, (w j.castSucc).val < lo + len)
    (hcover : ∀ c : Fin len, ∃ j ∈ S, (w j.castSucc).val = c.val + lo) :
    Function.Surjective (readSide S w lo len hlo hhi) := by
  intro c
  obtain ⟨j, hj, hval⟩ := hcover c
  refine ⟨(positions S).symm ⟨j, hj⟩, Fin.ext ?_⟩
  have hv := side_val_at w S hlo hhi j hj
  omega

private theorem mem_lowerPositions {n k : ℕ} (w : Fin (n+1) → Fin k) (j : Fin n) :
    j ∈ lowerPositions w ↔ w j.castSucc < w (Fin.last n) := by
  simp [lowerPositions]

private theorem old_covers {n k b : ℕ} (a : Fin k) (x : LastFiber n a b)
    (c : Fin k) (h : c ≠ a ∨ b = a.val) : ∃ j : Fin n, x.val.val.val j.castSucc = c := by
  obtain ⟨i, hi⟩ := x.val.val.prop c
  by_cases hlast : i = Fin.last n
  · have hc : c = a := hi.symm.trans (hlast ▸ x.prop.1 : x.val.val.val i = a)
    rcases h with hn | hb
    · exact (hn hc).elim
    · obtain ⟨j, hj⟩ := x.prop.2.mpr hb
      exact ⟨j, hj.trans (x.prop.1.trans hc.symm)⟩
  · obtain ⟨j, rfl⟩ := old_of_ne_last hlast
    exact ⟨j, hi⟩

private theorem upper_bound {n k b : ℕ} (a : Fin k) (hb : b = a.val ∨ b = a.val + 1)
    (x : LastFiber n a b) :
    ∀ j ∈ (lowerPositions x.val.val.val)ᶜ, b ≤ (x.val.val.val j.castSucc).val := by
  intro j hj
  have hle : a ≤ x.val.val.val j.castSucc := by
    apply le_of_not_gt
    intro h
    exact (mem_compl.mp hj) ((mem_lowerPositions _ _).mpr (x.prop.1.symm ▸ h))
  rcases hb with h | h
  · exact h.le.trans (Fin.le_def.mp hle)
  · have hn : x.val.val.val j.castSucc ≠ a := by
      intro he
      have hmate : LastHasMate x.val.val.val := ⟨j, he.trans x.prop.1.symm⟩
      have hh := x.prop.2.mp hmate
      omega
    have hlt : a < x.val.val.val j.castSucc := lt_of_le_of_ne hle (Ne.symm hn)
    change a.val < (x.val.val.val j.castSucc).val at hlt
    omega

private noncomputable def unpack {n k b : ℕ} (a : Fin k)
    (hb : b = a.val ∨ b = a.val + 1) (x : LastFiber n a b) : Parts n a b := by
  let w := x.val.val.val
  let S := lowerPositions w
  have hlo : ∀ j ∈ S, (w j.castSucc).val < a.val := by
    intro j hj
    have hm := (mem_lowerPositions w j).mp hj
    exact x.prop.1 ▸ hm
  have hhi : ∀ j ∈ Sᶜ, b ≤ (w j.castSucc).val := upper_bound a hb x
  have hk := cut_le a hb
  have hup : ∀ j ∈ Sᶜ, (w j.castSucc).val < b+(k-b) := by
    intro j _
    have := (w j.castSucc).isLt
    omega
  let p := readSide S w 0 a.val (fun _ _ => Nat.zero_le _) (by simpa using hlo)
  let t := readSide Sᶜ w b (k-b) hhi hup
  have hgood : SmallBlocks p ∧ ¬ Contains pattern1112.2.1 t :=
    (avoids_readSides_iff w a x.prop.1 S (cut_ge a hb) hk hlo hhi).mp x.val.prop
  refine ⟨S, ⟨⟨p, side_surjective w S _ _ ?_⟩, hgood.1⟩,
    ⟨⟨t, side_surjective w Sᶜ _ _ ?_⟩, hgood.2⟩⟩
  · intro c
    let z : Fin k := ⟨c.val, c.isLt.trans a.isLt⟩
    have hn : z ≠ a := ne_of_lt c.isLt
    obtain ⟨j, hj⟩ := old_covers a x z (Or.inl hn)
    have hj' : w j.castSucc = z := hj
    refine ⟨j, (mem_lowerPositions _ _).mpr ?_, ?_⟩
    · change w j.castSucc < x.val.val.val (Fin.last n)
      rw [x.prop.1, hj']
      exact c.isLt
    · exact congrArg Fin.val hj'
  · intro c
    let z : Fin k := ⟨c.val+b, by have := c.isLt; omega⟩
    have hz : z ≠ a ∨ b = a.val := by
      by_cases h : z = a
      · have he : c.val+b = a.val := congrArg Fin.val h
        right
        have := cut_ge a hb
        omega
      · exact Or.inl h
    obtain ⟨j, hj⟩ := old_covers a x z hz
    have hj' : w j.castSucc = z := hj
    refine ⟨j, mem_compl.mpr ?_, congrArg Fin.val hj'⟩
    intro h
    have hl := hlo _ h
    rw [hj'] at hl
    have hh := cut_ge a hb
    change c.val+b < a.val at hl
    omega

private theorem pack_unpack {n k b : ℕ} (a : Fin k)
    (hb : b = a.val ∨ b = a.val + 1) (x : LastFiber n a b) :
    pack a hb (unpack a hb x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext i
  induction i using Fin.lastCases with
  | last => exact (assemble_last a hb _ _ _).trans x.prop.1.symm
  | cast j =>
    let w := x.val.val.val
    let S := lowerPositions w
    have hlo : ∀ i ∈ S, (w i.castSucc).val < 0 + a.val := by
      intro i hi
      have h := (mem_lowerPositions w i).mp hi
      have hlast : w (Fin.last n) = a := x.prop.1
      rw [hlast] at h
      simpa using Fin.lt_def.mp h
    have hhi : ∀ i ∈ Sᶜ, b ≤ (w i.castSucc).val := upper_bound a hb x
    have hup : ∀ i ∈ Sᶜ, (w i.castSucc).val < b+(k-b) := by
      intro i _
      have := cut_le a hb
      have := (w i.castSucc).isLt
      omega
    let p := readSide S w 0 a.val (fun _ _ => Nat.zero_le _) hlo
    let t := readSide Sᶜ w b (k-b) hhi hup
    change assemble a hb S p t j.castSucc = w j.castSucc
    apply Fin.ext
    by_cases hm : j ∈ S
    · rw [assemble_left a hb S p t j hm]
      simpa only [Nat.add_zero] using side_val_at w S (fun _ _ => Nat.zero_le _) hlo j hm
    · rw [assemble_right a hb S p t j (mem_compl.mpr hm), Nat.add_comm]
      exact side_val_at w Sᶜ hhi hup j (mem_compl.mpr hm)

private theorem pack_injective {n k b : ℕ} (a : Fin k)
    (hb : b = a.val ∨ b = a.val + 1) :
    Function.Injective (pack (n := n) a hb) := by
  intro ⟨S, p, t⟩ ⟨S', p', t'⟩ he
  have hw := congrArg (fun x : LastFiber n a b => x.val.val.val) he
  change assemble a hb S p.val.val t.val.val = assemble a hb S' p'.val.val t'.val.val at hw
  have hm := congrArg lowerPositions hw
  rw [assemble_lowerPositions, assemble_lowerPositions] at hm
  subst S'
  congr 1
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    funext i
    apply Fin.ext
    have h := congrArg (fun w : Fin (n+1) → Fin k => (w (positions S i).val.castSucc).val) hw
    simp only [assemble_left a hb S _ _ _ (positions S i).prop, (positions S).symm_apply_apply] at h
    exact h
  · apply Subtype.ext
    apply Subtype.ext
    funext i
    apply Fin.ext
    have h := congrArg (fun w : Fin (n+1) → Fin k => (w (positions Sᶜ i).val.castSucc).val) hw
    simp only [assemble_right a hb S _ _ _ (positions Sᶜ i).prop, (positions Sᶜ).symm_apply_apply] at h
    exact Nat.add_left_cancel h

/-- Last-position deletion is reversible on each exact grade and branch. The
singleton branch uses `b = a.val + 1`, and the joined branch uses `b = a.val`. -/
public noncomputable def lastPositionFiber {n k b : ℕ} (a : Fin k)
    (hb : b = a.val ∨ b = a.val + 1) : LastFiber n a b ≃ Parts n a b where
  toFun := unpack a hb
  invFun := pack a hb
  left_inv := pack_unpack a hb
  right_inv x := pack_injective a hb (pack_unpack a hb (pack a hb x))

@[expose] public def lastRank {n k : ℕ} (w : Avoid1112 (n+1) k) : Fin k := w.val.val (Fin.last n)

public abbrev AtLastRank {n k : ℕ} (a : Fin k) :=
  {w : Avoid1112 (n+1) k // lastRank w = a}

public noncomputable def splitLastBlock {n k : ℕ} (a : Fin k) :
    AtLastRank (n := n) a ≃ LastFiber n a (a.val+1) ⊕ LastFiber n a a.val := by
  classical
  refine (Equiv.sumCompl (fun w : AtLastRank (n := n) a => ¬ LastHasMate w.val.val.val)).symm.trans ?_
  apply Equiv.sumCongr
  · exact
      { toFun := fun x => ⟨x.val.val, x.val.prop, by simpa using x.prop⟩
        invFun := fun x => ⟨⟨x.val, x.prop.1⟩, by simpa using x.prop.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  · exact
      { toFun := fun x => ⟨x.val.val, x.val.prop, by simpa using x.prop⟩
        invFun := fun x => ⟨⟨x.val, x.prop.1⟩, by simpa using x.prop.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }

/-- For every length and exact total rank, split into a singleton branch
and a branch that joins the first block of a nonempty upper avoider. -/
public noncomputable def lastPositionDecomposition (n k : ℕ) :
    Avoid1112 (n+1) k ≃
      Σ a : Fin k, Parts n a (a.val+1) ⊕ Parts n a a.val :=
  (Equiv.sigmaFiberEquiv (@lastRank n k)).symm.trans
    (Equiv.sigmaCongrRight fun a => (splitLastBlock a).trans
      (Equiv.sumCongr (lastPositionFiber a (Or.inr rfl)) (lastPositionFiber a (Or.inl rfl))))

@[expose] public noncomputable def count1112 (n k : ℕ) : ℕ := Nat.card (Avoid1112 n k)

@[expose] public noncomputable def countSmall (n k : ℕ) : ℕ := Nat.card (SmallWord n k)

open scoped BigOperators

/-- The exact-rank, mask-indexed cardinality of the two branches. -/
theorem count1112_succ_masks (n k : ℕ) :
    count1112 (n+1) k =
      ∑ a : Fin k, ∑ S : Finset (Fin n),
        countSmall S.card a.val *
          (count1112 (n-S.card) (k-(a.val+1)) + count1112 (n-S.card) (k-a.val)) := by
  classical
  unfold count1112 countSmall
  rw [Nat.card_congr (lastPositionDecomposition n k), Nat.card_sigma]
  simp only [Nat.card_sum, Parts, Nat.card_sigma, Nat.card_prod, Finset.card_compl, Fintype.card_fin,
    Finset.sum_add_distrib, Nat.mul_add]

private theorem sum_masks_by_size (n : ℕ) (f : ℕ → ℕ) :
    (∑ S : Finset (Fin n), f S.card) = ∑ j ∈ range (n+1), n.choose j * f j := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := range (n+1))
    (by
      intro S _
      have hs := card_le_univ S
      rw [Fintype.card_fin] at hs
      exact mem_range.mpr (Nat.lt_succ_of_le hs))]
  apply sum_congr rfl
  intro j hj
  have hset : (univ.filter fun S : Finset (Fin n) => S.card = j) = univ.powersetCard j := by
    ext S
    simp
  trans ∑ _S ∈ (univ.filter fun S : Finset (Fin n) => S.card = j), f j
  · apply sum_congr rfl
    intro S h
    rw [(mem_filter.mp h).2]
  · simp [hset, card_powersetCard, nsmul_eq_mul]

/-- Binomial convolution from the disjoint choice of earlier positions.
This gives all exact-rank coefficients from the small-block counts. -/
public theorem count1112_succ (n k : ℕ) :
    count1112 (n+1) k =
      ∑ a : Fin k, ∑ j ∈ range (n+1), n.choose j *
        (countSmall j a.val *
          (count1112 (n-j) (k-(a.val+1)) + count1112 (n-j) (k-a.val))) := by
  rw [count1112_succ_masks]
  apply sum_congr rfl
  intro a _
  exact sum_masks_by_size n (fun j => countSmall j a.val *
    (count1112 (n-j) (k-(a.val+1)) + count1112 (n-j) (k-a.val)))

public theorem count1112_eq_native (n k : ℕ) :
    count1112 n k = rankAvoiderCount n k pattern1112 := by
  classical
  unfold count1112 rankAvoiderCount
  rw [← Fintype.card_coe (rankAvoiders n k pattern1112), ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine
    { toFun := fun w => ⟨w.val.val, ?_⟩
      invFun := fun w => ⟨⟨w.val, ?_⟩, ?_⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  · simpa [rankAvoiders] using And.intro w.val.prop w.prop
  · exact (show Function.Surjective w.val ∧ ¬ Contains pattern1112.2.1 w.val by
      simpa [rankAvoiders] using w.prop).1
  · exact (show Function.Surjective w.val ∧ ¬ Contains pattern1112.2.1 w.val by
      simpa [rankAvoiders] using w.prop).2

end D5.S3.Combinatorics.Permutation.Cayley.Song101Last
