/- GID: D5/S3/Combinatorics/FlattenedFubini/MarkedMinimum
   generality: G
   mirror-B: D5/B/S3/Combinatorics/FlattenedFubini/MarkedMinimum
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Data.List.SplitBy]
   utility: none
   digest: Inclusion–exclusion on the marked transfer counts competition rankings with exactly j ones. -/

import D5.S3.Combinatorics.FlattenedFubini.RunTransfer
import Mathlib.Combinatorics.Enumerative.InclusionExclusion

/-!
# Marked minimum in competition rankings

Barrese, Elder, Harris and Simpson, *Enumerating flat Fubini rankings*, question (8).
Ranks are stored zero-based, so the paper's label one is represented by zero.
Ordered packing preserves the mark and the maximal runs. Inclusion–exclusion forces
every higher label of a packed alphabet to occur.
-/

namespace D5.S3.Combinatorics.FlattenedFubini.MarkedMinimum

open Finset
open scoped BigOperators

open D5.S3.Combinatorics.FlattenedFubini.RunTransfer

variable {α : Type*} {n j r m : ℕ} {c d : OrderMode}

abbrev Words (α : Type*) [LinearOrder α] (z : α) (c d : OrderMode) (n j r : ℕ) :=
  {w : List α // w.length = n ∧ w.count z = j ∧ Flattened c d w ∧
    (runs c w).length = r}

instance [LinearOrder α] [Finite α] (z : α) (c d : OrderMode) (n j r : ℕ) :
    Finite (Words α z c d n j r) := by
  let := finite_length_words α n
  exact Finite.of_injective (fun w => (⟨w.val, w.property.1⟩ :
    {w : List α // w.length = n}))
    (fun _ _ h => Subtype.ext (congrArg (fun v : {w : List α // w.length = n} => v.val) h))
section Transfer

variable {m n j r : ℕ}

/-- A run path contributes at length n and marked multiplicity j. -/
def availableCoeff (z : Fin m) (c d : OrderMode) (n j : ℕ) : ℕ → ℕ
  | 0 => if n = 0 ∧ j = 0 then 1 else 0
  | r + 1 => ∑ a : Leaders m (r + 1), ∑ qs : Rows m n (r + 1),
      if totalDegree a qs = n ∧ pathContent a qs z = j then
        ∏ i, weight c d a qs i
      else 0

theorem availableCoeff_eq_card (z : Fin m) (c d : OrderMode) (n j r : ℕ) :
    availableCoeff z c d n j r = Nat.card (Words (Fin m) z c d n j r) := by
  classical
  cases r with
  | zero =>
    have empty_word (w : Words (Fin m) z c d n j 0) : w.val = [] := by
      have h := (maximal_runs_iff c w.val _).mp
        (List.length_eq_zero_iff.mp w.property.2.2.2)
      exact h.1
    by_cases h : n = 0 ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := h
      have e : Words (Fin m) z c d 0 0 0 ≃ Unit :=
        ⟨fun _ => (), fun _ => ⟨[], by simp [Flattened, runs]⟩,
          fun w => Subtype.ext (empty_word w).symm, fun _ => rfl⟩
      simp [availableCoeff, Nat.card_congr e]
    · have : IsEmpty (Words (Fin m) z c d n j 0) := ⟨fun w => h (by
        have he := empty_word w
        exact ⟨by simpa [he] using w.property.1.symm,
          by simpa [he] using w.property.2.1.symm⟩)⟩
      simp [availableCoeff, h]
  | succ r =>
    rw [availableCoeff]
    have h := pathCoeff_eq_card (n := n) (r := r) c d (fun w => w.length = n ∧ w.count z = j)
      (fun a qs => totalDegree a qs = n ∧ pathContent a qs z = j)
      (fun _ _ => inferInstance)
      (fun _ h => le_of_eq h.1)
      (fun a qs _ => by rw [block_length, block_content])
    rw [h]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => and_assoc)

theorem availableCoeff_eq_zero_of_length_lt_runs (z : Fin m) (c d : OrderMode)
    {n j r : ℕ} (h : n < r) : availableCoeff z c d n j r = 0 := by
  have : IsEmpty (Words (Fin m) z c d n j r) := ⟨fun w => by
    have hw := run_count_le_length c w.val
    rw [w.property.1, w.property.2.2.2] at hw
    omega⟩
  simp [availableCoeff_eq_card]

end Transfer

section Rankings

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {n j r m : ℕ}

private def mapWords {z : α} {z' : β} {c d : OrderMode}
    (f : α ↪o β) (hz : f z = z') (w : Words α z c d n j r) :
    Words β z' c d n j r := by
  refine ⟨w.val.map f, ?_, ?_, (flat_map_iff c d f _).mpr w.property.2.2.1, ?_⟩
  · simpa using w.property.1
  · rw [← hz, List.count_map_of_injective _ _ f.injective]
    exact w.property.2.1
  · rw [runs_map, List.length_map]
    exact w.property.2.2.2

private theorem mapWords_injective {z : α} {z' : β} {c d : OrderMode}
    (f : α ↪o β) (hz : f z = z') : Function.Injective (@mapWords α β _ _ n j r z z' c d f hz) := by
  intro u v h
  exact Subtype.ext ((List.map_injective_iff.mpr f.injective)
    (congrArg (fun w : Words β z' c d n j r => w.val) h))

/-- Relabeling between an available subalphabet and its ordered copy. -/
private noncomputable def restrictEquiv {z : α} {c d : OrderMode}
    (s : Finset α) {k : ℕ} (hk : s.card = k) (z₀ : Fin k)
    (hz : s.orderEmbOfFin hk z₀ = z) :
    Words (Fin k) z₀ c d n j r ≃ {w : Words α z c d n j r // ∀ a ∈ w.val, a ∈ s} :=
  Equiv.ofBijective (fun w => ⟨mapWords (s.orderEmbOfFin hk) hz w, by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact s.orderEmbOfFin_mem hk b⟩) (by
    constructor
    · intro u v h
      exact mapWords_injective _ hz (congrArg Subtype.val h)
    · intro w
      let e := s.orderIsoOfFin hk
      let u : List (Fin k) := w.val.val.pmap (fun a ha => e.symm ⟨a, ha⟩) w.property
      have he : u.map (s.orderEmbOfFin hk) = w.val.val := by
        dsimp only [u]
        rw [List.map_pmap]
        have hh (a : α) (ha : a ∈ s) : (s.orderEmbOfFin hk) (e.symm ⟨a, ha⟩) = a := by
          change (e (e.symm ⟨a, ha⟩)).val = a
          simp
        simp [hh, List.pmap_eq_map]
      let hu : Words (Fin k) z₀ c d n j r := ⟨u, by
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa using (congrArg List.length he).trans w.val.property.1
        · have hmap := List.count_map_of_injective u _ (s.orderEmbOfFin hk).injective z₀
          rw [hz, he] at hmap
          exact hmap.symm.trans w.val.property.2.1
        · apply (flat_map_iff c d (s.orderEmbOfFin hk) u).mp
          rw [he]
          exact w.val.property.2.2.1
        · simpa only [← he, runs_map, List.length_map] using w.val.property.2.2.2⟩
      refine ⟨hu, Subtype.ext (Subtype.ext ?_)⟩
      simpa only [mapWords] using he)

private theorem orderEmb_zero (s : Finset (Fin (m + 1))) (k : ℕ) (hk : s.card = k + 1)
    (hz : (0 : Fin (m + 1)) ∈ s) : s.orderEmbOfFin hk 0 = 0 := by
  change s.orderEmbOfFin hk ⟨0, Nat.succ_pos _⟩ = 0
  rw [Finset.orderEmbOfFin_zero hk (Nat.succ_pos _)]
  exact le_antisymm (Finset.min'_le _ _ hz) (Fin.zero_le _)

/-- Zero-based competition rank is the number of competitors with lower labels. -/
def lowerCount (w : List α) (a : α) := w.countP (fun b => decide (b < a))

def Competition (w : List (Fin n)) : Prop :=
  ∀ a ∈ w, a.val = lowerCount w a

abbrev Rankings (c d : OrderMode) (n j r : ℕ) (hn : 0 < n) :=
  {w : Words (Fin n) (⟨0, hn⟩ : Fin n) c d n j r // Competition w.val}

abbrev PackedWords (c d : OrderMode) (n j r k : ℕ) :=
  {w : Words (Fin (k + 1)) 0 c d n j r // ∀ a, a ∈ w.val}

instance (c d : OrderMode) (n j r k : ℕ) : Finite (PackedWords c d n j r k) := by
  unfold PackedWords
  infer_instance

instance (c d : OrderMode) (n j r : ℕ) (hn : 0 < n) : Finite (Rankings c d n j r hn) := by
  unfold Rankings
  infer_instance

private theorem lowerCount_mono (w : List α) {a b : α} (hab : a ≤ b) :
    lowerCount w a ≤ lowerCount w b := by
  unfold lowerCount
  apply List.countP_mono_left
  intro i _ hi
  exact decide_eq_true (lt_of_lt_of_le (of_decide_eq_true hi) hab)

private theorem lowerCount_lt {w : List α} {a b : α} (ha : a ∈ w) (hab : a < b) :
    lowerCount w a < lowerCount w b := by
  induction w with
  | nil => simp at ha
  | cons i w ih =>
    have h := lowerCount_mono w hab.le
    rcases List.mem_cons.mp ha with rfl | ha
    · simpa [lowerCount, List.countP_cons, hab] using Nat.lt_succ_of_le h
    · specialize ih ha
      simp only [lowerCount, List.countP_cons] at *
      by_cases hia : i < a
      · simp [hia, hia.trans hab, ih]
      · by_cases hib : i < b <;> simp [hia, hib] <;> omega

private theorem lowerCount_lt_length {w : List α} {a : α} (ha : a ∈ w) :
    lowerCount w a < w.length := by
  induction w with
  | nil => simp at ha
  | cons i w ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · simpa [lowerCount, List.countP_cons] using
        Nat.lt_succ_of_le (List.countP_le_length (l := w) (p := fun b => decide (b < a)))
    · specialize ih ha
      simp only [lowerCount, List.countP_cons, List.length_cons] at *
      split <;> omega

private theorem lowerCount_map (f : α ↪o β) (w : List α) (a : α) :
    lowerCount (w.map f) (f a) = lowerCount w a := by
  simp only [lowerCount, List.countP_map]
  congr 1
  funext b
  simp [f.lt_iff_lt]

private def rankEmbedding (w : PackedWords c d n j r m) :
    Fin (m + 1) ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun a => ⟨lowerCount w.val.val a, by
    exact (lowerCount_lt_length (w.property a)).trans_eq w.val.property.1⟩)
    (fun a _ hab => lowerCount_lt (w.property a) hab)

private theorem rankEmbedding_zero (w : PackedWords c d n j r m) (hn : 0 < n) :
    rankEmbedding w 0 = (⟨0, hn⟩ : Fin n) := by
  apply Fin.ext
  change lowerCount w.val.val 0 = 0
  simp [lowerCount]

private def toRanking (hn : 0 < n) (w : PackedWords c d n j r m) :
    Rankings c d n j r hn := by
  refine ⟨mapWords (rankEmbedding w) (rankEmbedding_zero w hn) w.val, ?_⟩
  intro a ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
  exact (lowerCount_map (rankEmbedding w) w.val.val b).symm

private theorem support_bound {w : List (Fin n)} {z : Fin n}
    (hn : w.length = n) (hj : w.count z = j) (hpos : 0 < j) :
    w.toFinset.card ≤ n - j + 1 := by
  have hz : z ∈ w.toFinset := List.mem_toFinset.mpr (List.count_pos_iff.mp (hj.symm ▸ hpos))
  have he : w.toFinset.erase z = (w.filter fun a => a != z).toFinset := by
    ext a
    simp [and_comm]
  have hc := List.toFinset_card_le (l := w.filter fun a => a != z)
  rw [← he, Finset.card_erase_of_mem hz] at hc
  have hlen := w.length_eq_countP_add_countP (fun a => a == z)
  change w.length = w.countP (fun a => a == z) + _ at hlen
  have hm : w.countP (fun a => a == z) = j := by
    exact hj
  rw [hm, List.countP_eq_length_filter, hn] at hlen
  change n = j + (w.filter (fun a => a != z)).length at hlen
  have hcard := Finset.card_pos.mpr ⟨z, hz⟩
  omega

private noncomputable def rankingEquivPacked (c d : OrderMode) (n j r : ℕ)
    (hn : 0 < n) (hj : 0 < j) :
    (Σ k : Fin (n - j + 1), PackedWords c d n j r k.val) ≃ Rankings c d n j r hn :=
  Equiv.ofBijective (fun x => toRanking hn x.2) (by
    constructor
    · rintro ⟨k, p⟩ ⟨l, q⟩ he
      have hmap : p.val.val.map (rankEmbedding p) = q.val.val.map (rankEmbedding q) :=
        congrArg (fun w : Rankings c d n j r hn => w.val.val) he
      let s := (p.val.val.map (rankEmbedding p)).toFinset
      have hmemP (a) : rankEmbedding p a ∈ s := by
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, p.property a, rfl⟩)
      have hmemQ (b) : rankEmbedding q b ∈ s := by
        change rankEmbedding q b ∈ (p.val.val.map (rankEmbedding p)).toFinset
        rw [hmap]
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨b, q.property b, rfl⟩)
      have hcardP : s.card = k.val + 1 := by
        have hs : s = univ.map (rankEmbedding p).toEmbedding := by
          ext a
          change a ∈ (p.val.val.map (rankEmbedding p)).toFinset ↔ _
          simp [List.mem_map, p.property]
        simp [hs]
      have hcardQ : s.card = l.val + 1 := by
        have hs : s = univ.map (rankEmbedding q).toEmbedding := by
          ext a
          change a ∈ (p.val.val.map (rankEmbedding p)).toFinset ↔ _
          rw [hmap]
          simp [List.mem_map, q.property]
        simp [hs]
      have hkl : k = l := Fin.ext (by omega)
      subst l
      have hemb : rankEmbedding p = rankEmbedding q := by
        exact (s.orderEmbOfFin_unique' hcardP hmemP).trans
          (s.orderEmbOfFin_unique' hcardP hmemQ).symm
      rw [hemb] at hmap
      exact congrArg (Sigma.mk k) (Subtype.ext (Subtype.ext
        ((List.map_injective_iff.mpr (rankEmbedding q).injective) hmap)))
    · intro w
      let s := w.val.val.toFinset
      let z : Fin n := ⟨0, hn⟩
      have hz : z ∈ s := List.mem_toFinset.mpr (List.count_pos_iff.mp
        (w.val.property.2.1.symm ▸ hj))
      have hpos : 0 < s.card := Finset.card_pos.mpr ⟨z, hz⟩
      have hbound := support_bound w.val.property.1 w.val.property.2.1 hj
      let k : Fin (n - j + 1) := ⟨s.card - 1, by change s.card ≤ _ at hbound; omega⟩
      have hk : s.card = k.val + 1 := by dsimp [k]; omega
      let e := s.orderEmbOfFin hk
      have hez : e 0 = z := by
        change s.orderEmbOfFin hk ⟨0, Nat.succ_pos _⟩ = z
        rw [Finset.orderEmbOfFin_zero hk (Nat.succ_pos _)]
        apply le_antisymm (Finset.min'_le _ _ hz)
        exact Nat.zero_le _
      let ew := restrictEquiv (n := n) (j := j) (r := r) (c := c) (d := d) s hk 0 hez
      let u := ew.symm ⟨w.val, fun a ha => List.mem_toFinset.mpr ha⟩
      have he : u.val.map e = w.val.val := by
        exact congrArg (fun v => v.val.val) (ew.apply_symm_apply _)
      have hu (a : Fin (k.val + 1)) : a ∈ u.val := by
        have hm := s.orderEmbOfFin_mem hk a
        change e a ∈ w.val.val.toFinset at hm
        rw [List.mem_toFinset, ← he, List.mem_map] at hm
        obtain ⟨b, hb, hba⟩ := hm
        exact e.injective hba ▸ hb
      let p : PackedWords c d n j r k.val := ⟨u, hu⟩
      have hemb : rankEmbedding p = e := by
        ext a
        change lowerCount u.val a = (e a).val
        rw [← lowerCount_map e, he]
        exact (w.property _ (List.mem_toFinset.mp (s.orderEmbOfFin_mem hk a))).symm
      refine ⟨⟨k, p⟩, Subtype.ext (Subtype.ext ?_)⟩
      change u.val.map (rankEmbedding p) = w.val.val
      rw [hemb, he])

end Rankings

section InclusionExclusion

variable {n j r k : ℕ}

/-- Keep label one and exclude absent higher labels. The index counts how
many higher labels have been forbidden. -/
def packedCoeff (c d : OrderMode) (n j r k : ℕ) : ℤ :=
  ∑ l ∈ range (k + 1), (-1 : ℤ) ^ l * (k.choose l : ℤ) *
    (availableCoeff (m := k - l + 1) 0 c d n j r : ℤ)

private theorem avoided_count (c d : OrderMode) (l : Finset (Fin (k + 1)))
    (hl : l ⊆ univ.erase 0) :
    Nat.card {w : Words (Fin (k + 1)) 0 c d n j r // ∀ a ∈ w.val, a ∈ lᶜ} =
      availableCoeff (m := k - l.card + 1) 0 c d n j r := by
  have hcard : l.card ≤ k := by
    have hh := Finset.card_le_card hl
    simpa using hh
  have he : lᶜ.card = k - l.card + 1 := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  have hz : (0 : Fin (k + 1)) ∈ lᶜ :=
    mem_compl.mpr (fun h => (mem_erase.mp (hl h)).1 rfl)
  rw [availableCoeff_eq_card]
  exact (Nat.card_congr (restrictEquiv (n := n) (j := j) (r := r) (c := c)
    (d := d) lᶜ he 0 (orderEmb_zero _ _ he hz))).symm

private theorem mem_finite_inf {α β : Type*} [Fintype β] [DecidableEq β]
    {s : Finset α} {f : α → Finset β} {b : β} :
    b ∈ s.inf f ↔ ∀ a ∈ s, b ∈ f a := by
  simp only [← Finset.singleton_subset_iff, Finset.le_inf_iff]

/-- The alternating finite transfer recovers exactly the words using every label. -/
theorem packedCoeff_eq_card (c d : OrderMode) (n j r k : ℕ) (hj : 0 < j) :
    packedCoeff c d n j r k = (Nat.card (PackedWords c d n j r k) : ℤ) := by
  classical
  let W := Words (Fin (k + 1)) 0 c d n j r
  let : Fintype W := Fintype.ofFinite W
  let A : Finset (Fin (k + 1)) := univ.erase 0
  let missing (i : Fin (k + 1)) : Finset W := univ.filter (fun w => i ∉ w.val)
  have hA : A.card = k := by simp [A]
  have hpacked : A.inf (fun a => (missing a)ᶜ) =
      (univ : Finset W).filter (fun w => ∀ a, a ∈ w.val) := by
    ext w
    simp only [mem_finite_inf, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
      true_and, missing, not_not]
    constructor
    · intro h a
      by_cases ha : a = 0
      · have hzero : (0 : Fin (k + 1)) ∈ w.val :=
          List.count_pos_iff.mp (w.property.2.1.symm ▸ hj)
        rwa [ha]
      · exact h a (mem_erase.mpr ⟨ha, mem_univ _⟩)
    · exact fun h a _ => h a
  have hc : Nat.card (PackedWords c d n j r k) =
      (A.inf fun a => (missing a)ᶜ).card := by
    rw [hpacked]
    change Nat.card {w : W // ∀ a, a ∈ w.val} = _
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype _ (fun _ => by simp)
  have hlocal (l : Finset (Fin (k + 1))) (hl : l ∈ A.powerset) :
      (l.inf missing).card = availableCoeff (m := k - l.card + 1) 0 c d n j r := by
    rw [← avoided_count c d l (mem_powerset.mp hl), Nat.card_eq_fintype_card]
    symm
    apply Fintype.card_of_subtype
    intro w
    simp only [mem_finite_inf, missing, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_compl]
    exact ⟨fun h a ha hm => h a hm ha, fun h a hm ha => h a ha hm⟩
  rw [hc, Finset.inclusion_exclusion_card_inf_compl A missing]
  rw [Finset.sum_congr rfl (fun l hl => by rw [hlocal l hl])]
  unfold packedCoeff
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := range (k + 1))
    (s := A.powerset) (fun l hl => Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Finset.card_le_card (mem_powerset.mp hl)).trans_eq hA)))]
  apply Finset.sum_congr rfl
  intro l _
  rw [show (A.powerset.filter (fun s => s.card = l)) = A.powersetCard l from by
    ext s
    simp [and_comm]]
  rw [Finset.sum_congr rfl (fun s hs => by rw [(Finset.mem_powersetCard.mp hs).2])]
  simp [Finset.card_powersetCard, hA, mul_assoc, mul_left_comm]

/-- Index the alternating sum by available higher labels. The paper's
one-based alphabet sizes are k+1 and l+1. -/
theorem packedCoeff_eq_available_sizes (c d : OrderMode) (n j r k : ℕ) :
    packedCoeff c d n j r k =
      ∑ l ∈ range (k + 1), (-1 : ℤ) ^ (k - l) * (k.choose l : ℤ) *
        (availableCoeff (m := l + 1) 0 c d n j r : ℤ) := by
  unfold packedCoeff
  rw [← Finset.sum_range_reflect (fun l =>
    (-1 : ℤ) ^ l * (k.choose l : ℤ) * (availableCoeff (m := k - l + 1) 0 c d n j r : ℤ)) (k + 1)]
  apply Finset.sum_congr rfl
  intro l hl
  have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  have hh : k + 1 - 1 - l = k - l := by omega
  rw [hh, Nat.choose_symm hle, Nat.sub_sub_self hle]

/-- Question (8), with the run count retained. Each term indexed by k uses k+1 labels. -/
theorem rankingCount_eq_transfer (c d : OrderMode) (n j r : ℕ)
    (hn : 0 < n) (hj : 0 < j) :
    (Nat.card (Rankings c d n j r hn) : ℤ) =
      ∑ k ∈ range (n - j + 1), packedCoeff c d n j r k := by
  rw [← Nat.card_congr (rankingEquivPacked c d n j r hn hj), Nat.card_sigma,
    Nat.cast_sum, Fin.sum_univ_eq_sum_range
      (fun k => (Nat.card (PackedWords c d n j r k) : ℤ))]
  apply Finset.sum_congr rfl
  intro k _
  exact (packedCoeff_eq_card c d n j r k hj).symm

def RankingsAnyRuns (c d : OrderMode) (n j : ℕ) (hn : 0 < n) :=
  {w : List (Fin n) // w.length = n ∧ w.count ⟨0, hn⟩ = j ∧
    Flattened c d w ∧ Competition w}

instance (c d : OrderMode) (n j : ℕ) (hn : 0 < n) :
    Finite (RankingsAnyRuns c d n j hn) := by
  let := finite_length_words (Fin n) n
  exact Finite.of_injective
    (fun w : RankingsAnyRuns c d n j hn => (⟨w.val, w.property.1⟩ :
      {w : List (Fin n) // w.length = n}))
    (fun _ _ h => Subtype.ext (congrArg (fun v : {w : List (Fin n) // w.length = n} => v.val) h))

private theorem rankings_heq (c d : OrderMode) (hn : 0 < n)
    {a b : Fin n} (hab : a = b)
    (p : Rankings c d n j (a.val + 1) hn) (q : Rankings c d n j (b.val + 1) hn)
    (h : p.val.val = q.val.val) : HEq p q := by
  subst b
  exact heq_of_eq (Subtype.ext (Subtype.ext h))

private def rankingsAnyEquiv (c d : OrderMode) (n j : ℕ) (hn : 0 < n) :
    RankingsAnyRuns c d n j hn ≃ Σ t : Fin n, Rankings c d n j (t.val + 1) hn where
  toFun w :=
    ⟨⟨(runs c w.val).length - 1, by
      have h := run_count_le_length c w.val
      rw [w.property.1] at h
      omega⟩, ⟨⟨w.val, w.property.1, w.property.2.1, w.property.2.2.1, by
        have h := run_count_pos c (w := w.val) (by
          intro he
          have hw := w.property.1
          simp [he] at hw
          omega)
        change (runs c w.val).length = (runs c w.val).length - 1 + 1
        omega⟩, w.property.2.2.2⟩⟩
  invFun x := ⟨x.2.val.val, x.2.val.property.1, x.2.val.property.2.1,
    x.2.val.property.2.2.1, x.2.property⟩
  left_inv w := Subtype.ext rfl
  right_inv := by
    rintro ⟨t, w⟩
    have ht : (⟨(runs c w.val.val).length - 1, by
      have h := run_count_le_length c w.val.val
      rw [w.val.property.1] at h
      omega⟩ : Fin n) = t := by
      apply Fin.ext
      change (runs c w.val.val).length - 1 = t.val
      rw [w.val.property.2.2.2, Nat.add_sub_cancel]
    apply Sigma.ext ht
    exact rankings_heq c d hn ht _ _ rfl

/-- The length-only answer sums the first n positive run counts. Every
transition contributes positive degree in x. -/
theorem rankingCount_all_runs_eq_transfer (c d : OrderMode) (n j : ℕ)
    (hn : 0 < n) (hj : 0 < j) :
    (Nat.card (RankingsAnyRuns c d n j hn) : ℤ) =
      ∑ t ∈ range n, ∑ k ∈ range (n - j + 1), packedCoeff c d n j (t + 1) k := by
  rw [Nat.card_congr (rankingsAnyEquiv c d n j hn), Nat.card_sigma, Nat.cast_sum]
  simp_rw [rankingCount_eq_transfer c d n j _ hn hj]
  exact Fin.sum_univ_eq_sum_range (fun t =>
    ∑ k ∈ range (n - j + 1), packedCoeff c d n j (t + 1) k) n


/-- The exact fixed-run formula with the available alphabet size visible in
the alternating sum. Its length-only counterpart sums the positive run counts. -/
theorem rankingCount_eq_available_transfer (c d : OrderMode) (n j r : ℕ)
    (hn : 0 < n) (hj : 0 < j) :
    (Nat.card (Rankings c d n j r hn) : ℤ) =
      ∑ k ∈ range (n - j + 1), ∑ l ∈ range (k + 1),
        (-1 : ℤ) ^ (k - l) * (k.choose l : ℤ) *
          (availableCoeff (m := l + 1) 0 c d n j r : ℤ) := by
  rw [rankingCount_eq_transfer c d n j r hn hj]
  simp_rw [packedCoeff_eq_available_sizes]

end InclusionExclusion

end D5.S3.Combinatorics.FlattenedFubini.MarkedMinimum
