/- GID: D5/S1/Words/DoubleOccurrence/Leximin
   generality: G
   mirror-B: D5/B/S1/Words/DoubleOccurrence/Leximin
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: First-occurrence labels give the canonical representatives of the contraction data. -/

import D5.S1.Words.DoubleOccurrence.ExpansionLayout
import Mathlib.Algebra.BigOperators.Fin

namespace DoubleOccurrence

/-- The position is the first occurrence of its letter. -/
def FirstAt (word : List α) (i : Fin word.length) : Prop :=
  ∀ j : Fin word.length, j < i → word.get j ≠ word.get i

noncomputable def firstPositions (word : List α) : Finset (Fin word.length) := by
  classical
  exact Finset.univ.filter (FirstAt word)

/-- The first occurrences carry labels 1, 2, … in positional order. -/
def Leximin (word : List ℕ) : Prop :=
  ∀ i : Fin (firstPositions word).card,
    word.get (((firstPositions word).orderIsoOfFin rfl) i).val = i.val + 1

namespace Mate

def firstOccurrence (p : Mate n) (i : Fin n) : Fin n := min i (p i)

@[simp] theorem firstOccurrence_mate (p : Mate n) (i : Fin n) :
    p.firstOccurrence (p i) = p.firstOccurrence i := by
  simp [firstOccurrence, min_comm]

theorem firstOccurrence_eq_iff (p : Mate n) (i j : Fin n) :
    p.firstOccurrence i = p.firstOccurrence j ↔ i = j ∨ p i = j := by
  constructor
  · intro e
    have cases_first (x : Fin n) : p.firstOccurrence x = x ∨ p.firstOccurrence x = p x := by
      unfold firstOccurrence
      rcases le_total x (p x) with h | h
      · exact Or.inl (min_eq_left h)
      · exact Or.inr (min_eq_right h)
    rcases cases_first i with hi | hi <;> rcases cases_first j with hj | hj
    · exact Or.inl (hi.symm.trans (e.trans hj))
    · right
      have eq : i = p j := hi.symm.trans (e.trans hj)
      simpa only [apply_apply] using congrArg (fun x => p x) eq
    · exact Or.inr (hi.symm.trans (e.trans hj))
    · exact Or.inl (p.involutive.injective (hi.symm.trans (e.trans hj)))
  · rintro (rfl | rfl)
    · rfl
    · exact (p.firstOccurrence_mate i).symm

noncomputable def firsts (p : Mate n) : Finset (Fin n) :=
  Finset.univ.image p.firstOccurrence

theorem mem_firsts_iff (p : Mate n) (i : Fin n) : i ∈ p.firsts ↔ i < p i := by
  constructor
  · intro h
    obtain ⟨x, -, ex⟩ := Finset.mem_image.mp h
    rcases lt_or_gt_of_ne (p.ne_self x) with hx | hx
    · have eq : p x = i := (min_eq_right hx.le).symm.trans ex
      rw [← eq, apply_apply]
      exact hx
    · have eq : x = i := (min_eq_left hx.le).symm.trans ex
      rwa [← eq]
  · intro h
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, min_eq_left h.le⟩

/-- The unique 1-based label determined by the first occurrence of a pair. -/
noncomputable def label (p : Mate n) (i : Fin n) : ℕ :=
  ((p.firsts.orderIsoOfFin rfl).symm
    ⟨p.firstOccurrence i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩).val + 1

theorem label_eq_iff (p : Mate n) (i j : Fin n) :
    p.label i = p.label j ↔ i = j ∨ p i = j := by
  rw [← firstOccurrence_eq_iff]
  unfold label
  constructor
  · intro eq
    have eq₁ := Fin.ext (Nat.add_right_cancel eq)
    exact congrArg Subtype.val ((p.firsts.orderIsoOfFin rfl).symm.injective eq₁)
  · intro eq
    congr 2
    exact congrArg _ (Subtype.ext eq)

/-- Render a positional matching in the source's leximin labeling. -/
noncomputable def leximinWord (p : Mate n) : List ℕ := List.ofFn p.label

theorem length_leximinWord (p : Mate n) : p.leximinWord.length = n :=
  List.length_ofFn

theorem get_leximinWord (p : Mate n) (i : Fin p.leximinWord.length) :
    p.leximinWord.get i = p.label (i.cast p.length_leximinWord) := by
  rw [List.get_eq_getElem]
  exact List.getElem_ofFn i.isLt

/-- A word realizes the matching transported across a size equality when its
letter equalities have precisely the prescribed mate classes. -/
def RealizesList (p : Mate n) (word : List α) : Prop :=
  ∃ h : word.length = n, ∀ i j : Fin word.length,
    word.get i = word.get j ↔ i = j ∨ p (i.cast h) = j.cast h

theorem realizesList_leximinWord (p : Mate n) : p.RealizesList p.leximinWord := by
  refine ⟨p.length_leximinWord, fun i j => ?_⟩
  rw [get_leximinWord, get_leximinWord, label_eq_iff]
  exact or_congr (show i.cast p.length_leximinWord = j.cast p.length_leximinWord ↔ i = j from
    ⟨fun h => Fin.cast_injective p.length_leximinWord h, congrArg (Fin.cast p.length_leximinWord)⟩) Iff.rfl

theorem realizesList_firstAt {p : Mate n} {word : List α} (h : p.RealizesList word)
    (i : Fin word.length) : FirstAt word i ↔ i.cast h.1 < p (i.cast h.1) := by
  have he := h.2
  constructor
  · intro first
    by_contra hf
    let j := (p (i.cast h.1)).cast h.1.symm
    have hj : j < i := by
      have hn : j ≠ i := by
        intro e
        apply p.ne_self (i.cast h.1)
        exact Fin.ext (congrArg (fun t : Fin word.length => t.val) e)
      exact lt_of_le_of_ne (le_of_not_gt hf) hn
    have eq : p (i.cast h.1) = j.cast h.1 := by simp [j]
    exact first j hj (((he i j).mpr (Or.inr eq)).symm)
  · intro first j hj same
    rcases (he j i).mp same with e | e
    · exact (ne_of_lt hj) e
    · have mate : j.cast h.1 = p (i.cast h.1) := by
        simpa only [apply_apply] using congrArg (fun x => p x) e
      have v := congrArg Fin.val mate
      change i.val < (p (i.cast h.1)).val at first
      change j.val < i.val at hj
      simp only [Fin.val_cast] at v
      omega

open scoped Classical in
/-- An ordered identification of the first occurrence positions in a realization. -/
noncomputable def realizesListFirstsIso {p : Mate n} {word : List α}
    (h : p.RealizesList word) : firstPositions word ≃o p.firsts where
  toFun i := ⟨i.val.cast h.1, (p.mem_firsts_iff _).mpr
    ((realizesList_firstAt h i.val).mp ((Finset.mem_filter.mp i.property).2))⟩
  invFun i := ⟨i.val.cast h.1.symm, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (realizesList_firstAt h _).mpr (by
      simpa using (p.mem_firsts_iff i.val).mp i.property)⟩⟩
  left_inv i := Subtype.ext (by simp)
  right_inv i := Subtype.ext (by simp)
  map_rel_iff' := Iff.rfl

theorem realizesList_leximin_iff {p : Mate n} {word : List ℕ} (h : p.RealizesList word) :
    Leximin word ↔ word = p.leximinWord := by
  let iso := realizesListFirstsIso h
  have size : (firstPositions word).card = p.firsts.card := by
    simpa using Fintype.card_congr iso.toEquiv
  let e₁ := (firstPositions word).orderIsoOfFin rfl
  let e₂ := p.firsts.orderIsoOfFin rfl
  have order_eq : e₁.trans iso = (Fin.castOrderIso size).trans e₂ := Subsingleton.elim _ _
  have eval (t : Fin (firstPositions word).card) :
      p.label (((e₁ t).val).cast h.1) = t.val + 1 := by
    let x := ((e₁ t).val).cast h.1
    have first : x < p x := (p.mem_firsts_iff x).mp (iso (e₁ t)).property
    have eq : iso (e₁ t) = e₂ (t.cast size) :=
      congrArg (fun e : Fin (firstPositions word).card ≃o p.firsts => e t) order_eq
    have labelEq : p.label x = (e₂.symm (iso (e₁ t))).val + 1 := by
      unfold label
      congr 2
      exact congrArg e₂.symm (Subtype.ext (min_eq_left first.le))
    change p.label x = _
    rw [labelEq, eq, e₂.symm_apply_apply]
    rfl
  constructor
  · intro leximin
    apply List.ext_getElem (h.1.trans p.length_leximinWord.symm)
    intro i hi hj
    let x : Fin word.length := ⟨i, hi⟩
    let y : Fin word.length := (p.firstOccurrence (x.cast h.1)).cast h.1.symm
    have ycast : y.cast h.1 = p.firstOccurrence (x.cast h.1) := by simp [y]
    have first : FirstAt word y := by
      apply (realizesList_firstAt h y).mpr
      rw [ycast]
      exact (p.mem_firsts_iff _).mp (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have ymem : y ∈ firstPositions word := by
      classical
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, first⟩
    let t := e₁.symm ⟨y, ymem⟩
    have et : (e₁ t).val = y := congrArg Subtype.val (e₁.apply_symm_apply _)
    have ey : word.get x = word.get y := by
      apply (h.2 x y).mpr
      rw [ycast]
      unfold firstOccurrence
      rcases le_total (x.cast h.1) (p (x.cast h.1)) with ho | ho
      · exact Or.inl (Fin.cast_injective h.1 ((min_eq_left ho).symm.trans ycast.symm))
      · exact Or.inr (min_eq_right ho).symm
    have sameLabel : p.label (x.cast h.1) = p.label (y.cast h.1) := by
      apply (p.label_eq_iff _ _).mpr
      exact ((h.2 x y).mp ey).imp (congrArg (Fin.cast h.1)) id
    have hl : word.get y = t.val + 1 := by
      have e := leximin t
      change word.get (e₁ t).val = _ at e
      rwa [et] at e
    have hv := eval t
    rw [et] at hv
    have hg := p.get_leximinWord ⟨i, hj⟩
    exact ey.trans (hl.trans (hv.symm.trans (sameLabel.symm.trans hg.symm)))
  · intro eq t
    have e := congrArg (fun l : List ℕ => l[((e₁ t).val).val]?) eq
    have hi := ((e₁ t).val).isLt
    have hj : ((e₁ t).val).val < p.leximinWord.length := by rwa [← eq]
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at e
    have he := Option.some.inj e
    change word.get (e₁ t).val = _
    exact he.trans ((p.get_leximinWord ⟨_, hj⟩).trans (eval t))

theorem occursTwice_of_realizesList [DecidableEq α] {p : Mate n} {word : List α}
    (h : p.RealizesList word) : OccursTwice word := by
  classical
  intro a ha
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp ha
  let x : Fin word.length := ⟨i, hi⟩
  let y : Fin word.length := (p (x.cast h.1)).cast h.1.symm
  have eqMate : p (x.cast h.1) = y.cast h.1 := by simp [y]
  have ne : x ≠ y := by
    intro eq
    exact p.ne_self (x.cast h.1) (eqMate.trans (congrArg (Fin.cast h.1) eq.symm))
  let positions := (List.finRange word.length).filter (fun z => word.get z == a)
  have map : positions.map word.get = word.filter (· == a) := by
    change List.map word.get (List.filter ((· == a) ∘ word.get) (List.finRange word.length)) = _
    rw [← List.filter_map, List.map_get_finRange]
  have len : positions.length = word.count a := by
    rw [List.count_eq_length_filter, ← map, List.length_map]
  have set_eq : positions.toFinset = {x, y} := by
    ext z
    simp only [positions, List.toFinset_filter, List.toFinset_finRange, Finset.mem_filter,
      Finset.mem_univ, true_and, beq_iff_eq, Finset.mem_insert, Finset.mem_singleton]
    have hx : word.get x = a := hget
    rw [← hx]
    rw [eq_comm (a := word.get z), h.2 x z, eqMate]
    exact ⟨fun hz => hz.imp Eq.symm (fun e => (Fin.cast_injective h.1 e).symm),
      fun hz => hz.imp Eq.symm (fun e => congrArg (Fin.cast h.1) e.symm)⟩
  rw [← len, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _), set_eq,
    Finset.card_pair ne]

theorem leximinWord_leximin (p : Mate n) : Leximin p.leximinWord :=
  (realizesList_leximin_iff p.realizesList_leximinWord).mpr rfl

theorem leximinWord_occursTwice (p : Mate n) : OccursTwice p.leximinWord :=
  occursTwice_of_realizesList p.realizesList_leximinWord

namespace Expansion

open scoped BigOperators

variable {q : Mate k}

/-- The prefix size before an expanded occurrence. -/
def prefixSize (d : Expansion q) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, if h : j < k then d.length ⟨j, h⟩ else 0

theorem prefix_step (d : Expansion q) (i : Fin k) :
    d.prefixSize (i.val + 1) = d.prefixSize i.val + d.length i := by
  unfold prefixSize
  rw [Finset.sum_range_succ, dite_eq_left i.isLt]

theorem prefix_mono (d : Expansion q) : Monotone d.prefixSize := by
  apply monotone_nat_of_le_succ
  intro i
  unfold prefixSize
  rw [Finset.sum_range_succ]
  omega

theorem prefix_eq_sum (d : Expansion q) (i : ℕ) (hi : i ≤ k) :
    d.prefixSize i = ∑ j : Fin i, d.length (j.castLE hi) := by
  unfold prefixSize
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl (fun j _ => dite_eq_left ((j.isLt).trans_le hi))

/-- Lay out a core by the prefix sums of its occurrence lengths. -/
def layout (d : Expansion q) : d.Layout (d.prefixSize k) where
  start i := d.prefixSize i.val
  bounded i := by
    rw [← d.prefix_step]
    exact d.prefix_mono i.isLt
  separated i j hij := by
    rw [← d.prefix_step]
    exact d.prefix_mono hij
  touching i j step := by rw [← d.prefix_step, step]
  covers x := by
    have hi : d.prefixSize k = ∑ i : Fin k, d.length i := d.prefix_eq_sum k le_rfl
    obtain ⟨⟨i, r⟩, he⟩ := finSigmaFinEquiv.surjective (x.cast hi)
    have hv := congrArg Fin.val he
    rw [finSigmaFinEquiv_apply, ← d.prefix_eq_sum i.val i.isLt.le] at hv
    change d.prefixSize i.val + r.val = x.val at hv
    exact ⟨i, by have := r.isLt; omega⟩

/-- The leximin word represented by the expansion of a contracted mate. -/
noncomputable def word (d : Expansion q) : List ℕ := d.layout.expand.leximinWord

theorem word_leximin (d : Expansion q) : Leximin d.word := d.layout.expand.leximinWord_leximin

theorem word_occursTwice (d : Expansion q) : OccursTwice d.word := d.layout.expand.leximinWord_occursTwice

theorem Layout.start_eq (d : Expansion q) {n : ℕ} (l : d.Layout n) (i : Fin k) :
    l.start i = d.prefixSize i.val := by
  obtain ⟨j, lower, -⟩ := l.covers ⟨0, Nat.lt_of_lt_of_le (d.length_pos i)
    (Nat.le_trans (Nat.le_add_left ..) (l.bounded i))⟩
  have zeroStart : l.start j = 0 := Nat.eq_zero_of_le_zero lower
  clear lower
  have jzero : j.val = 0 := by
    by_contra h
    have sep := l.separated ⟨0, by have := j.isLt; omega⟩ j (show 0 < j.val by omega)
    have pos := d.length_pos ⟨0, by have := j.isLt; omega⟩
    omega
  obtain ⟨m, hm⟩ := i
  induction m with
  | zero =>
    have eq : (⟨0, hm⟩ : Fin k) = j := Fin.ext jzero.symm
    rw [eq, zeroStart, jzero]
    simp [prefixSize]
  | succ m ih =>
    have hlt : m < k := by omega
    have touch := l.touching ⟨m, hlt⟩ ⟨m + 1, hm⟩ rfl
    change l.start ⟨m + 1, hm⟩ = d.prefixSize (m + 1)
    rw [← touch, show d.prefixSize (m + 1) = d.prefixSize m + d.length ⟨m, hlt⟩ from
      d.prefix_step ⟨m, hlt⟩, ih hlt]

theorem Layout.size_eq (d : Expansion q) {n : ℕ} (l : d.Layout n) :
    n = d.prefixSize k := by
  have h := Fintype.card_congr l.coordinates
  simpa [Fintype.card_sigma, d.prefix_eq_sum k le_rfl] using h.symm

theorem Layout.cast_pos (d : Expansion q) {n : ℕ} (l : d.Layout n) (i : Fin k)
    (r : Fin (d.length i)) :
    (l.pos i r).cast (l.size_eq d) = d.layout.pos i r := by
  apply Fin.ext
  change l.start i + r.val = d.prefixSize i.val + r.val
  rw [l.start_eq d]

theorem Layout.realizes_expandedWord (d : Expansion q) {n : ℕ} (l : d.Layout n)
    {p : Mate n} (h : l.Realizes p) : p.RealizesList d.word := by
  have size : d.word.length = n := (d.layout.expand.length_leximinWord).trans (l.size_eq d).symm
  refine ⟨size, fun x y => ?_⟩
  have commute (i : Fin n) : (p i).cast (l.size_eq d) = d.layout.expand (i.cast (l.size_eq d)) := by
    obtain ⟨⟨j, r⟩, eq⟩ := l.coordinates.surjective i
    change l.pos j r = i at eq
    rw [← eq, h j r, l.cast_pos d, l.cast_pos d]
    exact (d.layout.expand_realizes j r).symm
  have old := d.layout.expand.realizesList_leximinWord.2 x y
  change (d.word.get x = d.word.get y ↔
    x = y ∨ d.layout.expand (x.cast d.layout.expand.length_leximinWord) =
      y.cast d.layout.expand.length_leximinWord) at old
  rw [old]
  refine or_congr Iff.rfl ⟨fun he => ?_, fun he => ?_⟩
  · apply Fin.cast_injective (l.size_eq d)
    rwa [commute (x.cast size)]
  · exact congrArg (Fin.cast (l.size_eq d)) he |> (commute (x.cast size)).symm.trans

end Expansion

/-- Contracting any matching and expanding the recorded lengths and orientations
gives the same leximin word. -/
theorem contractionData_word (p : Mate n) : p.contractionData.word = p.leximinWord :=
  (realizesList_leximin_iff
    (p.contractionLayout.realizes_expandedWord _ p.contractionLayout_realizes)).mp
      p.contractionData.word_leximin

/-- The canonical layout always has maximal boundaries. -/
theorem contractionLayout_maximal (p : Mate n) : p.contractionLayout.Maximal p := by
  intro i j step join
  have cls (t : Fin p.starts.card) (r : Fin (p.contractionData.length t)) :
      p.startIndex (p.contractionLayout.pos t r) = t := by
    have mem : p.SameBlock (p.startPosition t) (p.contractionLayout.pos t r) := by
      apply (p.sameBlock_iff_halfOpen _ _).mpr
      rw [p.startPosition_is_start]
      change (p.startPosition t).val ≤ (p.startPosition t).val + r.val ∧
        (p.startPosition t).val + r.val < (p.startPosition t).val + p.width (p.startPosition t)
      have hr : r.val < p.width (p.startPosition t) := r.isLt
      omega
    exact (startIndex_eq_iff.mpr mem).symm.trans (p.startIndex_position t)
  have eq := startIndex_eq_iff.mpr (Relation.EqvGen.rel _ _ join)
  rw [cls, cls] at eq
  exact (show i ≠ j by intro h; rw [h] at step; omega) eq

/-- The expansion's boundary predicate is independent of the actual long lengths. -/
def Expansion.BoundaryJoins {q : Mate k} (d : Expansion q) (i j : Fin k) : Prop :=
  q i ≠ j ∧
      (((q i).val + 1 = (q j).val ∧ (d.reversed i = false ∨ d.length i = 1) ∧
          (d.reversed j = false ∨ d.length j = 1)) ∨
       ((q j).val + 1 = (q i).val ∧ (d.reversed i = true ∨ d.length i = 1) ∧
          (d.reversed j = true ∨ d.length j = 1)))

def Expansion.MaximalTemplate {q : Mate k} (d : Expansion q) : Prop :=
  ∀ i j : Fin k, i.val + 1 = j.val → ¬ d.BoundaryJoins i j

theorem Expansion.Layout.maximal_iff {q : Mate k} {d : Expansion q} {n : ℕ}
    (l : d.Layout n) {p : Mate n} (real : l.Realizes p) :
    l.Maximal p ↔ d.MaximalTemplate := by
  constructor <;> intro h i j step
  · exact fun hb => h i j step ((l.boundary_join_iff real step).mpr hb)
  · exact fun hj => h i j step ((l.boundary_join_iff real step).mp hj)

theorem contractionData_maximal (p : Mate n) : p.contractionData.MaximalTemplate :=
  (p.contractionLayout.maximal_iff p.contractionLayout_realizes).mp p.contractionLayout_maximal

theorem realizesList_unique {p q : Mate n} {w : List α} (hp : p.RealizesList w)
    (hq : q.RealizesList w) : p = q := by
  apply eq_of_toFun_eq
  funext i
  let x := i.cast hp.1.symm
  let y := (p i).cast hp.1.symm
  have ex : x.cast hp.1 = i := by simp [x]
  have ey : y.cast hp.1 = p i := by simp [y]
  have e : w.get x = w.get y := (hp.2 x y).mpr (Or.inr (by rw [ex, ey]))
  rcases (hq.2 x y).mp e with same | mate
  · exact False.elim (p.ne_self i (ey.symm.trans ((congrArg (Fin.cast hp.1) same).symm.trans ex)))
  · change q (x.cast hp.1) = y.cast hp.1 at mate
    exact (by rw [ex, ey] at mate; exact mate.symm)

theorem Expansion.eq_of_length_reversed {q : Mate k} {d e : Expansion q}
    (hl : d.length = e.length) (hr : d.reversed = e.reversed) : d = e := by
  cases d
  cases e
  cases hl
  cases hr
  rfl

end Mate

/-- The ordered contracted occurrences, with one positive length and one
orientation shared by the two occurrences of each contracted letter. -/
abbrev ExpansionCode := Σ k, Σ q : Mate k, Mate.Expansion q

namespace ExpansionCode

noncomputable def ofMate (p : Mate n) : ExpansionCode := ⟨p.starts.card, p.contract, p.contractionData⟩

noncomputable def word (c : ExpansionCode) : List ℕ := c.2.2.word

def Maximal (c : ExpansionCode) : Prop := c.2.2.MaximalTemplate

theorem word_leximin (c : ExpansionCode) : Leximin c.word := c.2.2.word_leximin

theorem word_occursTwice (c : ExpansionCode) : OccursTwice c.word := c.2.2.word_occursTwice

theorem ofMate_maximal (p : Mate n) : (ofMate p).Maximal := p.contractionData_maximal

theorem ofMate_word (p : Mate n) : (ofMate p).word = p.leximinWord := p.contractionData_word

/-- An order-preserving identification of the occurrence indices that
respects mate, length and reversal gives equality of codes. -/
theorem eq_of_orderIso {k m : ℕ} {q : Mate k} {p : Mate m} {d : q.Expansion} {e : p.Expansion}
    (f : Fin k ≃o Fin m) (mate : ∀ i, p (f i) = f (q i))
    (len : ∀ i, e.length (f i) = d.length i)
    (rev : ∀ i, e.reversed (f i) = d.reversed i) :
    (⟨k, q, d⟩ : ExpansionCode) = ⟨m, p, e⟩ := by
  have size : k = m := by simpa using Fintype.card_congr f.toEquiv
  subst m
  have eq : f = OrderIso.refl _ := Subsingleton.elim _ _
  subst f
  have eqMate : p = q := Mate.eq_of_toFun_eq (funext mate)
  subst p
  have dataEq : e = d := Mate.Expansion.eq_of_length_reversed (funext len) (funext rev)
  subst e
  rfl

theorem of_layout {k n : ℕ} {q : Mate k} {d : q.Expansion} (l : d.Layout n)
    {p : Mate n} (real : l.Realizes p) (maximal : l.Maximal p) :
    (⟨k, q, d⟩ : ExpansionCode) = ofMate p :=
  eq_of_orderIso (l.recoverIndices real maximal) (l.recoverIndices_mate real maximal)
    (l.recover_length real maximal) (l.recover_reversed real maximal)

/-- Expansion followed by contraction recovers the same canonical code. -/
theorem of_expansion (c : ExpansionCode) (h : c.Maximal) :
    ofMate c.2.2.layout.expand = c := by
  rcases c with ⟨k, q, d⟩
  have real := d.layout.expand_realizes
  exact (of_layout d.layout real ((d.layout.maximal_iff real).mpr h)).symm

theorem word_injective_of_maximal {a b : ExpansionCode} (ha : a.Maximal) (hb : b.Maximal)
    (h : a.word = b.word) : a = b := by
  obtain ⟨k, q, d⟩ := a
  obtain ⟨k', q', d'⟩ := b
  let p := d.layout.expand
  let p' := d'.layout.expand
  have h₁ : p.RealizesList d.word := p.realizesList_leximinWord
  have h₂ : p'.RealizesList d'.word := p'.realizesList_leximinWord
  change d.word = d'.word at h
  have size : d.prefixSize k = d'.prefixSize k' := h₁.1.symm.trans ((congrArg List.length h).trans h₂.1)
  let layout : d'.Layout (d.prefixSize k) :=
    { start := d'.layout.start
      bounded := fun i => (d'.layout.bounded i).trans_eq size.symm
      separated := d'.layout.separated
      touching := d'.layout.touching
      covers := fun x => d'.layout.covers (x.cast size) }
  have transport (i : Fin k') (r : Fin (d'.length i)) :
      layout.pos i r = (d'.layout.pos i r).cast size.symm := Fin.ext rfl
  have real' : layout.Realizes p := by
    intro i r
    apply Fin.cast_injective size
    rw [transport i r, transport (q' i) (d'.mateOffset i r), Fin.cast_cast]
    have commute (t : Fin (d.prefixSize k)) : (p t).cast size = p' (t.cast size) := by
      let x := t.cast h₁.1.symm
      let y := (p t).cast h₁.1.symm
      have equal : d.word.get x = d.word.get y := (h₁.2 x y).mpr (Or.inr (by simp [x, y]))
      have both : p'.RealizesList d.word := h.symm ▸ h₂
      have alt := (both.2 x y).mp equal
      rcases alt with ex | ex
      · exact False.elim (p.ne_self t (Fin.ext (congrArg (fun z : Fin d.word.length => z.val) ex.symm)))
      · exact ex.symm
    rw [commute]
    change d'.layout.expand (d'.layout.pos i r) = d'.layout.pos (q' i) (d'.mateOffset i r)
    exact d'.layout.expand_realizes i r
  have decode : (⟨k', q', d'⟩ : ExpansionCode) = ofMate p :=
    of_layout layout real' ((layout.maximal_iff real').mpr hb)
  exact (of_expansion ⟨k, q, d⟩ ha).symm.trans decode.symm

/-- The contraction and expansion equivalence with all leximin double-occurrence
words. Restricting it to index-two words uses the same canonical codes. -/
noncomputable def leximinEquiv :
    {c : ExpansionCode // c.Maximal} ≃ {w : List ℕ // OccursTwice w ∧ Leximin w} :=
  Equiv.ofBijective (fun c => ⟨c.val.word, c.val.word_occursTwice, c.val.word_leximin⟩) (by
    constructor
    · intro a b eq
      exact Subtype.ext (word_injective_of_maximal a.property b.property (congrArg Subtype.val eq))
    · rintro ⟨w, twice, leximin⟩
      obtain ⟨p, hp⟩ := Mate.exists_realizing_mate twice
      have hp' : p.RealizesList w := ⟨rfl, hp⟩
      exact ⟨⟨ofMate p, ofMate_maximal p⟩,
        Subtype.ext ((ofMate_word p).trans ((Mate.realizesList_leximin_iff hp').mp leximin).symm)⟩)

noncomputable def indexTwoEquiv :
    {c : ExpansionCode // c.Maximal ∧ IndexTwo c.word} ≃
      {w : List ℕ // OccursTwice w ∧ Leximin w ∧ IndexTwo w} :=
  Equiv.ofBijective (fun c => ⟨c.val.word, c.val.word_occursTwice, c.val.word_leximin, c.property.2⟩) (by
    constructor
    · intro a b eq
      exact Subtype.ext (word_injective_of_maximal a.property.1 b.property.1 (congrArg Subtype.val eq))
    · rintro ⟨w, twice, leximin, idx⟩
      obtain ⟨⟨c, maximal⟩, eq⟩ := leximinEquiv.surjective ⟨w, twice, leximin⟩
      have ew : c.word = w := congrArg Subtype.val eq
      exact ⟨⟨c, maximal, ew.symm ▸ idx⟩, Subtype.ext ew⟩)

end ExpansionCode
end DoubleOccurrence
