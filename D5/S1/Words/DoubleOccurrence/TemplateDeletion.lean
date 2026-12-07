/- GID: D5/S1/Words/DoubleOccurrence/TemplateDeletion
   generality: G
   mirror-B: D5/B/S1/Words/DoubleOccurrence/TemplateDeletion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Deleting a paired block from an expansion realizes the reduced word. -/

import D5.S1.Words.DoubleOccurrence.Leximin

namespace DoubleOccurrence
namespace Mate

/-- Transport equality classes to a word whose length is the mate's domain. -/
theorem realizesList_at_length {p : Mate n} {w : List α} (h : p.RealizesList w) :
    ∃ r : Mate w.length, r.Realizes w ∧
      ∀ i : Fin w.length, (r i).cast h.1 = p (i.cast h.1) := by
  let e := finCongr h.1
  let r : Mate w.length :=
    { toFun := fun i => e.symm (p (e i))
      involutive := fun i => by dsimp only; rw [e.apply_symm_apply, apply_apply, e.symm_apply_apply]
      ne_self := fun i eq => p.ne_self (e i) (by
        have he := congrArg e eq
        simpa only [e.apply_symm_apply] using he) }
  have comm (i : Fin w.length) : (r i).cast h.1 = p (i.cast h.1) :=
    e.apply_symm_apply _
  refine ⟨r, fun i j => ?_, comm⟩
  have h₁ := h.2 i j
  rw [← comm] at h₁
  exact h₁.trans (or_congr Iff.rfl ⟨fun e => Fin.cast_injective h.1 e, congrArg (Fin.cast h.1)⟩)

theorem Paired.wholePattern {w : List α} {p : Mate w.length} (real : p.Realizes w)
    {half : ℕ} (h : p.Paired 0 half half) (size : w.length = half + half) : WholePattern w := by
  apply reduces_nil_iff.mp
  have eq : w.take 0 ++ slice w (0 + half) (half - (0 + half)) ++ w.drop (half + half) = [] := by
    simp [slice, ← size]
  exact eq ▸ paired_reduces real h

/-- An adjacent cut fails to join precisely when the endpoints cannot be in the
same maximal interval. A whole repeat or return has a unique such cut. -/
theorem wholePattern_iff_one_cut {w : List α} {p : Mate w.length} (real : p.Realizes w) :
    WholePattern w ↔ ∃! c : ℕ, c + 1 < w.length ∧ ¬ p.JoinAt c := by
  constructor
  · intro hw
    obtain ⟨half, hp, size⟩ := paired_of_wholePattern real hw
    have pos := hp.positive
    have bound : 0 + half ≤ w.length := by omega
    let x : Fin w.length := ⟨0, by omega⟩
    let y : Fin w.length := ⟨half, by omega⟩
    have left (t : Fin w.length) (ht : t.val < half) : p.SameBlock x t := by
      have h := hp.sameBlock ⟨0, pos⟩ ⟨t.val, ht⟩
      have eq : position 0 bound (⟨t.val, ht⟩ : Fin half) = t := Fin.ext (by simp)
      rw [eq] at h
      exact h
    have right (t : Fin w.length) (ht : half ≤ t.val) : p.SameBlock (p x) t := by
      have hmem := (hp.mate_mem_iff' t).mpr ⟨ht, by have := t.isLt; omega⟩
      have h := sameBlock_mate (left (p t) (by simpa using hmem.2))
      simpa only [apply_apply] using h
    refine ⟨half - 1, ⟨by omega, ?_⟩, ?_⟩
    · rintro ⟨i, j, ei, ej, h⟩
      have ha := left i (by omega)
      have hb := right j (by omega)
      exact p.not_sameBlock_mate x (.trans _ _ _ (.trans _ _ _ ha (.rel _ _ h)) (.symm _ _ hb))
    · rintro c ⟨bound, notJoin⟩
      by_contra ne
      let i : Fin w.length := ⟨c, by omega⟩
      let j : Fin w.length := ⟨c + 1, bound⟩
      have same : p.SameBlock i j := by
        by_cases hl : c + 1 < half
        · exact .trans _ _ _ (.symm _ _ (left i (by dsimp [i]; omega))) (left j hl)
        · have hr : half ≤ c := by omega
          exact .trans _ _ _ (.symm _ _ (right i hr)) (right j (by dsimp [j]; omega))
      exact notJoin ⟨i, j, rfl, rfl, joined_of_sameBlock_step same rfl⟩
  · rintro ⟨c, ⟨hc, hn⟩, unique⟩
    let zero : Fin w.length := ⟨0, by omega⟩
    let next : Fin w.length := ⟨c + 1, hc⟩
    have join (s : ℕ) (hs : s + 1 < w.length) (ne : s ≠ c) : p.JoinAt s := by
      by_contra h
      exact ne (unique s ⟨hs, h⟩)
    have left (x : Fin w.length) (hx : x.val ≤ c) : p.SameBlock zero x :=
      (sameBlock_iff_joinAt (by change 0 ≤ x.val; omega)).mpr (fun s _ hs =>
        join s (by have := x.isLt; omega) (by omega))
    have right (x : Fin w.length) (hx : c < x.val) : p.SameBlock next x :=
      (sameBlock_iff_joinAt (by change c + 1 ≤ x.val; omega)).mpr (fun s hs ht =>
        join s (by have := x.isLt; omega) (by change c + 1 ≤ s at hs; omega))
    have mateRight : c < (p zero).val := by
      by_contra hn
      exact p.not_sameBlock_mate zero (left _ (by omega))
    have zlt : zero < p zero := by change 0 < (p zero).val; omega
    obtain ⟨a, b, len, maxpair, ha, -⟩ := p.exists_maximalPair_of_lt_mate zero zlt
    have aZero : a = 0 := Nat.eq_zero_of_le_zero ha
    subst a
    obtain ⟨hp, block⟩ := maxpair
    change ∀ x : Fin w.length, p.SameBlock zero x ↔ 0 ≤ x.val ∧ x.val < 0 + len at block
    have len_eq : len = c + 1 := by
      have up := (block ⟨c, by omega⟩).mp (left ⟨c, by omega⟩ le_rfl)
      have down : ¬ p.SameBlock zero next := fun h =>
        (by have hside := (sameBlock_same_side_of_not_joinAt hn h).mp (show zero.val ≤ c from Nat.zero_le _)
            change c + 1 ≤ c at hside
            omega)
      have hn := (block next).not.mp down
      have up : c < 0 + len := up.2
      change ¬ (0 ≤ c + 1 ∧ c + 1 < 0 + len) at hn
      omega
    have rest (x : Fin w.length) (hx : c < x.val) : b ≤ x.val ∧ x.val < b + len := by
      have same : p.SameBlock (p zero) x :=
        .trans _ _ _ (.symm _ _ (right _ mateRight)) (right x hx)
      have eq : p.SameBlock zero (p x) := by simpa only [apply_apply] using sameBlock_mate same
      exact (hp.mate_mem_iff' x).mp ((block _).mp eq)
    have lb := rest next (by change c < c + 1; omega)
    have hb := rest ⟨w.length - 1, by omega⟩ (by dsimp; omega)
    have b_eq : b = len := by
      have hsep := hp.separated
      change b ≤ c + 1 ∧ _ at lb
      omega
    have size : w.length = len + len := by
      have bound := hp.bounded
      change b ≤ w.length - 1 ∧ w.length - 1 < b + len at hb
      omega
    rw [b_eq] at hp
    exact hp.wholePattern real size

namespace Expansion

variable {q : Mate k} {d : Expansion q} {n : ℕ}

theorem Layout.pos_lt_iff (l : d.Layout n) {i j : Fin k}
    (r : Fin (d.length i)) (s : Fin (d.length j)) :
    l.pos i r < l.pos j s ↔ i < j ∨ (i = j ∧ r.val < s.val) := by
  change l.start i + r.val < l.start j + s.val ↔ _
  rcases lt_trichotomy i j with h | rfl | h
  · have sep := l.separated _ _ h
    have := r.isLt
    exact ⟨fun _ => Or.inl h, fun _ => by omega⟩
  · simp
  · have sep := l.separated _ _ h
    have := s.isLt
    exact ⟨fun he => False.elim (by omega), fun he => he.elim
      (fun h' => False.elim (lt_asymm h h')) (fun h' => False.elim (ne_of_gt h h'.1))⟩

/-- An expanded word has one maximal pair exactly when its contracted layout
has one unjoined occurrence boundary. -/
theorem Layout.one_cut_iff (l : d.Layout n) {p : Mate n} (real : l.Realizes p) :
    (∃! c : ℕ, c + 1 < n ∧ ¬ p.JoinAt c) ↔
      ∃! j : Fin k, ∃ i : Fin k, i.val + 1 = j.val ∧ ¬ d.BoundaryJoins i j := by
  have boundary (i j : Fin k) (step : i.val + 1 = j.val) :
      p.JoinAt (l.start j - 1) ↔ d.BoundaryJoins i j := by
    have touch := l.touching _ _ step
    have pos := d.length_pos i
    let r : Fin (d.length i) := ⟨d.length i - 1, by omega⟩
    let s : Fin (d.length j) := ⟨0, d.length_pos j⟩
    have eq₁ : (l.pos i r).val = l.start j - 1 := by simp [r]; omega
    have eq₂ : (l.pos j s).val = l.start j - 1 + 1 := by simp [s]; omega
    unfold BoundaryJoins
    rw [← l.boundary_join_iff real step]
    constructor
    · rintro ⟨x, y, hx, hy, h⟩
      rwa [show x = l.pos i r from Fin.ext (hx.trans eq₁.symm),
        show y = l.pos j s from Fin.ext (hy.trans eq₂.symm)] at h
    · exact fun h => ⟨_, _, eq₁, eq₂, h⟩
  have make (j : Fin k) (hj : ∃ i : Fin k, i.val + 1 = j.val ∧ ¬ d.BoundaryJoins i j) :
      l.start j - 1 + 1 < n ∧ ¬ p.JoinAt (l.start j - 1) := by
    obtain ⟨i, step, h⟩ := hj
    have touch := l.touching i j step
    have := d.length_pos i
    have := d.length_pos j
    have := l.bounded j
    exact ⟨by omega, fun e => h ((boundary _ _ step).mp e)⟩
  have read (c : ℕ) (hc : c + 1 < n) (hn : ¬ p.JoinAt c) :
      ∃ j : Fin k, l.start j - 1 = c ∧ ∃ i : Fin k, i.val + 1 = j.val ∧ ¬ d.BoundaryJoins i j := by
    obtain ⟨⟨i, r⟩, ix⟩ := l.coordinates.surjective ⟨c, by omega⟩
    obtain ⟨⟨j, s⟩, jx⟩ := l.coordinates.surjective ⟨c + 1, hc⟩
    change l.pos i r = _ at ix
    change l.pos j s = _ at jx
    have x : (l.pos i r).val = c := congrArg Fin.val ix
    have y : (l.pos j s).val = c + 1 := congrArg Fin.val jx
    by_cases he : i = j
    · subst j
      have step : r.val + 1 = s.val := by simp only [Layout.pos_val] at x y; omega
      exact False.elim (hn ⟨_, _, x, y, l.internal_join real step⟩)
    · have ⟨step, _, hs⟩ := (l.step_iff he r s).mp (by omega)
      have eq : l.start j - 1 = c := by simp only [Layout.pos_val] at y; omega
      exact ⟨j, eq, i, step, fun hb => hn (eq ▸ (boundary _ _ step).mpr hb)⟩
  have inj (i j : Fin k) (h₁ : 0 < l.start i) (h₂ : 0 < l.start j)
      (eq : l.start i - 1 = l.start j - 1) : i = j := by
    rcases lt_trichotomy i j with lt | eq | gt
    · have := l.separated _ _ lt
      have := d.length_pos i
      omega
    · exact eq
    · have := l.separated _ _ gt
      have := d.length_pos j
      omega
  have pos (j : Fin k) (h : ∃ i : Fin k, i.val + 1 = j.val ∧ ¬ d.BoundaryJoins i j) :
      0 < l.start j := by
    obtain ⟨i, step, -⟩ := h
    have := l.touching i j step
    have := d.length_pos i
    omega
  constructor
  · rintro ⟨c, ⟨b, h⟩, unique⟩
    obtain ⟨j, he, hj⟩ := read c b h
    exact ⟨j, hj, fun t ht => inj t j (pos t ht) (pos j hj) ((unique _ (make t ht)).trans he.symm)⟩
  · rintro ⟨j, hj, unique⟩
    refine ⟨l.start j - 1, make j hj, ?_⟩
    rintro c ⟨b, h⟩
    obtain ⟨t, eq, ht⟩ := read c b h
    rw [unique t ht] at eq
    exact eq.symm

def OneCut (d : Expansion q) : Prop :=
  ∃! j : Fin k, ∃ i : Fin k, i.val + 1 = j.val ∧ ¬ d.BoundaryJoins i j

theorem Layout.wholePattern_iff (l : d.Layout n) {p : Mate n} (real : l.Realizes p)
    {w : List α} (letters : p.RealizesList w) :
    WholePattern w ↔ d.OneCut := by
  obtain ⟨r, hr, comm⟩ := realizesList_at_length letters
  unfold OneCut
  rw [wholePattern_iff_one_cut hr, ← l.one_cut_iff real]
  have step_iff (c : ℕ) : r.JoinAt c ↔ p.JoinAt c := by
    constructor
    · rintro ⟨x, y, hx, hy, joined⟩
      refine ⟨x.cast letters.1, y.cast letters.1, hx, hy, joined.1, ?_, ?_⟩
      · rw [← comm, ← comm]
        exact joined.2.1
      · rw [← comm]
        exact fun e => joined.2.2 (Fin.cast_injective letters.1 e)
    · rintro ⟨x, y, hx, hy, joined⟩
      let a := x.cast letters.1.symm
      let b := y.cast letters.1.symm
      have ea : a.cast letters.1 = x := by simp [a]
      have eb : b.cast letters.1 = y := by simp [b]
      have ax : (r a).cast letters.1 = p x := (comm a).trans (congrArg (fun i => p i) ea)
      have by' : (r b).cast letters.1 = p y := (comm b).trans (congrArg (fun i => p i) eb)
      refine ⟨a, b, hx, hy, joined.1, ?_, ?_⟩
      · have adj := joined.2.1
        rw [← ax, ← by'] at adj
        exact adj
      · intro e
        exact joined.2.2 (ax.symm.trans ((congrArg (Fin.cast letters.1) e).trans eb))
  simp only [letters.1, step_iff]

end Expansion

/-- Surviving contracted occurrences after deleting a letter and its mate. -/
def surviving (q : Mate k) (drop : Fin k) : Finset (Fin k) :=
  Finset.univ.filter (fun i => i ≠ drop ∧ i ≠ q drop)

@[simp] theorem mem_surviving {q : Mate k} {drop i : Fin k} :
    i ∈ q.surviving drop ↔ i ≠ drop ∧ i ≠ q drop := by
  simp [surviving]

theorem mate_mem_surviving {q : Mate k} {drop i : Fin k} (h : i ∈ q.surviving drop) :
    q i ∈ q.surviving drop := by
  obtain ⟨a, b⟩ := mem_surviving.mp h
  exact mem_surviving.mpr ⟨fun e => b (by rw [← e, apply_apply]),
    fun e => a (q.involutive.injective e)⟩

def survivor (q : Mate k) (drop : Fin k) : Fin (q.surviving drop).card ↪o Fin k :=
  (q.surviving drop).orderEmbOfFin rfl

@[simp] theorem survivor_mem (q : Mate k) (drop : Fin k) (i : Fin (q.surviving drop).card) :
    q.survivor drop i ∈ q.surviving drop := (q.surviving drop).orderEmbOfFin_mem rfl i

theorem survivor_range (q : Mate k) (drop : Fin k) (i : Fin k) :
    (∃ j, q.survivor drop j = i) ↔ i ∈ q.surviving drop := by
  change i ∈ Set.range (q.survivor drop) ↔ _
  rw [survivor, Finset.range_orderEmbOfFin]
  rfl

/-- Restrict the mate to the surviving occurrences in their induced order. -/
def delete (q : Mate k) (drop : Fin k) : Mate (q.surviving drop).card where
  toFun i := ((q.surviving drop).orderIsoOfFin rfl).symm
    ⟨q (q.survivor drop i), mate_mem_surviving (q.survivor_mem drop i)⟩
  involutive i := by
    let e := (q.surviving drop).orderIsoOfFin rfl
    change e.symm ⟨q ((e (e.symm ⟨q (e i).val, _⟩)).val), _⟩ = i
    apply e.injective
    rw [e.apply_symm_apply]
    apply Subtype.ext
    change q ((e (e.symm ⟨q (e i).val, _⟩)).val) = (e i).val
    rw [e.apply_symm_apply, apply_apply]
  ne_self i := by
    let e := (q.surviving drop).orderIsoOfFin rfl
    change e.symm ⟨q (e i).val, _⟩ ≠ i
    intro eq
    have h := congrArg (fun j => (e j).val) eq
    rw [e.apply_symm_apply] at h
    exact q.ne_self _ h

@[simp] theorem survivor_delete (q : Mate k) (drop : Fin k) (i : Fin (q.surviving drop).card) :
    q.survivor drop (q.delete drop i) = q (q.survivor drop i) := by
  change ((q.surviving drop).orderIsoOfFin rfl
    (((q.surviving drop).orderIsoOfFin rfl).symm ⟨_, _⟩)).val = _
  rw [OrderIso.apply_symm_apply]

namespace Expansion

variable {q : Mate k}

/-- The surviving occurrence lengths and flags after deleting a contracted pair. -/
def delete (d : Expansion q) (drop : Fin k) : (q.delete drop).Expansion where
  length i := d.length (q.survivor drop i)
  length_pos i := d.length_pos _
  length_mate i := by rw [q.survivor_delete, d.length_mate]
  reversed i := d.reversed (q.survivor drop i)
  reversed_mate i := by rw [q.survivor_delete, d.reversed_mate]
  singleton_forward i h := d.singleton_forward _ h

variable {d : Expansion q} {n : ℕ}

private theorem keep_eq_iff {p : Mate n} {w rest : List α} (letters : p.RealizesList w)
    (embed : Fin rest.length ↪ Fin w.length) (get : ∀ i, rest.get i = w.get (embed i))
    (eqLen : rest.length = m)
    (small : Mate m) (map : Fin m → Fin n)
    (align : ∀ i : Fin rest.length, (embed i).cast letters.1 = map (i.cast eqLen))
    (comm : ∀ i, p (map i) = map (small i)) (inj : Function.Injective map) :
    small.RealizesList rest := by
  refine ⟨eqLen, fun x y => ?_⟩
  rw [get x, get y, letters.2, align, align, comm]
  exact or_congr ⟨fun h => embed.injective h, congrArg _⟩
    ⟨fun h => inj h, congrArg map⟩

/-- Two increasing enumerations of the same finite set agree up to the size
equality of their domains. -/
private theorem align_increasing {a b : ℕ} {f : Fin a → Fin n} {g : Fin b → Fin n}
    (hf : StrictMono f) (hg : StrictMono g) (range : Set.range f = Set.range g) :
    ∃ he : a = b, ∀ i, f i = g (i.cast he) := by
  let e₁ := OrderIso.ofSurjective (OrderEmbedding.ofStrictMono
    (fun i : Fin a => (⟨f i, ⟨i, rfl⟩⟩ : Set.range f)) hf)
    (fun ⟨_, i, hi⟩ => ⟨i, Subtype.ext hi⟩)
  let e₂ := OrderIso.ofSurjective (OrderEmbedding.ofStrictMono
    (fun i : Fin b => (⟨g i, range.symm ▸ ⟨i, rfl⟩⟩ : Set.range f)) hg)
    (fun x => by
      have hx : x.val ∈ Set.range g := range ▸ x.property
      obtain ⟨i, hi⟩ := hx
      exact ⟨i, Subtype.ext hi⟩)
  let e : Fin a ≃o Fin b := e₁.trans e₂.symm
  have he : a = b := by simpa using Fintype.card_congr e.toEquiv
  have eq : e = Fin.castOrderIso he := Subsingleton.elim ..
  refine ⟨he, fun i => ?_⟩
  have h : e₂ (e i) = e₁ i := e₂.apply_symm_apply _
  rw [eq] at h
  exact (congrArg Subtype.val h).symm

/-- Deleting an occurrence and its mate at the core level gives the mate
of the actual filtered list, with the surviving lengths and flags. -/
theorem Layout.realizes_deletedWord (l : d.Layout n) {p : Mate n} (real : l.Realizes p)
    {w : List α} (letters : p.RealizesList w) (drop : Fin k) (keep : α → Bool)
    (hkeep : ∀ i : Fin w.length, keep (w.get i) = true ↔
      (l.coordinates.symm (i.cast letters.1)).1 ∈ q.surviving drop) :
    (d.delete drop).layout.expand.RealizesList (w.filter keep) := by
  let d' := d.delete drop
  let l' := d'.layout
  let embed : Fin (q.surviving drop).card ↪o Fin k := q.survivor drop
  let old (x : Fin (d'.prefixSize (q.surviving drop).card)) :=
    let c := l'.coordinates.symm x
    l.pos (embed c.1) c.2
  have act (i : Fin (q.surviving drop).card) (r : Fin (d'.length i)) :
      old (l'.pos i r) = l.pos (embed i) r := by
    change l.pos (embed (l'.coordinates.symm (l'.coordinates ⟨i, r⟩)).1)
      (l'.coordinates.symm (l'.coordinates ⟨i, r⟩)).2 = _
    rw [l'.coordinates.symm_apply_apply]
  have increasing : StrictMono old := by
    intro x y hxy
    obtain ⟨⟨i, r⟩, rfl⟩ := l'.coordinates.surjective x
    obtain ⟨⟨j, s⟩, rfl⟩ := l'.coordinates.surjective y
    change l'.pos i r < l'.pos j s at hxy
    change old (l'.pos i r) < old (l'.pos j s)
    rw [act, act]
    exact (l.pos_lt_iff (i := embed i) (j := embed j) r s).mpr
      (((l'.pos_lt_iff r s).mp hxy).imp (fun h => embed.strictMono h)
        (fun h => ⟨congrArg embed h.1, h.2⟩))
  have cover (x : Fin n) : (∃ z, old z = x) ↔
      (l.coordinates.symm x).1 ∈ q.surviving drop := by
    obtain ⟨⟨i, r⟩, rfl⟩ := l.coordinates.surjective x
    rw [l.coordinates.symm_apply_apply]
    constructor
    · rintro ⟨z, eq⟩
      obtain ⟨⟨j, s⟩, rfl⟩ := l'.coordinates.surjective z
      change old (l'.pos j s) = l.pos i r at eq
      rw [act] at eq
      have hc := l.coordinates.injective (show l.coordinates ⟨embed j, s⟩ = l.coordinates ⟨i, r⟩ from eq)
      have e := congrArg Sigma.fst hc
      exact e ▸ q.survivor_mem drop j
    · intro hi
      obtain ⟨j, eq⟩ := (q.survivor_range drop i).mpr hi
      have e : embed j = i := eq
      let s : Fin (d'.length j) := r.cast (congrArg d.length e).symm
      refine ⟨l'.pos j s, (act j s).trans (Fin.ext ?_)⟩
      change l.start (embed j) + r.val = l.start i + r.val
      exact congrArg (fun u => l.start u + r.val) e
  have commute (x : Fin (d'.prefixSize (q.surviving drop).card)) :
      p (old x) = old (l'.expand x) := by
    obtain ⟨⟨i, r⟩, rfl⟩ := l'.coordinates.surjective x
    change p (old (l'.pos i r)) = old (l'.expand (l'.pos i r))
    rw [act, l'.expand_realizes i r, act]
    refine (real (embed i) r).trans ?_
    apply Fin.ext
    have hmate : embed (q.delete drop i) = q (embed i) := q.survivor_delete drop i
    change l.start (q (embed i)) + (d.mateOffset (embed i) r).val =
      l.start (embed (q.delete drop i)) + (d'.mateOffset i r).val
    exact congrArg (fun j => l.start j + (d.mateOffset (embed i) r).val) hmate.symm
  obtain ⟨e, e_inc, e_cover, get⟩ := filter_positions w keep
  let f (x : Fin (w.filter keep).length) := (e x).cast letters.1
  have f_inc : StrictMono f := fun _ _ h => e_inc _ _ h
  have f_cover (x : Fin n) : (∃ z, f z = x) ↔
      (l.coordinates.symm x).1 ∈ q.surviving drop := by
    let z := x.cast letters.1.symm
    have eq : z.cast letters.1 = x := by simp [z]
    rw [← eq, ← hkeep z, ← e_cover z]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, Fin.cast_injective letters.1 hi⟩,
      fun ⟨i, hi⟩ => ⟨i, congrArg (Fin.cast letters.1) hi⟩⟩
  have ranges : Set.range f = Set.range old := by
    ext x
    exact (f_cover x).trans (cover x).symm
  obtain ⟨size, align⟩ := align_increasing f_inc increasing ranges
  exact keep_eq_iff letters e get size l'.expand old align commute increasing.injective

theorem Layout.index_interval_iff (l : d.Layout n) (i : Fin k) (x : Fin n) :
    (l.coordinates.symm x).1 = i ↔ l.start i ≤ x.val ∧ x.val < l.start i + d.length i := by
  obtain ⟨⟨j, r⟩, rfl⟩ := l.coordinates.surjective x
  rw [l.coordinates.symm_apply_apply]
  change j = i ↔ l.start i ≤ l.start j + r.val ∧ l.start j + r.val < l.start i + d.length i
  have hr := r.isLt
  rcases lt_trichotomy i j with h | rfl | h
  · have hs := l.separated _ _ h
    exact ⟨fun e => (ne_of_lt h e.symm).elim, fun h => by omega⟩
  · simp only [true_iff]
    omega
  · have hs := l.separated _ _ h
    exact ⟨fun e => (ne_of_lt h e).elim, fun h => by omega⟩

theorem Layout.paired_of_lt_mate (l : d.Layout n) {p : Mate n} (real : l.Realizes p)
    (i : Fin k) (h : i < q i) : p.Paired (l.start i) (l.start (q i)) (d.length i) := by
  refine ⟨d.length_pos i, l.separated _ _ h, ?_, ?_⟩
  · rw [← d.length_mate i]
    exact l.bounded _
  · cases he : d.reversed i
    · left
      intro r
      have eq := congrArg Fin.val (real i r)
      simpa only [Layout.pos, position_val, mateOffset, he, Bool.false_eq_true, ite_false] using eq
    · right
      intro r
      have eq := congrArg Fin.val (real i r)
      simpa only [Layout.pos, position_val, mateOffset, he, ite_true] using eq

theorem Layout.maximalPair_of_lt_mate (l : d.Layout n) {p : Mate n} (real : l.Realizes p)
    (maximal : l.Maximal p) (i : Fin k) (h : i < q i) :
    p.MaximalPair (l.start i) (l.start (q i)) (d.length i) := by
  refine ⟨l.paired_of_lt_mate real i h, fun x => ?_⟩
  rw [← l.index_interval_iff]
  obtain ⟨⟨j, r⟩, rfl⟩ := l.coordinates.surjective x
  rw [l.coordinates.symm_apply_apply]
  change p.SameBlock (l.pos i ⟨0, d.length_pos i⟩) (l.pos j r) ↔ j = i
  rw [l.sameBlock_iff real maximal]
  exact eq_comm

theorem Layout.maximalPair_parameters (l : d.Layout n) {p : Mate n} (real : l.Realizes p)
    (maximal : l.Maximal p) {a b len : ℕ} (hp : p.MaximalPair a b len) :
    ∃ i : Fin k, i < q i ∧ a = l.start i ∧ b = l.start (q i) ∧ len = d.length i := by
  obtain ⟨pair, comp⟩ := hp
  have out := pair.bounded
  have sep := pair.separated
  have pos := pair.positive
  let x : Fin n := ⟨a, by omega⟩
  obtain ⟨⟨i, r⟩, eq⟩ := l.coordinates.surjective x
  change l.pos i r = x at eq
  have orig (y : Fin n) : p.SameBlock x y ↔ a ≤ y.val ∧ y.val < a + len := comp y
  have atStart : p.blockStart x = x := by
    apply le_antisymm (blockStart_le (.refl _))
    exact ((orig _).mp (p.sameBlock_blockStart x)).1
  have startEq : a = l.start i := by
    have ht := l.blockStart_pos real maximal i r
    rw [eq, atStart] at ht
    exact (congrArg Fin.val ht).trans (Nat.add_zero _)
  have atEnd : (p.blockEnd x).val = a + len - 1 := by
    have upper := ((orig _).mp (p.sameBlock_blockEnd x)).2
    have lower : a + len - 1 ≤ (p.blockEnd x).val :=
      le_blockEnd ((orig ⟨a + len - 1, by omega⟩).mpr (by dsimp; omega))
    omega
  have lenEq : len = d.length i := by
    have w := l.width_pos_eq real maximal i r
    rw [eq, width, atStart, atEnd] at w
    change a + len - 1 + 1 - a = d.length i at w
    omega
  have iq : i < q i := by
    have h := (pair.mate_mem_iff x).mpr (by dsimp [x]; omega)
    have hlt : x < p x := by change a < (p x).val; omega
    rw [← eq, real] at hlt
    exact ((l.pos_lt_iff r (d.mateOffset i r)).mp hlt).resolve_right
      (fun he => q.ne_self i he.1.symm)
  have bEq : b = l.start (q i) := by
    have lo (y : Fin n) :
        p.SameBlock (p x) y ↔ b ≤ y.val ∧ y.val < b + len := by
      rw [← pair.mate_mem_iff' y, ← orig (p y)]
      simpa only [apply_apply] using (sameBlock_mate_iff (mate := p) (i := p x) (j := y)).symm
    have start : (p.blockStart (p x)).val = b := by
      have lower := ((lo _).mp (p.sameBlock_blockStart (p x))).1
      have upper : (p.blockStart (p x)).val ≤ b :=
        blockStart_le ((lo ⟨b, by omega⟩).mpr (by dsimp; omega))
      omega
    have he : p x = l.pos (q i) (d.mateOffset i r) := (congrArg (fun j => p j) eq.symm).trans (real i r)
    rw [he, l.blockStart_pos real maximal, Layout.pos_val, Nat.add_zero] at start
    exact start.symm
  exact ⟨i, iq, startEq, bEq, lenEq⟩

theorem Layout.deletedSlice_oneCut_iff {w : List α} [DecidableEq α] {p : Mate w.length}
    (l : d.Layout w.length) (real : l.Realizes p) (words : p.Realizes w)
    (i : Fin k) (h : i < q i) :
    WholePattern (w.filter (fun x => decide (x ∉ slice w (l.start i) (d.length i)))) ↔
      (d.delete i).OneCut := by
  let keep (x : α) := decide (x ∉ slice w (l.start i) (d.length i))
  let letters : p.RealizesList w := ⟨rfl, words⟩
  have hkeep (x : Fin w.length) : keep (w.get x) = true ↔
      (l.coordinates.symm (x.cast letters.1)).1 ∈ q.surviving i := by
    have paired := l.paired_of_lt_mate real i h
    have lens := d.length_mate i
    change decide (w.get x ∉ slice w (l.start i) (d.length i)) = true ↔
      (l.coordinates.symm x).1 ∈ q.surviving i
    rw [decide_eq_true_eq, paired_mem_first_iff words paired, not_or, mem_surviving,
      ne_eq, ne_eq, l.index_interval_iff i x, l.index_interval_iff (q i) x, lens]
  have deleted := l.realizes_deletedWord real letters i keep hkeep
  exact (d.delete i).layout.wholePattern_iff (d.delete i).layout.expand_realizes deleted

/-- The intrinsic template test for index two. The selected occurrence is the
first occurrence of the deleted contracted letter. -/
def Accepts (d : Expansion q) : Prop :=
  d.MaximalTemplate ∧ ¬ d.OneCut ∧ ∃ i : Fin k, i < q i ∧ (d.delete i).OneCut

theorem Layout.indexTwo_iff_accepts {w : List α} [DecidableEq α] {p : Mate w.length}
    (l : d.Layout w.length) (real : l.Realizes p) (words : p.Realizes w)
    (maximal : l.Maximal p) :
    IndexTwo w ↔ d.Accepts := by
  have one := l.wholePattern_iff real (show p.RealizesList w from ⟨rfl, words⟩)
  rw [indexTwo_iff_maximal_pair words, reduces_nil_iff, one]
  constructor
  · rintro ⟨no, a, b, len, hp, rest⟩
    obtain ⟨i, hi, rfl, rfl, rfl⟩ := l.maximalPair_parameters real maximal hp
    exact ⟨(l.maximal_iff real).mp maximal, no, i, hi,
      (l.deletedSlice_oneCut_iff real words i hi).mp (reduces_nil_iff.mp rest)⟩
  · rintro ⟨-, no, i, hi, rest⟩
    exact ⟨no, l.start i, l.start (q i), d.length i, l.maximalPair_of_lt_mate real maximal i hi,
      reduces_nil_iff.mpr ((l.deletedSlice_oneCut_iff real words i hi).mpr rest)⟩

theorem word_indexTwo_iff_accepts (d : Expansion q) (maximal : d.MaximalTemplate) :
    IndexTwo d.word ↔ d.Accepts := by
  let p := d.layout.expand
  let letters : p.RealizesList d.word := p.realizesList_leximinWord
  obtain ⟨r, words, comm⟩ := realizesList_at_length letters
  let l : d.Layout d.word.length :=
    { start := d.layout.start
      bounded := fun i => (d.layout.bounded i).trans_eq letters.1.symm
      separated := d.layout.separated
      touching := d.layout.touching
      covers := fun x => d.layout.covers (x.cast letters.1) }
  have real : l.Realizes r := by
    intro i o
    apply Fin.cast_injective letters.1
    rw [comm]
    change p (d.layout.pos i o) = d.layout.pos (q i) (d.mateOffset i o)
    exact d.layout.expand_realizes i o
  exact l.indexTwo_iff_accepts real words ((l.maximal_iff real).mpr maximal)

end Expansion
end Mate

namespace ExpansionCode

/-- Canonical expansion codes accepted by the endpoint test classify exactly
the source's leximin double-occurrence words of recurrence index two. -/
noncomputable def acceptedEquiv :
    {c : ExpansionCode // c.2.2.Accepts} ≃
      {w : List ℕ // OccursTwice w ∧ Leximin w ∧ IndexTwo w} :=
  (Equiv.subtypeEquivRight (fun c => by
    change c.2.2.Accepts ↔ c.2.2.MaximalTemplate ∧ IndexTwo c.2.2.word
    exact ⟨fun h => ⟨h.1, (c.2.2.word_indexTwo_iff_accepts h.1).mpr h⟩,
      fun h => (c.2.2.word_indexTwo_iff_accepts h.1).mp h.2⟩)).trans indexTwoEquiv

end ExpansionCode

end DoubleOccurrence
