/- GID: D5/S1/Words/DoubleOccurrence/ExpansionLayout
   generality: G
   mirror-B: D5/B/S1/Words/DoubleOccurrence/ExpansionLayout
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Block lengths and orientations reconstruct the original positional mate involution. -/

import D5.S1.Words.DoubleOccurrence.Contraction

namespace DoubleOccurrence
namespace Mate
namespace Expansion

variable {q : Mate k} {d : Expansion q} {n : ℕ}

/-- Every position of the layout has a unique block and offset. -/
noncomputable def Layout.coordinates (l : d.Layout n) :
    ((i : Fin k) × Fin (d.length i)) ≃ Fin n :=
  Equiv.ofBijective (fun x => l.pos x.1 x.2) (by
    constructor
    · rintro ⟨i, r⟩ ⟨j, s⟩ he
      have eq := congrArg Fin.val he
      simp only [Layout.pos_val] at eq
      have hr := r.isLt
      have hs := s.isLt
      rcases lt_trichotomy i j with hlt | h | hgt
      · have := l.separated _ _ hlt
        omega
      · subst j
        exact congrArg (Sigma.mk i) (Fin.ext (by omega))
      · have := l.separated _ _ hgt
        omega
    · intro x
      obtain ⟨i, a, b⟩ := l.covers x
      exact ⟨⟨i, ⟨x.val - l.start i, by omega⟩⟩, Fin.ext (by simp; omega)⟩)

private def mateCoordinates (d : Expansion q) (c : (i : Fin k) × Fin (d.length i)) :
    (i : Fin k) × Fin (d.length i) :=
  ⟨q c.1, d.mateOffset c.1 c.2⟩

private theorem mateCoordinates_involutive (d : Expansion q) :
    Function.Involutive d.mateCoordinates := by
  rintro ⟨i, r⟩
  have hi := q.apply_apply i
  exact Sigma.ext hi ((Fin.heq_ext_iff (congrArg d.length hi)).mpr (d.mateOffset_mateOffset i r))

/-- Pose the blockwise mate involution on the full set of word positions. -/
noncomputable def Layout.expand (l : d.Layout n) : Mate n where
  toFun x := l.coordinates (d.mateCoordinates (l.coordinates.symm x))
  involutive x := by
    dsimp only
    rw [Equiv.symm_apply_apply, d.mateCoordinates_involutive _, Equiv.apply_symm_apply]
  ne_self x := by
    obtain ⟨⟨i, r⟩, rfl⟩ := l.coordinates.surjective x
    intro h
    change l.coordinates (d.mateCoordinates (l.coordinates.symm (l.coordinates ⟨i, r⟩))) =
      l.coordinates ⟨i, r⟩ at h
    simp only [Equiv.symm_apply_apply] at h
    exact q.ne_self i (congrArg Sigma.fst (l.coordinates.injective h))

theorem Layout.expand_realizes (l : d.Layout n) : l.Realizes l.expand := by
  intro i r
  change l.coordinates (d.mateCoordinates (l.coordinates.symm (l.coordinates ⟨i, r⟩))) =
    l.coordinates ⟨q i, d.mateOffset i r⟩
  rw [l.coordinates.symm_apply_apply]
  rfl

theorem Layout.expand_eq (l : d.Layout n) {p : Mate n} (h : l.Realizes p) :
    l.expand = p := by
  have fun_eq : l.expand.toFun = p.toFun := by
    funext x
    obtain ⟨⟨i, r⟩, rfl⟩ := l.coordinates.surjective x
    exact (l.expand_realizes i r).trans (h i r).symm
  exact eq_of_toFun_eq fun_eq

/-- Maximal layout boundaries are precisely the boundaries that fail the join test. -/
def Layout.Maximal (l : d.Layout n) (p : Mate n) : Prop :=
  ∀ (i j : Fin k) (step : i.val + 1 = j.val),
    ¬ p.Joined (l.pos i ⟨d.length i - 1, by have := d.length_pos i; omega⟩)
      (l.pos j ⟨0, d.length_pos j⟩)

theorem Layout.sameBlock_iff (l : d.Layout n) {p : Mate n}
    (real : l.Realizes p) (maximal : l.Maximal p)
    (i j : Fin k) (r : Fin (d.length i)) (s : Fin (d.length j)) :
    p.SameBlock (l.pos i r) (l.pos j s) ↔ i = j := by
  have inside (i : Fin k) (r s : Fin (d.length i)) (h : r.val ≤ s.val) :
      p.SameBlock (l.pos i r) (l.pos i s) := by
    apply (sameBlock_iff_joinAt (by change l.start i + r.val ≤ l.start i + s.val; omega)).mpr
    intro a lower upper
    change l.start i + r.val ≤ a at lower
    change a < l.start i + s.val at upper
    have := s.isLt
    let x : Fin (d.length i) := ⟨a - l.start i, by omega⟩
    let y : Fin (d.length i) := ⟨a + 1 - l.start i, by omega⟩
    exact ⟨l.pos i x, l.pos i y, by simp [x]; omega, by simp [y]; omega,
      l.internal_join real (by dsimp [x, y]; omega)⟩
  have ordered (i j : Fin k) (r : Fin (d.length i)) (s : Fin (d.length j)) (h : i < j) :
      ¬ p.SameBlock (l.pos i r) (l.pos j s) := by
    change i.val < j.val at h
    let t : Fin k := ⟨i.val + 1, by have := j.isLt; omega⟩
    let c := l.start i + d.length i - 1
    have hi := d.length_pos i
    have ht := l.touching i t rfl
    have noJoin : ¬ p.JoinAt c := by
      rintro ⟨x, y, hx, hy, joined⟩
      have eqx : x = l.pos i ⟨d.length i - 1, by omega⟩ := Fin.ext (by simp [hx, c]; omega)
      have eqy : y = l.pos t ⟨0, d.length_pos t⟩ := Fin.ext (by simp [hy, c]; omega)
      rw [eqx, eqy] at joined
      exact maximal i t rfl joined
    intro same
    have left : (l.pos i r).val ≤ c := by
      simp only [Layout.pos_val, c]
      have := r.isLt
      omega
    have right := (sameBlock_same_side_of_not_joinAt noJoin same).mp left
    simp only [Layout.pos_val, c] at right
    have sep := l.separated i j (show i < j from h)
    omega
  constructor
  · intro same
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (ordered i j r s h same)
    · exact h
    · exact False.elim (ordered j i s r h (.symm _ _ same))
  · rintro rfl
    by_cases h : r.val ≤ s.val
    · exact inside i r s h
    · exact .symm _ _ (inside i s r (by omega))

theorem Layout.blockStart_pos (l : d.Layout n) {p : Mate n} (real : l.Realizes p)
    (maximal : l.Maximal p) (i : Fin k) (r : Fin (d.length i)) :
    p.blockStart (l.pos i r) = l.pos i ⟨0, d.length_pos i⟩ := by
  apply le_antisymm
  · exact blockStart_le ((l.sameBlock_iff real maximal i i r _).mpr rfl)
  · obtain ⟨⟨j, s⟩, eq⟩ := l.coordinates.surjective (p.blockStart (l.pos i r))
    change l.pos j s = _ at eq
    have h := p.sameBlock_blockStart (l.pos i r)
    rw [← eq] at h
    have ij := (l.sameBlock_iff real maximal i j r s).mp h
    subst j
    rw [← eq]
    change l.start i + 0 ≤ l.start i + s.val
    omega

theorem Layout.blockEnd_pos (l : d.Layout n) {p : Mate n} (real : l.Realizes p)
    (maximal : l.Maximal p) (i : Fin k) (r : Fin (d.length i)) :
    p.blockEnd (l.pos i r) = l.pos i ⟨d.length i - 1, by have := d.length_pos i; omega⟩ := by
  apply le_antisymm
  · obtain ⟨⟨j, s⟩, eq⟩ := l.coordinates.surjective (p.blockEnd (l.pos i r))
    change l.pos j s = _ at eq
    have h := p.sameBlock_blockEnd (l.pos i r)
    rw [← eq] at h
    have ij := (l.sameBlock_iff real maximal i j r s).mp h
    subst j
    rw [← eq]
    change l.start i + s.val ≤ l.start i + (d.length i - 1)
    have := s.isLt
    omega
  · exact le_blockEnd ((l.sameBlock_iff real maximal i i r _).mpr rfl)

theorem Layout.width_pos_eq (l : d.Layout n) {p : Mate n} (real : l.Realizes p)
    (maximal : l.Maximal p) (i : Fin k) (r : Fin (d.length i)) :
    p.width (l.pos i r) = d.length i := by
  unfold width
  rw [l.blockStart_pos real maximal, l.blockEnd_pos real maximal]
  simp only [Layout.pos_val]
  have := d.length_pos i
  omega

/-- The order-preserving correspondence between input occurrences and the
occurrences extracted by contraction. -/
noncomputable def Layout.recoverIndices (l : d.Layout n) {p : Mate n}
    (real : l.Realizes p) (maximal : l.Maximal p) : Fin k ≃o Fin p.starts.card := by
  let f (i : Fin k) := p.startIndex (l.pos i ⟨0, d.length_pos i⟩)
  have inc : StrictMono f := by
    intro i j hij
    have hsep := l.separated i j hij
    have hpos := d.length_pos i
    have hle : l.pos i ⟨0, hpos⟩ ≤ l.pos j ⟨0, d.length_pos j⟩ := by
      change l.start i + 0 ≤ l.start j + 0
      omega
    apply lt_of_le_of_ne (p.startIndex_mono hle)
    intro he
    exact (ne_of_lt hij) ((l.sameBlock_iff real maximal i j _ _).mp (startIndex_eq_iff.mp he))
  have surj : Function.Surjective f := by
    intro t
    obtain ⟨⟨i, r⟩, hi⟩ := l.coordinates.surjective (p.startPosition t)
    use i
    change l.pos i r = _ at hi
    have same := (l.sameBlock_iff real maximal i i ⟨0, d.length_pos i⟩ r).mpr rfl
    exact (startIndex_eq_iff.mpr same).trans ((congrArg p.startIndex hi).trans (p.startIndex_position t))
  exact OrderIso.ofSurjective (OrderEmbedding.ofStrictMono f inc) surj

theorem Layout.recoverIndices_pos (l : d.Layout n) {p : Mate n} (real : l.Realizes p)
    (maximal : l.Maximal p) (i : Fin k) (r : Fin (d.length i)) :
    l.recoverIndices real maximal i = p.startIndex (l.pos i r) :=
  startIndex_eq_iff.mpr ((l.sameBlock_iff real maximal i i _ r).mpr rfl)

theorem Layout.recoverIndices_mate (l : d.Layout n) {p : Mate n} (real : l.Realizes p)
    (maximal : l.Maximal p) (i : Fin k) :
    p.contract (l.recoverIndices real maximal i) = l.recoverIndices real maximal (q i) := by
  rw [l.recoverIndices_pos real maximal i ⟨0, d.length_pos i⟩, contract_index, real]
  exact (l.recoverIndices_pos real maximal (q i) _).symm

theorem Layout.recoverIndices_start (l : d.Layout n) {p : Mate n} (real : l.Realizes p)
    (maximal : l.Maximal p) (i : Fin k) :
    p.startPosition (l.recoverIndices real maximal i) = l.pos i ⟨0, d.length_pos i⟩ := by
  rw [l.recoverIndices_pos real maximal i ⟨0, d.length_pos i⟩, startPosition_index,
    l.blockStart_pos real maximal]

theorem Layout.recover_length (l : d.Layout n) {p : Mate n} (real : l.Realizes p)
    (maximal : l.Maximal p) (i : Fin k) :
    p.contractionData.length (l.recoverIndices real maximal i) = d.length i := by
  change p.width (p.startPosition (l.recoverIndices real maximal i)) = _
  rw [l.recoverIndices_start real maximal, l.width_pos_eq real maximal]

/-- Normalizing singleton flags makes the orientation uniquely recoverable. -/
theorem Layout.recover_reversed (l : d.Layout n) {p : Mate n} (real : l.Realizes p)
    (maximal : l.Maximal p) (i : Fin k) :
    p.contractionData.reversed (l.recoverIndices real maximal i) = d.reversed i := by
  let t := l.recoverIndices real maximal i
  have len := l.recover_length real maximal i
  change p.contractionData.length t = d.length i at len
  by_cases single : d.length i = 1
  · rw [p.contractionData.singleton_forward _ (len.trans single), d.singleton_forward _ single]
  · let r : Fin (d.length i) := ⟨0, d.length_pos i⟩
    let s : Fin (p.contractionData.length t) := ⟨0, p.contractionData.length_pos t⟩
    have same : p.contractionLayout.pos t s = l.pos i r := by
      apply Fin.ext
      change (p.startPosition t).val + 0 = l.start i + 0
      rw [l.recoverIndices_start real maximal]
      simp
    have output := congrArg Fin.val (p.contractionLayout_realizes t s)
    rw [same, real] at output
    change l.start (q i) + (if d.reversed i then d.length i - 1 - 0 else 0) =
      (p.startPosition (p.contract t)).val +
        (if p.contractionData.reversed t then p.contractionData.length t - 1 - 0 else 0) at output
    rw [l.recoverIndices_mate real maximal, l.recoverIndices_start real maximal] at output
    simp only [Layout.pos_val, Nat.add_zero, Nat.sub_zero, len] at output
    have pos := d.length_pos i
    change p.contractionData.reversed t = d.reversed i
    cases hp : p.contractionData.reversed t <;> cases hd : d.reversed i
    · rfl
    · simp only [hp, hd, Bool.false_eq_true, ite_false, ite_true] at output
      omega
    · simp only [hp, hd, Bool.false_eq_true, ite_false, ite_true] at output
      omega
    · rfl

end Expansion

end Mate
end DoubleOccurrence
