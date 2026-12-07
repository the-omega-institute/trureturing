/- GID: D5/S3/Combinatorics/Permutation/Cayley/Song1221
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Permutation/Cayley/Song1221
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Natural minimum deletion and a profile recurrence for 1221 avoidance. -/

module

public import D5.S3.Combinatorics.Permutation.Cayley.Song1212Recurrence
public import D5.S3.Combinatorics.Permutation.Cayley.Song1212Minimum
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Prod

/-!
# Song's Problem 10.2 for 1221

A smaller ranked avoider and a nonempty minimum fiber determine the word.
The old factor between the extreme minima must have distinct letters.
-/

public section

namespace D5.S3.Combinatorics.Permutation.Cayley.Song1221

open Song1015 (assemble assemble_surj_iff minimumPositions_assemble assemble_readKept readKept
  readKept_assemble)
open Song1212 (Mask gaps oldPos newPos insertMin old_lt_new new_lt_old insertMin_new
  insertMin_old pos_cases minSlots minSlots_pos minSlots_le PositiveCut first)
open scoped BigOperators

set_option autoImplicit false

/-- Scattered occurrences have equal outer letters, equal inner letters, and a smaller outer rank. -/
@[expose] def Avoids {X A : Type*} [LT X] [LT A] (w : X → A) : Prop :=
  ¬ ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ w a = w d ∧ w b = w c ∧ w a < w b

/-- An avoider with image exactly the prescribed ranks. -/
abbrev AvoidOn (X : Type*) [LinearOrder X] (k : ℕ) :=
  {w : {f : X → Fin k // Function.Surjective f} // Avoids w.val}

abbrev AvoidRank (n k : ℕ) := AvoidOn (Fin n) k

/-- Cuts count letters before the cut. The factor at cuts `i, j` contains the positions in
`[i,j)` in zero-based coordinates. -/
@[expose] def DistinctFactor {n : ℕ} {A : Type*} (w : Fin n → A) (i j : ℕ) : Prop :=
  Set.InjOn w {a | i ≤ a.val ∧ a.val < j}

/-- The final inserted minimum in the increasing enumeration of a nonempty fiber. -/
@[expose] def last {s : ℕ} (hs : 0 < s) : Fin s := ⟨s - 1, by omega⟩

/-- The first and last occupied gaps bound the factor that must have distinct letters. -/
@[expose] def Admissible {p s k : ℕ} (hs : 0 < s) (m : Mask p s) (v : Fin p → Fin k) : Prop :=
  DistinctFactor v (gaps m (first hs)).val (gaps m (last hs)).val

/-- Insertion creates a forbidden pattern exactly through a repeated old letter between the
extreme minima, or through an occurrence already present in the old word. -/
theorem avoids_insertMin_iff {p s k : ℕ} (hs : 0 < s) (m : Mask p s)
    (v : Fin p → Fin k) :
    Avoids (insertMin m v) ↔ Avoids v ∧ Admissible hs m v := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro ⟨a, b, c, d, hab, hbc, hcd, had, heq, hlt⟩
      exact h ⟨oldPos m a, oldPos m b, oldPos m c, oldPos m d,
        (oldPos m).strictMono hab, (oldPos m).strictMono hbc, (oldPos m).strictMono hcd,
        by simp [insertMin_old, had], by simp [insertMin_old, heq],
        by simpa only [insertMin_old, Fin.succ_lt_succ_iff] using hlt⟩
    · have noRepeat (b c : Fin p)
          (hb : (gaps m (first hs)).val ≤ b.val) (hc : c.val < (gaps m (last hs)).val)
          (hbc : b < c) (heq : v b = v c) : False :=
        h ⟨newPos m (first hs), oldPos m b, oldPos m c, newPos m (last hs),
          (new_lt_old m _ _).2 hb, (oldPos m).strictMono hbc, (old_lt_new m _ _).2 hc,
          by simp [insertMin_new], by simp [insertMin_old, heq],
          by simp [insertMin_new, insertMin_old]⟩
      intro b hb c hc heq
      rcases lt_trichotomy b c with hbc | hbc | hcb
      · exact (noRepeat b c hb.1 hc.2 hbc heq).elim
      · exact hbc
      · exact (noRepeat c b hc.1 hb.2 hcb heq.symm).elim
  · rintro ⟨hv, hm⟩ ⟨a, b, c, d, hab, hbc, hcd, had, heq, hlt⟩
    rcases pos_cases m b with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [insertMin_new] at hlt
      exact Fin.not_lt_zero _ hlt
    rcases pos_cases m c with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · simp [insertMin_new, insertMin_old] at heq
    have hvbc := Fin.succ_injective _ (by simpa only [insertMin_old] using heq)
    rcases pos_cases m a with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rcases pos_cases m d with ⟨d, rfl⟩ | ⟨d, rfl⟩
      · have hlo := ((gaps m).monotone (show first hs ≤ a from Nat.zero_le _))
        have hhi := ((gaps m).monotone (show d ≤ last hs from by
          change d.val ≤ s - 1
          have := d.isLt
          omega))
        have hb := (new_lt_old m a b).1 hab
        have hc := (old_lt_new m c d).1 hcd
        have hbc' : b.val < c.val := (oldPos m).lt_iff_lt.1 hbc
        have hlo' : (gaps m (first hs)).val ≤ (gaps m a).val := hlo
        have hhi' : (gaps m d).val ≤ (gaps m (last hs)).val := hhi
        exact (ne_of_lt hbc') (congrArg Fin.val (hm
          (show _ ≤ b.val ∧ b.val < _ from ⟨by omega, by omega⟩)
          (show _ ≤ c.val ∧ c.val < _ from ⟨by omega, by omega⟩) hvbc))
      · exact Fin.succ_ne_zero _ (by simpa only [insertMin_new, insertMin_old] using had.symm)
    · rcases pos_cases m d with ⟨d, rfl⟩ | ⟨d, rfl⟩
      · simp [insertMin_new, insertMin_old] at had
      · exact hv ⟨a, b, c, d, (oldPos m).lt_iff_lt.1 hab, (oldPos m).lt_iff_lt.1 hbc,
          (oldPos m).lt_iff_lt.1 hcd,
          Fin.succ_injective _ (by simpa only [insertMin_old] using had), hvbc,
          by simpa only [insertMin_old, Fin.succ_lt_succ_iff] using hlt⟩

/-- The smaller avoider and the set of new minimum positions. -/
abbrev Parts (p s k : ℕ) (hs : 0 < s) :=
  {x : AvoidRank p k × Mask p s // Admissible hs x.2 x.1.val.val}

/-- Fixed-size minimum deletion uses the existing mask insertion and its inverse. -/
noncomputable def minimumFiberEquiv {p s k : ℕ} (hs : 0 < s) :
    {w : AvoidRank (p + s) (k + 1) // (minSlots w.val.val).card = s} ≃ Parts p s k hs where
  toFun w := by
    let m : Mask p s := ⟨minSlots w.val.val.val, w.prop⟩
    let v := readKept m w.val.val.val rfl
    have he : insertMin m v = w.val.val.val := assemble_readKept m _ rfl
    have hsurj : Function.Surjective (insertMin m v) := he.symm ▸ w.val.val.prop
    have h := (avoids_insertMin_iff hs m v).1 (he.symm ▸ w.val.prop)
    exact ⟨(⟨⟨v, (assemble_surj_iff hs m v).1 hsurj⟩, h.1⟩, m), h.2⟩
  invFun x := by
    let v := x.val.1.val.val
    let m := x.val.2
    exact ⟨⟨⟨insertMin m v, (assemble_surj_iff hs m v).2 x.val.1.val.prop⟩,
      (avoids_insertMin_iff hs m v).2 ⟨x.val.1.prop, x.prop⟩⟩,
      (congrArg Finset.card (minimumPositions_assemble m v)).trans m.prop⟩
  left_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact assemble_readKept (⟨minSlots w.val.val.val, w.prop⟩ : Mask p s) _ rfl
  right_inv := by
    rintro ⟨⟨v, m⟩, hm⟩
    have recover (q : Mask p s) (hq : Song1015.minimumPositions (assemble m v.val.val) = q.val) :
        readKept q (assemble m v.val.val) hq = v.val.val := by
      have he : q = m := Subtype.ext (hq.symm.trans (minimumPositions_assemble m v.val.val))
      subst q
      exact readKept_assemble m v.val.val
    have hv := recover ⟨Song1015.minimumPositions (assemble m v.val.val),
      (congrArg Finset.card (minimumPositions_assemble m v.val.val)).trans m.prop⟩ rfl
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext (Subtype.ext hv)
    · exact Subtype.ext (minimumPositions_assemble m v.val.val)

/-- Valid parent data at the output length, grouped by positive minimum multiplicity. -/
abbrev Decomposition (n k : ℕ) :=
  Σ s : PositiveCut n, Parts (n - s.val.val) s.val.val k s.prop

private noncomputable def minimumCut {n k : ℕ} (w : AvoidRank n (k + 1)) : PositiveCut n :=
  ⟨⟨(minSlots w.val.val).card, Nat.lt_succ_of_le (minSlots_le w.val.val)⟩,
    minSlots_pos w.val.val w.val.prop⟩

private noncomputable def castFiber {p s n k : ℕ} (h : p + s = n) (hs : 0 < s) :
    {w : AvoidRank n (k + 1) // (minSlots w.val.val).card = s} ≃ Parts p s k hs := by
  subst n
  exact minimumFiberEquiv hs

private noncomputable def fiberAt {n k : ℕ} (s : PositiveCut n) :
    {w : AvoidRank n (k + 1) // minimumCut w = s} ≃
      Parts (n - s.val.val) s.val.val k s.prop :=
  (Equiv.subtypeEquivRight fun _ => ⟨
    fun h => congrArg (fun c : PositiveCut n => c.val.val) h,
    fun h => Subtype.ext (Fin.ext h)⟩).trans
      (castFiber (Nat.sub_add_cancel (Nat.le_of_lt_succ s.val.isLt)) s.prop)

/-- Minimum deletion and reassembly at every length and positive exact rank. -/
noncomputable def decompose {n k : ℕ} : AvoidRank n (k + 1) ≃ Decomposition n k :=
  (Equiv.sigmaFiberEquiv minimumCut).symm.trans (Equiv.sigmaCongrRight fiberAt)


section Naturality

variable {X Y : Type*} [LinearOrder X] [LinearOrder Y]

/-- Transport a ranked avoider by an increasing bijection of positions. -/
def relabel {k : ℕ} (e : X ≃o Y) : AvoidOn X k ≃ AvoidOn Y k where
  toFun w := ⟨⟨w.val.val ∘ e.symm, w.val.prop.comp e.symm.surjective⟩, by
    rintro ⟨a, b, c, d, hab, hbc, hcd, he₁, he₂, hlt⟩
    exact w.prop ⟨e.symm a, e.symm b, e.symm c, e.symm d,
      e.symm.strictMono hab, e.symm.strictMono hbc, e.symm.strictMono hcd, he₁, he₂, hlt⟩⟩
  invFun w := ⟨⟨w.val.val ∘ e, w.val.prop.comp e.surjective⟩, by
    rintro ⟨a, b, c, d, hab, hbc, hcd, he₁, he₂, hlt⟩
    exact w.prop ⟨e a, e b, e c, e d,
      e.strictMono hab, e.strictMono hbc, e.strictMono hcd, he₁, he₂, hlt⟩⟩
  left_inv w := Subtype.ext (Subtype.ext (funext fun i => congrArg w.val.val (e.symm_apply_apply i)))
  right_inv w := Subtype.ext (Subtype.ext (funext fun i => congrArg w.val.val (e.apply_symm_apply i)))

private noncomputable def labels (X : Type*) [LinearOrder X] [Fintype X] :
    Fin (Fintype.card X) ≃o X :=
  Fintype.orderIsoFinOfCardEq X rfl

/-- Minimum deletion on any finite chain, with mask positions recorded by their order ranks. -/
noncomputable def decomposeOn (X : Type*) [LinearOrder X] [Fintype X] (k : ℕ) :
    AvoidOn X (k + 1) ≃ Decomposition (Fintype.card X) k :=
  (relabel (labels X).symm).trans decompose

private theorem decompose_cast {n m k : ℕ} (h : n = m) (w : AvoidRank n (k + 1)) :
    decompose (relabel (Fin.castOrderIso h) w) =
      Equiv.cast (congrArg (fun j => Decomposition j k) h) (decompose w) := by
  subst m
  rfl

/-- Deletion and its inverse commute with increasing relabeling of finite chains. -/
theorem decompose_natural [Fintype X] [Fintype Y] (e : X ≃o Y) (k : ℕ)
    (w : AvoidOn X (k + 1)) :
    decomposeOn Y k (relabel e w) =
      Equiv.cast (congrArg (fun n => Decomposition n k) (Fintype.card_congr e.toEquiv))
        (decomposeOn X k w) := by
  let h := Fintype.card_congr e.toEquiv
  have hlabels : ((Fin.castOrderIso h).trans (labels Y)).trans e.symm = labels X :=
    Subsingleton.elim _ _
  have he : relabel (labels Y).symm (relabel e w) =
      relabel (Fin.castOrderIso h) (relabel (labels X).symm w) := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change w.val.val (e.symm (labels Y i)) = w.val.val (labels X ((Fin.castOrderIso h).symm i))
    apply congrArg w.val.val
    have hz := DFunLike.congr_fun hlabels ((Fin.castOrderIso h).symm i)
    simpa only [OrderIso.trans_apply, OrderIso.apply_symm_apply] using hz
  exact (congrArg decompose he).trans (decompose_cast h (relabel (labels X).symm w))

end Naturality

/-- The largest one-based left endpoint of an equal pair strictly before the zero-based
cut. Zero means no such pair. -/
noncomputable def B {n : ℕ} {A : Type*} (w : Fin n → A) (t : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin n =>
    ∃ j : Fin n, i < j ∧ j.val < t ∧ w i = w j).sup fun i => i.val + 1

/-- The profile is bounded exactly when every eligible left endpoint is bounded. -/
theorem B_le_iff {n : ℕ} {A : Type*} (w : Fin n → A) (t b : ℕ) :
    B w t ≤ b ↔
      ∀ i j : Fin n, i < j → j.val < t → w i = w j → i.val + 1 ≤ b := by
  classical
  unfold B
  simp only [Finset.sup_le_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h i j hij hj he => h i ⟨j, hij, hj, he⟩,
    fun h i ⟨j, hij, hj, he⟩ => h i j hij hj he⟩

private theorem B_attained {n : ℕ} {A : Type*} (w : Fin n → A) (t : ℕ) (h : 0 < B w t) :
    ∃ i j : Fin n, i < j ∧ j.val < t ∧ w i = w j ∧ i.val + 1 = B w t := by
  by_contra! hn
  have hl := (B_le_iff w t (B w t - 1)).2 fun i j hij hj he => by
    have hu := (B_le_iff w t (B w t)).1 le_rfl i j hij hj he
    have hh := hn i j hij hj he
    omega
  omega

/-- Pairwise distinctness in the old factor is equivalent to a single prefix bound. -/
theorem distinctFactor_iff_B_le {n : ℕ} {A : Type*} (w : Fin n → A) (i j : ℕ) :
    DistinctFactor w i j ↔ B w j ≤ i := by
  rw [B_le_iff]
  constructor
  · intro h a b hab hb he
    by_contra! hn
    have hab' : a.val < b.val := hab
    exact (ne_of_lt hab) (h
      (show i ≤ a.val ∧ a.val < j from ⟨by omega, by omega⟩)
      (show i ≤ b.val ∧ b.val < j from ⟨by omega, hb⟩) he)
  · intro h a ha b hb he
    rcases lt_trichotomy a b with hab | hab | hba
    · have h' := h a b hab hb.2 he
      have ha' := ha.1
      omega
    · exact hab
    · have h' := h b a hba ha.2 he.symm
      have hb' := hb.1
      omega

/-- The number of inserted minima before the cut. -/
noncomputable def minimaSeen {p s : ℕ} (m : Mask p s) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun a : Fin s => (newPos m a).val < t).card

private theorem minimaSeen_iff {p s : ℕ} (m : Mask p s) (t : ℕ) (a : Fin s) :
    a.val < minimaSeen m t ↔ (newPos m a).val < t :=
  Fin.lt_card_filter_univ_iff_apply_of_imp _ fun _ _ h₁ h₂ =>
    lt_of_le_of_lt ((newPos m).monotone h₁) h₂

private theorem minimaSeen_le {p s : ℕ} (m : Mask p s) (t : ℕ) : minimaSeen m t ≤ s := by
  simpa only [minimaSeen, Fintype.card_fin] using Finset.card_le_univ
    (Finset.univ.filter fun a : Fin s => (newPos m a).val < t)

/-- The penultimate minimum seen at the cut, with zero for fewer than two minima. -/
noncomputable def penultimate {p s : ℕ} (m : Mask p s) (t : ℕ) : ℕ :=
  if h : 2 ≤ minimaSeen m t then
    (newPos m ⟨minimaSeen m t - 2, by have := minimaSeen_le m t; omega⟩).val + 1
  else 0

/-- The numerical transition only uses the mask and the old profile. -/
noncomputable def transition {p s : ℕ} (m : Mask p s) (d : ℕ → ℕ) (t : ℕ) : ℕ :=
  max (Song1212.relocate m (d (Song1212.oldCut m t))) (penultimate m t)

/-- Every equal pair before the cut consists either of two old letters or of two minima. -/
theorem B_insertMin {p s k : ℕ} (m : Mask p s) (v : Fin p → Fin k) (t : ℕ) :
    B (insertMin m v) t = transition m (B v) t := by
  apply le_antisymm
  · apply (B_le_iff _ _ _).2
    intro i j hij hj he
    rcases pos_cases m i with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rcases pos_cases m j with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · have hab : a.val < b.val := (newPos m).lt_iff_lt.1 hij
        have hb := (minimaSeen_iff m t b).2 hj
        apply le_trans _ (le_max_right _ _)
        unfold penultimate
        rw [dite_eq_left (show 2 ≤ minimaSeen m t by omega)]
        exact Nat.succ_le_succ ((newPos m).monotone (show a.val ≤ minimaSeen m t - 2 by omega))
      · exact (Fin.succ_ne_zero _ (by simpa only [insertMin_new, insertMin_old] using he.symm)).elim
    · rcases pos_cases m j with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · exact (Fin.succ_ne_zero _ (by simpa only [insertMin_new, insertMin_old] using he)).elim
      · have hab := (oldPos m).lt_iff_lt.1 hij
        have hb := (Song1212.oldCut_iff m t b).2 hj
        have hv := Fin.succ_injective _ (by simpa only [insertMin_old] using he)
        have hle := (B_le_iff v (Song1212.oldCut m t) _).1 le_rfl a b hab hb hv
        obtain ⟨l, _, _, _, _, hl⟩ := B_attained v (Song1212.oldCut m t) (by omega)
        apply le_trans _ (le_max_left _ _)
        rw [← hl, Song1212.relocate_pos]
        exact Nat.succ_le_succ ((oldPos m).monotone (show a.val ≤ l.val by omega))
  · apply max_le
    · by_cases hz : B v (Song1212.oldCut m t) = 0
      · simp [hz, Song1212.relocate]
      · obtain ⟨i, j, hij, hj, he, hi⟩ := B_attained v (Song1212.oldCut m t) (by omega)
        rw [← hi, Song1212.relocate_pos]
        exact (B_le_iff _ _ _).1 le_rfl _ _ ((oldPos m).strictMono hij)
          ((Song1212.oldCut_iff m t j).1 hj) (by simp [insertMin_old, he])
    · unfold penultimate
      split
      · rename_i h
        have hbound := minimaSeen_le m t
        let i : Fin s := ⟨minimaSeen m t - 2, by omega⟩
        let j : Fin s := ⟨minimaSeen m t - 1, by omega⟩
        exact (B_le_iff _ _ _).1 le_rfl (newPos m i) (newPos m j)
          ((newPos m).strictMono (show i.val < j.val by dsimp [i, j]; omega))
          ((minimaSeen_iff m t j).1 (by dsimp [j]; omega)) (by simp [insertMin_new])
      · exact Nat.zero_le _

private theorem cut_partition {p s : ℕ} (m : Mask p s) (t : ℕ) (ht : t ≤ p + s) :
    Song1212.oldCut m t + minimaSeen m t = t := by
  classical
  let cutPositions := (Finset.univ : Finset (Fin (p + s))).filter fun i => i.val < t
  have hpref : cutPositions.card = t := by
    rcases lt_or_eq_of_le ht with h | rfl
    · let b : Fin (p + s) := ⟨t, h⟩
      rw [show cutPositions = Finset.Iio b by ext x; simp [cutPositions, b, Fin.lt_def]]
      exact Fin.card_Iio b
    · have hp : cutPositions = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i => by
        simp [cutPositions]
      rw [hp, Finset.card_univ, Fintype.card_fin]
  have hmin : cutPositions.filter (· ∈ m.val) =
      (Finset.univ.filter fun i : Fin s => (newPos m i).val < t).map
        (newPos m).toEmbedding := by
    ext x
    simp only [cutPositions, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨hxt, hx⟩
      obtain ⟨i, rfl⟩ := Song1015.exists_minPos m hx
      exact ⟨i, hxt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, Song1015.minPos_mem m i⟩
  have hold : cutPositions.filter (· ∉ m.val) =
      (Finset.univ.filter fun i : Fin p => (oldPos m i).val < t).map
        (oldPos m).toEmbedding := by
    ext x
    simp only [cutPositions, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨hxt, hx⟩
      obtain ⟨i, rfl⟩ := Song1015.exists_keptPos m hx
      exact ⟨i, hxt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, Song1015.keptPos_not_mem m i⟩
  have hpart := cutPositions.card_filter_add_card_filter_not (· ∈ m.val)
  rw [hmin, hold, Finset.card_map, Finset.card_map, hpref] at hpart
  exact (Nat.add_comm _ _).trans hpart

/-- With `h` minima before cut `t`, the contributing old profile is at cut `t - h`. -/
theorem B_insertMin_cut {p s k : ℕ} (m : Mask p s) (v : Fin p → Fin k) {t : ℕ}
    (ht : t ≤ p + s) :
    B (insertMin m v) t =
      max (Song1212.relocate m (B v (t - minimaSeen m t))) (penultimate m t) := by
  have h := cut_partition m t ht
  have hcut : Song1212.oldCut m t = t - minimaSeen m t := by omega
  rw [B_insertMin, transition, hcut]

/-- The cuts of a word form a finite state. Entries outside its cuts are extended by zero. -/
noncomputable def BState {n : ℕ} {A : Type*} (w : Fin n → A) : Song1212.Profile n :=
  ⟨fun t => if t ≤ n then B w t else 0, by
    constructor
    · intro t
      change (if t ≤ n then B w t else 0) ≤ n
      split
      · exact (B_le_iff w t n).2 fun i _ _ _ _ => i.isLt
      · exact Nat.zero_le _
    · intro t ht
      simp [Nat.not_le_of_gt ht]⟩

private theorem BState_at {n : ℕ} {A : Type*} (w : Fin n → A) {t : ℕ} (ht : t ≤ n) :
    (BState w).val t = B w t := ite_eq_left ht

private theorem profile_ext {n : ℕ} {d e : Song1212.Profile n}
    (h : ∀ t : Fin (n + 1), d.val t.val = e.val t.val) : d = e := by
  apply Subtype.ext
  funext t
  by_cases ht : t < n + 1
  · exact h ⟨t, ht⟩
  · rw [d.prop.2 t (by omega), e.prop.2 t (by omega)]

private theorem oldCut_le {p s : ℕ} (m : Mask p s) (t : ℕ) : Song1212.oldCut m t ≤ p := by
  simpa only [Song1212.oldCut, Fintype.card_fin] using Finset.card_le_univ
    (Finset.univ.filter fun i : Fin p => (oldPos m i).val < t)

private theorem admissible_state_iff {p s k : ℕ} (hs : 0 < s) (m : Mask p s)
    (v : Fin p → Fin k) :
    Admissible hs m v ↔ (BState v).val (gaps m (last hs)).val ≤ (gaps m (first hs)).val := by
  rw [BState_at v (Nat.le_of_lt_succ (gaps m (last hs)).isLt)]
  exact distinctFactor_iff_B_le _ _ _

private theorem transition_state {p s k : ℕ} (m : Mask p s) (v : Fin p → Fin k) (t : ℕ) :
    transition m (BState v).val t = transition m (B v) t := by
  unfold transition
  rw [BState_at v (oldCut_le m t)]

/-- The mask selects an admissible transition from the old profile to the output profile. -/
abbrev Eligible {n : ℕ} (s : PositiveCut n)
    (e : Song1212.Profile (n - s.val.val)) (d : Song1212.Profile n) :=
  {m : Mask (n - s.val.val) s.val.val //
    e.val (gaps m (last s.prop)).val ≤ (gaps m (first s.prop)).val ∧
    ∀ t : Fin (n + 1), transition m e.val t.val = d.val t.val}

/-- Ranked avoiders having exactly the indicated profile. -/
abbrev ProfileFiber {n : ℕ} (k : ℕ) (d : Song1212.Profile n) :=
  {w : AvoidRank n k // BState w.val.val = d}

private theorem castFiber_B {p s n k : ℕ} (h : p + s = n) (hs : 0 < s)
    (x : Parts p s k hs) (t : ℕ) :
    B ((castFiber h hs).symm x).val.val.val t =
      transition x.val.2 (B x.val.1.val.val) t := by
  subst n
  exact B_insertMin _ _ _

private theorem assembleAt_state {n k : ℕ} (s : PositiveCut n)
    (x : Parts (n - s.val.val) s.val.val k s.prop) (d : Song1212.Profile n) :
    BState ((fiberAt s).symm x).val.val.val = d ↔
      ∀ t : Fin (n + 1), transition x.val.2 (BState x.val.1.val.val).val t.val = d.val t.val := by
  have pointwise (t : Fin (n + 1)) :
      (BState ((fiberAt s).symm x).val.val.val).val t.val =
        transition x.val.2 (BState x.val.1.val.val).val t.val := by
    rw [BState_at _ (Nat.le_of_lt_succ t.isLt), transition_state]
    exact castFiber_B (Nat.sub_add_cancel (Nat.le_of_lt_succ s.val.isLt)) s.prop x t.val
  exact ⟨fun h t => (pointwise t).symm.trans (congrArg (fun e : Song1212.Profile n => e.val t.val) h),
    fun h => profile_ext fun t => (pointwise t).trans (h t)⟩

private noncomputable def groupByParentProfile {n k : ℕ} (s : PositiveCut n)
    (d : Song1212.Profile n) :
    {x : Parts (n - s.val.val) s.val.val k s.prop //
      BState ((fiberAt s).symm x).val.val.val = d} ≃
      Σ e : Song1212.Profile (n - s.val.val), ProfileFiber k e × Eligible s e d where
  toFun x :=
    ⟨BState x.val.val.1.val.val, ⟨x.val.val.1, rfl⟩, ⟨x.val.val.2,
      (admissible_state_iff s.prop _ _).1 x.val.prop, (assembleAt_state s x.val d).1 x.prop⟩⟩
  invFun x := by
    rcases x with ⟨e, ⟨w, hw⟩, m, he, ht⟩
    subst e
    let part : Parts (n - s.val.val) s.val.val k s.prop :=
      ⟨(w, m), (admissible_state_iff s.prop m w.val.val).2 he⟩
    exact ⟨part, (assembleAt_state s part d).2 ht⟩
  left_inv := by rintro ⟨⟨⟨w, m⟩, _⟩, _⟩; rfl
  right_inv := by rintro ⟨e, ⟨w, hw⟩, m, _⟩; subst e; rfl

private noncomputable def profiledDecompose {n k : ℕ} (d : Song1212.Profile n) :
    ProfileFiber (k + 1) d ≃
      Σ s : PositiveCut n, Σ e : Song1212.Profile (n - s.val.val), ProfileFiber k e × Eligible s e d :=
  let split :
      {x : Decomposition n k // BState (decompose.symm x).val.val = d} ≃
        Σ s : PositiveCut n, {x : Parts (n - s.val.val) s.val.val k s.prop //
          BState ((fiberAt s).symm x).val.val.val = d} :=
    { toFun := fun ⟨⟨s, part⟩, h⟩ => ⟨s, part, h⟩
      invFun := fun ⟨s, part, h⟩ => ⟨⟨s, part⟩, h⟩ }
  decompose.subtypeEquivOfSubtype'.trans
    (split.trans (Equiv.sigmaCongrRight fun s => groupByParentProfile s d))

/-- The exact-rank recurrence counts masks on each shorter parent profile. -/
theorem profile_recurrence (n k : ℕ) (d : Song1212.Profile n) :
    Nat.card (ProfileFiber (k + 1) d) =
      ∑ s : PositiveCut n, ∑ e : Song1212.Profile (n - s.val.val),
        Nat.card (ProfileFiber k e) * Nat.card (Eligible s e d) := by
  rw [Nat.card_congr (profiledDecompose d), Nat.card_sigma]
  exact Finset.sum_congr rfl fun s _ => by simp only [Nat.card_sigma, Nat.card_prod]

/-- The unique ranked word of length and rank zero. -/
def emptyWord : AvoidRank 0 0 :=
  ⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩, fun ⟨i, _⟩ => Fin.elim0 i⟩

private theorem B_empty {A : Type*} (w : Fin 0 → A) (t : ℕ) : B w t = 0 :=
  Nat.eq_zero_of_le_zero ((B_le_iff _ _ _).2 fun i => Fin.elim0 i)

private theorem rank_zero (n : ℕ) (d : Song1212.Profile n) :
    Nat.card (ProfileFiber 0 d) = if n = 0 then 1 else 0 := by
  classical
  cases n with
  | zero =>
    have hd : ∀ t, d.val t = 0 := fun t => Nat.eq_zero_of_le_zero (d.prop.1 t)
    rw [ite_eq_left rfl]
    let _ : Nonempty (ProfileFiber 0 d) := ⟨⟨emptyWord, profile_ext fun t => by
      rw [BState_at _ (Nat.le_of_lt_succ t.isLt), B_empty, hd]⟩⟩
    let _ : Subsingleton (ProfileFiber 0 d) := ⟨fun x y =>
      Subtype.ext (Subtype.ext (Subtype.ext (funext fun i => Fin.elim0 i)))⟩
    exact Nat.card_unique
  | succ n =>
    let _ : IsEmpty (ProfileFiber 0 d) := ⟨fun w => Fin.elim0 (w.val.val.val 0)⟩
    simp

/-- Recursively assigned weights, supported in rank zero only at the empty profile.
Every nonbase summand also has strictly smaller length, since the mask is nonempty. -/
noncomputable def weight : (n k : ℕ) → Song1212.Profile n → ℕ := by
  exact fun n k => Nat.rec
    (motive := fun _ => (j : ℕ) → Song1212.Profile j → ℕ)
    (fun j _ => if j = 0 then 1 else 0)
    (fun _ prev j d => ∑ s : PositiveCut j, ∑ e : Song1212.Profile (j - s.val.val),
      prev (j - s.val.val) e * Nat.card (Eligible s e d)) k n

/-- The recursively assigned weights count all words at each length, rank and profile. -/
theorem weight_eq_card (n k : ℕ) (d : Song1212.Profile n) :
    weight n k d = Nat.card (ProfileFiber k d) := by
  induction k generalizing n with
  | zero => exact (rank_zero n d).symm
  | succ k ih =>
    rw [profile_recurrence]
    unfold weight
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun e _ =>
      congrArg (· * Nat.card (Eligible s e d)) (ih _ e)

/-- Summing the recursive weights over profiles gives the exact-rank count. -/
noncomputable def rankCount (n k : ℕ) : ℕ :=
  ∑ d : Song1212.Profile n, weight n k d

theorem rankCount_eq_card (n k : ℕ) : rankCount n k = Nat.card (AvoidRank n k) := by
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (fun w : AvoidRank n k => BState w.val.val)),
    Nat.card_sigma]
  exact Finset.sum_congr rfl fun d _ => weight_eq_card n k d

private theorem rankCount_eq_zero_of_lt {n k : ℕ} (hk : n < k) : rankCount n k = 0 := by
  let _ : IsEmpty (AvoidRank n k) := ⟨fun w => (Nat.not_le_of_lt hk)
    (by simpa using Fintype.card_le_of_surjective w.val.val w.val.prop)⟩
  rw [rankCount_eq_card, Nat.card_of_isEmpty]

/-- The rank-refined exponential generating series. The coefficient of degree `n`
is a polynomial in the rank variable. -/
noncomputable def avoidanceEGF : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n => ∑ k ∈ Finset.range (n + 1),
    Polynomial.monomial k ((rankCount n k : ℚ) / (n.factorial : ℚ))

/-- All coefficients of the recursive rank-refined EGF count ranked 1221 avoiders. -/
theorem coeff_avoidanceEGF (n k : ℕ) :
    (PowerSeries.coeff n avoidanceEGF).coeff k =
      (Nat.card (AvoidRank n k) : ℚ) / (n.factorial : ℚ) := by
  classical
  rw [← rankCount_eq_card, avoidanceEGF, PowerSeries.coeff_mk, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split
  · rfl
  · have hk : n < k := by omega
    simp [rankCount_eq_zero_of_lt hk]

/-- The ordinary avoidance EGF specializes the rank variable to one. -/
noncomputable def unrankedEGF : PowerSeries ℚ :=
  PowerSeries.map (Polynomial.evalRingHom 1) avoidanceEGF

/-- The usual EGF coefficient sums the counts of all possible exact ranks. -/
theorem coeff_unrankedEGF (n : ℕ) :
    PowerSeries.coeff n unrankedEGF =
      (Nat.card (Σ k : Fin (n + 1), AvoidRank n k.val) : ℚ) / (n.factorial : ℚ) := by
  rw [unrankedEGF, PowerSeries.coeff_map, avoidanceEGF, PowerSeries.coeff_mk, map_sum,
    Nat.card_sigma, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, rankCount_eq_card, div_eq_mul_inv]

/-- Song's 1221 component. Minimum deletion is natural on finite chains, its masks and
profile update are determined by the repeated-letter profile, and the induced recurrence
gives every ranked and ordinary exponential generating series coefficient. -/
theorem result :
    (∀ {X Y : Type*} [LinearOrder X] [LinearOrder Y] [Fintype X] [Fintype Y]
      (e : X ≃o Y) (k : ℕ) (w : AvoidOn X (k + 1)),
      decomposeOn Y k (relabel e w) =
        Equiv.cast (congrArg (fun n => Decomposition n k) (Fintype.card_congr e.toEquiv))
          (decomposeOn X k w)) ∧
    (∀ {p s k : ℕ} (hs : 0 < s) (m : Mask p s) (v : Fin p → Fin k),
      Avoids (insertMin m v) ↔ Avoids v ∧
        B v (gaps m (last hs)).val ≤ (gaps m (first hs)).val) ∧
    (∀ {p s k : ℕ} (m : Mask p s) (v : Fin p → Fin k) {t : ℕ}, t ≤ p + s →
      B (insertMin m v) t =
        max (Song1212.relocate m (B v (t - minimaSeen m t))) (penultimate m t)) ∧
    (∀ (n k : ℕ) (d : Song1212.Profile n),
      Nat.card (ProfileFiber (k + 1) d) =
        ∑ s : PositiveCut n, ∑ e : Song1212.Profile (n - s.val.val),
          Nat.card (ProfileFiber k e) * Nat.card (Eligible s e d)) ∧
    (∀ (n k : ℕ) (d : Song1212.Profile n), weight n k d = Nat.card (ProfileFiber k d)) ∧
    (∀ n k : ℕ, (PowerSeries.coeff n avoidanceEGF).coeff k =
      (Nat.card (AvoidRank n k) : ℚ) / (n.factorial : ℚ)) ∧
    (∀ n : ℕ, PowerSeries.coeff n unrankedEGF =
      (Nat.card (Σ k : Fin (n + 1), AvoidRank n k.val) : ℚ) / (n.factorial : ℚ)) := by
  refine ⟨fun e k w => decompose_natural e k w, ?_, @B_insertMin_cut,
    profile_recurrence, weight_eq_card, coeff_avoidanceEGF, coeff_unrankedEGF⟩
  intro p s k hs m v
  exact (avoids_insertMin_iff hs m v).trans (and_congr Iff.rfl (distinctFactor_iff_B_le _ _ _))

end D5.S3.Combinatorics.Permutation.Cayley.Song1221
