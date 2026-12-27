/- GID: D5/S1/Words/PrescribedInsertionMultiplicities
   generality: I
   mirror-B: D5/B/S1/Words/PrescribedInsertionMultiplicities
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite binary hosts realize any list of higher insertion degrees. -/

import D5.S1.Words.HughesDegreeErasure
import D5.S1.Words.UniversalInsertionSpectrum
import Batteries.Tactic.OpenPrivate

/-!
# Prescribed counts of insertion minima

Follow the literal insertion stages of Hughes, arXiv:2608.27755v2, §2, and
the separated targets of Trureturing Research 431. If the first deletion
enters a forbidden region, the excess over its target identifies a coordinate
to keep unchanged on the second attempt.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S1.Words.PrescribedInsertionMultiplicities

open D5.S1.Words.HughesUnaryInsertion
open D5.S1.Words.UnaryGapWords
open D5.S1.Words.IterationDepthNoGap
open D5.S1.Words.UniversalInsertionSpectrum

open private baseWord sourceWord pairOutput from D5.S1.Words.IterationDepthNoGap
open private inserted_masses from D5.S1.Words.HughesUnaryInsertion
open private mask_to_stage stage_to_mask from D5.S1.Words.HughesDegreeErasure

variable {m N : ℕ}

private abbrev Counts (m : ℕ) := Fin m → ℕ

private def mass (x : Counts m) : ℕ := ∑ i, x i

private def cutAt (y : Counts m) (i : Fin m) : Counts m :=
  fun j => if i = j then y j - m else y j

private theorem cut_spec {y : Counts m} {i : Fin m} (hi : m ≤ y i) :
    mass (cutAt y i) + m = mass y ∧ cutAt y i ≤ y ∧
      (∀ j, y j = cutAt y i j + if i = j then m else 0) := by
  have he : ∀ j, y j = cutAt y i j + if i = j then m else 0 := by
    intro j
    by_cases h : i = j
    · subst j
      simp [cutAt, Nat.sub_add_cancel hi]
    · simp [cutAt, h]
  refine ⟨?_, ?_, he⟩
  · have h : (∑ j, y j) = ∑ j, (cutAt y i j + if i = j then m else 0) :=
      Finset.sum_congr rfl (fun j _ => he j)
    simpa [mass, Finset.sum_add_distrib] using h.symm
  · intro j
    exact (Nat.le_add_right _ _).trans_eq (he j).symm

-- Removing m units changes each coordinate by at most m.
private theorem drop_le {x y : Counts m} (h : x ≤ y) (hm : mass x + m = mass y)
    (i : Fin m) : y i ≤ x i + m := by
  have ha := Finset.sum_erase_add Finset.univ x (Finset.mem_univ i)
  have hb := Finset.sum_erase_add Finset.univ y (Finset.mem_univ i)
  have hc : (∑ j ∈ Finset.univ.erase i, x j) ≤ ∑ j ∈ Finset.univ.erase i, y j :=
    Finset.sum_le_sum (fun j _ => h j)
  unfold mass at hm
  omega

-- Only one coordinate needs to separate targets. A second deletion keeps
-- the first coordinate at which the output exceeds the offending target.
private theorem outside {p : Fin N → Counts m} (a b : Fin m) (hab : a ≠ b)
    (hp : ∀ t i, 2 * m ≤ p t i)
    (sep : ∀ t u, p t a ≤ p u a + 2*m → p u a ≤ p t a + 2*m → t = u)
    (y : Counts m) (hbig : m * m < mass y)
    (hm : ∀ t, mass (p t) = mass y) (hy : ∀ t, y ≠ p t) :
    ∃ i : Fin m, m ≤ y i ∧ ∀ t, ¬ cutAt y i ≤ p t := by
  obtain ⟨i, hi⟩ : ∃ i, m ≤ y i := by
    by_contra! h
    have hsum : mass y ≤ ∑ _ : Fin m, m :=
      Finset.sum_le_sum (fun i _ => (h i).le)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega
  by_cases h : ∀ t, ¬ cutAt y i ≤ p t
  · exact ⟨i, hi, h⟩
  push Not at h
  obtain ⟨t, ht⟩ := h
  obtain ⟨hiMass, hiLe, _⟩ := cut_spec hi
  have hit (j) := drop_le ht (hiMass.trans (hm t).symm) j
  have hstrict : p t i < y i := by
    by_contra! hle
    have hdom : y ≤ p t := by
      intro j
      by_cases h : i = j
      · simpa [h] using hle
      · simpa [cutAt, h] using ht j
    apply hy t
    funext j
    exact (Finset.sum_eq_sum_iff_of_le (fun k _ => hdom k)).mp
      (show (∑ k, y k) = ∑ k, p t k from (hm t).symm) j (Finset.mem_univ j)
  obtain ⟨j, hj⟩ : ∃ j, i ≠ j := by
    by_cases h : i = a
    · exact ⟨b, by simpa [h] using hab⟩
    · exact ⟨a, h⟩
  have hlarge : m ≤ y j := by
    have hpj := hp t j
    have htj : p t j ≤ y j + m := (hit j).trans (Nat.add_le_add_right (hiLe j) m)
    omega
  refine ⟨j, hlarge, ?_⟩
  intro u hu
  obtain ⟨hjMass, hjLe, _⟩ := cut_spec hlarge
  have htu : t = u := by
    have hta : p t a ≤ y a + m := (hit a).trans (Nat.add_le_add_right (hiLe a) m)
    have hua : p u a ≤ y a + m :=
      (drop_le hu (hjMass.trans (hm u).symm) a).trans (Nat.add_le_add_right (hjLe a) m)
    have hia : y a ≤ p t a + m :=
      (drop_le hiLe hiMass a).trans (Nat.add_le_add_right (ht a) m)
    have hja : y a ≤ p u a + m :=
      (drop_le hjLe hjMass a).trans (Nat.add_le_add_right (hu a) m)
    apply sep t u <;> omega
  subst u
  exact (Nat.not_le_of_gt hstrict) (by simpa [cutAt, Ne.symm hj] using hu i)

private abbrev spineB (m : ℕ) := List.replicate (m - 1) false

private noncomputable def encode (x : Counts m) : List Bool :=
  gap true (spineB m) (List.ofFn x)

private theorem width (hm : 2 ≤ m) (x : Counts m) :
    (List.ofFn x).length = (spineB m).length + 1 := by
  simp only [List.length_ofFn, spineB, List.length_replicate]
  omega

private theorem faithful (hm : 2 ≤ m) : Function.Injective (encode (m := m)) := by
  intro x y h
  exact List.ofFn_injective (gap_injective true (spineB m) (spineB m)
    (List.ofFn x) (List.ofFn y) (by simp [spineB]) (by simp [spineB])
    (width hm x) (width hm y) h).2

private theorem gap_counts (n : ℕ) (l : List ℕ) (hl : l.length = n + 1) :
    (gap true (List.replicate n false) l).count true = l.sum ∧
    (gap true (List.replicate n false) l).count false = n := by
  induction n generalizing l with
  | zero =>
    match l with
    | [] | _ :: _ :: _ => simp at hl
    | [a] => simp [gap, List.count_replicate]
  | succ n ih =>
    cases l with
    | nil => simp at hl
    | cons a l =>
      obtain ⟨ht, hf⟩ := ih l (by simpa using hl)
      rw [List.replicate_succ]
      simp [gap, List.count_append, List.count_replicate, ht, hf]

private theorem encode_counts (hm : 2 ≤ m) (x : Counts m) :
    (encode x).count true = mass x ∧ (encode x).count false = m - 1 := by
  obtain ⟨ht, hf⟩ := gap_counts (m - 1) (List.ofFn x)
    (by simp only [List.length_ofFn]; omega)
  exact ⟨ht.trans (Fin.sum_ofFn x), hf⟩

private theorem fromList {l : List ℕ} (h : l.length = m) :
    ∃ x : Counts m, List.ofFn x = l := by
  subst m
  exact ⟨l.get, List.ofFn_get l⟩

private theorem decode (hm : 2 ≤ m) {Y : ℕ} {w : List Bool}
    (ha : w.count true = Y) (hb : w.count false = m - 1) :
    ∃ x : Counts m, mass x = Y ∧ w = encode x := by
  obtain ⟨cs, l, hc, hl, rfl⟩ := gap_exists true w
  have hcs : cs = List.replicate cs.length false := by
    refine List.eq_replicate_iff.mpr ⟨rfl, ?_⟩
    intro b h
    cases b with
    | false => rfl
    | true => exact (hc true h rfl).elim
  rw [hcs] at ha hb ⊢
  obtain ⟨ha', hb'⟩ := gap_counts cs.length l hl
  have he := hb'.symm.trans hb
  obtain ⟨x, hx⟩ := fromList (m := m) (l := l) (by omega)
  refine ⟨x, ?_, ?_⟩
  · unfold mass
    rw [← Fin.sum_ofFn, hx]
    exact ha'.symm.trans ha
  · rw [he, encode, hx]

private theorem add_blocks (x z : Counts m) :
    List.zipWith (· + ·) (List.ofFn x) (List.ofFn z) = List.ofFn (x + z) := by
  apply List.ext_getElem
  · simp
  · intro i h k
    simp [List.getElem_zipWith, Pi.add_apply]

private theorem stage_iff (hm : 2 ≤ m) {k : ℕ} {H : Set (Counts m)} {w : List Bool} :
    w ∈ fixedDegreeInsertion k {List.replicate m true} (encode '' H) ↔
      ∃ x ∈ H, ∃ z : Counts m, mass z = m ∧ occupied (List.ofFn z) ≤ k ∧
        w = encode (x + z) := by
  constructor
  · intro h
    obtain ⟨u, hu, v, ⟨x, hx, rfl⟩, s, hmask, hr⟩ := stage_to_mask h
    have hu' : u = List.replicate m true := hu
    subst u
    obtain ⟨l, ⟨hl, hlm, hw⟩, _⟩ :=
      (inserted_gap_iff true m (spineB m) (List.ofFn x) w
        (by simp [spineB]) (width hm x)).mp ⟨s, hmask⟩
    obtain ⟨z, rfl⟩ := fromList (m := m) (l := l) (by simpa using hl)
    have hd := (inserted_degree true m (spineB m) (List.ofFn x) (List.ofFn z)
      (by simp [spineB]) (width hm x) hl hlm).1
    rw [← hw] at hd
    rw [add_blocks] at hw
    exact ⟨x, hx, z, (Fin.sum_ofFn z).symm.trans hlm, (hd.2.2 s hmask).trans hr, hw⟩
  · rintro ⟨x, hx, z, hz, hb, rfl⟩
    obtain ⟨⟨hs, hc, _⟩, _⟩ :=
      inserted_degree true m (spineB m) (List.ofFn x) (List.ofFn z)
        (by simp [spineB]) (width hm x) (by simp) ((Fin.sum_ofFn z).trans hz)
    rw [add_blocks] at hs
    exact mask_to_stage (A := {List.replicate m true}) (B := encode '' H)
      (u := List.replicate m true) (v := encode x) (Set.mem_singleton _) ⟨x, hx, rfl⟩
      hs (hc.trans_le hb)

private theorem single_mass (hm : 2 ≤ m) (i : Fin m) :
    occupied (List.ofFn (fun j : Fin m => if i = j then m else 0)) = 1 := by
  have aux (n : ℕ) (f : Fin n → ℕ) :
      occupied (List.ofFn f) = ∑ j, if 0 < f j then 1 else 0 := by
    induction n with
    | zero => simp [occupied]
    | succ n ih =>
      rw [List.ofFn_succ, Fin.sum_univ_succ, ← ih (fun j => f j.succ)]
      simp [occupied, List.countP_cons, Nat.add_comm]
  rw [aux]
  have one (j : Fin m) : (if 0 < (if i = j then m else 0) then 1 else 0 : ℕ) =
      if i = j then 1 else 0 := by
    by_cases h : i = j <;> simp [h, show 0 < m by omega]
  simp_rw [one]
  simp

private theorem mass_add (x z : Counts m) : mass (x + z) = mass x + mass z := by
  simp [mass, Finset.sum_add_distrib]

private theorem place (hm : 2 ≤ m) (N : ℕ) :
    let Y := 2 * m ^ 2 + (2 * m + 1) * N
    ∃ (a b : Fin m) (p : Fin N → Counts m), a ≠ b ∧
      (∀ t, mass (p t) = Y) ∧ (∀ t i, 2 * m ≤ p t i) ∧
      (∀ t u, p t a ≤ p u a + 2*m → p u a ≤ p t a + 2*m → t = u) := by
  intro Y
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  let L := 2 * m + 1
  let p (t : Fin N) (i : Fin m) :=
    2 * m + (if a = i then L * (t.val + 1) else 0) +
    (if b = i then L * (N - (t.val + 1)) else 0)
  refine ⟨a, b, p, hab, ?_, ?_, ?_⟩
  · intro t
    have he : N = t.val + 1 + (N - (t.val + 1)) := by omega
    have hsum : L * (t.val + 1) + L * (N - (t.val + 1)) = L * N := by
      rw [← Nat.left_distrib, ← he]
    change mass (p t) = 2 * m ^ 2 + L * N
    simp [mass, p, Finset.sum_add_distrib]
    nlinarith
  · intro t i
    dsimp [p]
    omega
  · intro t u htu hut
    have lt (s v : Fin N) (h : s.val < v.val) :
        p s a + 2 * m < p v a := by
      have hv : L * (s.val + 1 + 1) ≤ L * (v.val + 1) :=
        Nat.mul_le_mul_left L (by omega)
      rw [Nat.mul_succ] at hv
      simp [p, Ne.symm hab]
      have hL : L = 2 * m + 1 := rfl
      omega
    apply Fin.ext
    exact le_antisymm (le_of_not_gt (fun h => (lt u t h).not_ge htu))
      (le_of_not_gt (fun h => (lt t u h).not_ge hut))

private theorem increments {r : Fin N → ℕ} (hr : ∀ t, 2 ≤ r t ∧ r t ≤ m) :
    ∃ z : Fin N → Counts m, ∀ t, mass (z t) = m ∧ occupied (List.ofFn (z t)) = r t := by
  have hh (t : Fin N) : ∃ x : Counts m, mass x = m ∧ occupied (List.ofFn x) = r t := by
    obtain ⟨hlo, hhi⟩ := hr t
    obtain ⟨l, hl, hsum, hoc⟩ := inserted_masses m m (r t) (by omega) hhi hhi
    obtain ⟨x, rfl⟩ := fromList hl
    exact ⟨x, (Fin.sum_ofFn x).symm.trans hsum, hoc⟩
  exact Classical.axiomOfChoice hh

private theorem bounded (z : Counts m) (hz : mass z = m) (i : Fin m) : z i ≤ m := by
  exact (Finset.single_le_sum (f := z) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq hz

private theorem realize {Y : ℕ} (hm : 2 ≤ m) (hy : m*m < Y)
    {a b : Fin m} (hab : a ≠ b)
    {p z : Fin N → Counts m}
    (ht : ∀ t, mass (p t) = Y) (hp : ∀ t i, 2 * m ≤ p t i)
    (sep : ∀ t u, p t a ≤ p u a + 2*m → p u a ≤ p t a + 2*m → t = u)
    {r : Fin N → ℕ} (hz : ∀ t, mass (z t) = m ∧ occupied (List.ofFn (z t)) = r t) :
    ∃ H : Set (Counts m), (∀ x ∈ H, mass x + m = Y) ∧
      ∀ k : ℕ, 0 < k → ∀ w : List Bool,
        w ∈ fixedDegreeInsertion k {List.replicate m true} (encode '' H) ↔
          w.count true = Y ∧ w.count false = m - 1 ∧
            ∀ t, w = encode (p t) → r t ≤ k := by
  let q (t : Fin N) : Counts m := p t - z t
  have hq (t : Fin N) : q t + z t = p t := by
    funext i
    change p t i - z t i + z t i = p t i
    have h₁ := bounded (z t) (hz t).1 i
    have h₂ := hp t i
    omega
  have hqm (t) : mass (q t) + m = Y := by
    have he := mass_add (q t) (z t)
    rw [hq, ht, (hz t).1] at he
    exact he.symm
  let H := {x : Counts m | mass x + m = Y ∧ ∀ t, x ≤ p t → x = q t}
  have hmem (t) : q t ∈ H := by
    refine ⟨hqm t, ?_⟩
    intro u hu
    have hle : q t ≤ p t := by
      intro i
      exact Nat.sub_le _ _
    have hta := drop_le hle ((hqm t).trans (ht t).symm) a
    have hua := drop_le hu ((hqm t).trans (ht u).symm) a
    have h₁ : q t a ≤ p t a := hle a
    have h₂ : q t a ≤ p u a := hu a
    exact congrArg q (sep t u (by omega) (by omega))
  refine ⟨H, fun _ hx => hx.1, ?_⟩
  intro k hk w
  rw [stage_iff hm]
  constructor
  · rintro ⟨x, hx, e, he, hoc, rfl⟩
    obtain ⟨h₁, h₂⟩ := encode_counts hm (x + e)
    refine ⟨by rw [h₁, mass_add, he, hx.1], h₂, ?_⟩
    intro t hw
    have hxe := faithful hm hw
    have hle : x ≤ p t := by
      rw [← hxe]
      exact fun i => Nat.le_add_right _ _
    have hxq := hx.2 t hle
    have heq : e = z t := by
      apply add_left_cancel (a := x)
      exact hxe.trans (by rw [hxq, hq])
    rw [heq, (hz t).2] at hoc
    exact hoc
  · rintro ⟨hw, hb, hc⟩
    obtain ⟨y, hmy, rfl⟩ := decode hm hw hb
    by_cases hex : ∃ t, y = p t
    · obtain ⟨t, rfl⟩ := hex
      exact ⟨q t, hmem t, z t, (hz t).1, (hz t).2.trans_le (hc t rfl),
        congrArg encode (hq t).symm⟩
    · obtain ⟨i, hi, hi'⟩ :=
        outside (p := p) a b hab hp sep y (by omega)
          (fun t => (ht t).trans hmy.symm) (fun t h => hex ⟨t,h⟩)
      obtain ⟨hmi, _, hs⟩ := cut_spec hi
      refine ⟨cutAt y i, ⟨hmi.trans hmy, fun t h => (hi' t h).elim⟩,
        fun j => if i = j then m else 0, by simp [mass],
        (single_mass hm i).trans_le hk, congrArg encode ?_⟩
      exact funext hs

private def words (m Y : ℕ) : Set (List Bool) :=
  {w | w.count true = Y ∧ w.count false = m - 1}

private theorem words_size (hm : 2 ≤ m) (Y : ℕ) :
    (words m Y).Finite ∧ (words m Y).ncard = (Y + m - 1).choose (m - 1) := by
  classical
  let T : Set (Counts m) := {x | mass x = Y}
  have h : words m Y = encode '' T := by
    ext w
    constructor
    · rintro ⟨ha, hb⟩
      obtain ⟨x, hx, hw⟩ := decode hm ha hb
      exact ⟨x, hx, hw.symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(encode_counts hm x).1.trans hx, (encode_counts hm x).2⟩
  let e : Sym (Fin m) Y ≃ T := Sym.equivNatSumOfFintype (Fin m) Y
  have ht : T.Finite := Finite.of_equiv _ e
  rw [h, Set.ncard_image_of_injective _ (faithful hm)]
  refine ⟨ht.image _, ?_⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_eq_fintype_card,
    Sym.card_sym_eq_choose, Fintype.card_fin, Nat.add_comm m Y]
  exact Nat.choose_symm_of_eq_add (by omega)

private theorem degree_one_card {Y : ℕ} (hm : 2 ≤ m)
    {f : Fin N → List Bool} (hf : Function.Injective f)
    (hw : ∀ t, (f t).count true = Y ∧ (f t).count false = m - 1)
    {B : Set (List Bool)} {r : Fin N → ℕ} (hr : ∀ t, 2 ≤ r t ∧ r t ≤ m)
    (hc : ∀ w, w ∈ fixedDegreeInsertion 1 {List.replicate m true} B ↔
      w.count true = Y ∧ w.count false = m - 1 ∧ ∀ t, w = f t → r t ≤ 1) :
    (fixedDegreeInsertion 1 {List.replicate m true} B).ncard =
      (Y + m - 1).choose (m - 1) - N := by
  have sub : Set.range f ⊆ words m Y := by
    rintro _ ⟨t, rfl⟩
    exact hw t
  have he : fixedDegreeInsertion 1 {List.replicate m true} B =
      words m Y \ Set.range f := by
    ext w
    rw [hc]
    constructor
    · rintro ⟨ha, hb, h⟩
      refine ⟨⟨ha, hb⟩, ?_⟩
      rintro ⟨t, rfl⟩
      exact (Nat.not_le_of_lt (hr t).1) (h t rfl)
    · rintro ⟨⟨ha, hb⟩, hn⟩
      exact ⟨ha, hb, fun t h => (hn ⟨t, h.symm⟩).elim⟩
  rw [he, Set.ncard_sdiff sub (Set.finite_range f), (words_size hm Y).2,
    Set.ncard_range_of_injective hf, Nat.card_eq_fintype_card, Fintype.card_fin]

-- The new words at a positive step are in bijection with the corresponding
-- positions of the prescription, including repeated degrees.
private theorem higher_card {Y : ℕ} {r : Fin N → ℕ}
    {B : Set (List Bool)} {f : Fin N → List Bool} (hf : Function.Injective f)
    (hw : ∀ t, (f t).count true = Y ∧ (f t).count false = m - 1)
    (hc : ∀ k : ℕ, 0 < k → ∀ w,
      w ∈ fixedDegreeInsertion k {List.replicate m true} B ↔
        w.count true = Y ∧ w.count false = m - 1 ∧ ∀ t, w = f t → r t ≤ k)
    (k : ℕ) (hk : 0 < k) :
    {w : List Bool | w ∈ fixedDegreeInsertion (k + 1) {List.replicate m true} B ∧
      w ∉ fixedDegreeInsertion k {List.replicate m true} B}.ncard =
        {t : Fin N | r t = k + 1}.ncard := by
  let A : Set (List Bool) := {List.replicate m true}
  have image : {w : List Bool | w ∈ fixedDegreeInsertion (k + 1) A B ∧
      w ∉ fixedDegreeInsertion k A B} = f '' {t : Fin N | r t = k + 1} := by
    ext w
    constructor
    · rintro ⟨ha, hb⟩
      obtain ⟨ht, hu, hle⟩ := (hc _ (Nat.succ_pos k) w).mp ha
      have hm : ¬ ∀ t, w = f t → r t ≤ k :=
        fun h => hb ((hc k hk w).mpr ⟨ht, hu, h⟩)
      push Not at hm
      obtain ⟨t, he, hgt⟩ := hm
      exact ⟨t, le_antisymm (hle t he) hgt, he.symm⟩
    · rintro ⟨t, ht, rfl⟩
      change r t = k + 1 at ht
      refine ⟨(hc _ (Nat.succ_pos k) _).mpr ⟨(hw t).1, (hw t).2, ?_⟩, ?_⟩
      · intro u he
        exact (congrArg r (hf he).symm).trans_le ht.le
      · intro h
        have := ((hc k hk _).mp h).2.2 t rfl
        omega
  exact (congrArg Set.ncard image).trans (Set.ncard_image_of_injective _ hf)

private theorem first_output {B : Set (List Bool)} (hB : B.Nonempty) (m : ℕ) :
    (fixedDegreeInsertion 1 {List.replicate m true} B).Nonempty := by
  obtain ⟨v, hv⟩ := hB
  refine ⟨v ++ List.replicate m true, [(v, List.replicate m true)], rfl, [], ?_, ?_, ?_⟩
  · simpa [baseWord] using hv
  · simp [sourceWord]
  · simp [pairOutput]

private theorem spectrum_eq {Y : ℕ} {r : Fin N → ℕ}
    {B : Set (List Bool)} (hB : B.Nonempty) (hr : ∀ t, 2 ≤ r t ∧ r t ≤ m)
    {f : Fin N → List Bool} (hf : Function.Injective f)
    (hw : ∀ t, (f t).count true = Y ∧ (f t).count false = m - 1)
    (hc : ∀ k : ℕ, 0 < k → ∀ w,
      w ∈ fixedDegreeInsertion k {List.replicate m true} B ↔
        w.count true = Y ∧ w.count false = m - 1 ∧ ∀ t, w = f t → r t ≤ k) :
    degrees {List.replicate m true} B = insert 1 (Set.range r) := by
  have late (t : Fin N) :
      f t ∈ fixedDegreeInsertion (r t) {List.replicate m true} B := by
    apply (hc _ (lt_of_lt_of_le (by decide : 0 < 2) (hr t).1) _).mpr
    exact ⟨(hw t).1, (hw t).2, fun u h => le_of_eq (congrArg r (hf h).symm)⟩
  ext k
  constructor
  · rintro ⟨hk, w, h, hmin⟩
    obtain ⟨ha, hb, he⟩ := (hc k hk w).mp h
    by_cases hs : ∃ t, w = f t
    · obtain ⟨t, rfl⟩ := hs
      have hpos : 0 < r t := lt_of_lt_of_le (by decide : 0 < 2) (hr t).1
      exact Or.inr ⟨t, le_antisymm (he t rfl) (hmin _ hpos (late t))⟩
    · have hk' := hmin 1 (by decide) ((hc 1 (by decide) w).mpr
        ⟨ha, hb, fun t e => (hs ⟨t, e⟩).elim⟩)
      exact Or.inl (by omega)
  · rintro (rfl | ⟨t, rfl⟩)
    · obtain ⟨w, hw⟩ := first_output hB m
      exact ⟨by decide, w, hw, fun _ hj _ => hj⟩
    · exact ⟨lt_of_lt_of_le (by decide : 0 < 2) (hr t).1, f t, late t,
        fun j hj h => ((hc j hj _).mp h).2.2 t rfl⟩

/-- Each position of the list specifies a distinct exceptional word.
The stage equivalence covers every word of the given profile. -/
theorem prescribe (m N : ℕ) (hm : 2 ≤ m) (r : Fin N → ℕ)
    (hr : ∀ t, 2 ≤ r t ∧ r t ≤ m) :
    let Y := 2 * m ^ 2 + (2 * m + 1) * N
    let A : Set (List Bool) := {List.replicate m true}
    ∃ (B : Set (List Bool)) (f : Fin N → List Bool),
      B.Finite ∧ B.Nonempty ∧
      (∀ v ∈ B, v.count true + m = Y ∧ v.count false = m - 1 ∧
        spectrum (List.replicate m true) v = {k | 1 ≤ k ∧ k ≤ m}) ∧
      Function.Injective f ∧
      (∀ t, (f t).count true = Y ∧ (f t).count false = m - 1) ∧
      (∀ k : ℕ, 0 < k → ∀ w : List Bool,
        w ∈ fixedDegreeInsertion k A B ↔
          w.count true = Y ∧ w.count false = m - 1 ∧ ∀ t, w = f t → r t ≤ k) ∧
      (fixedDegreeInsertion 1 A B).ncard = (Y + m - 1).choose (m - 1) - N ∧
      (∀ k : ℕ, 0 < k →
        {w : List Bool | w ∈ fixedDegreeInsertion (k + 1) A B ∧
          w ∉ fixedDegreeInsertion k A B}.ncard = {t : Fin N | r t = k + 1}.ncard) ∧
      degrees A B = insert 1 (Set.range r) := by
  intro Y A
  have hbig : m*m < Y := by
    unfold Y
    nlinarith
  obtain ⟨a, b, p, hab, ht, hp, sep⟩ := place hm N
  obtain ⟨z, hz⟩ := increments hr
  obtain ⟨H, hH, hc⟩ := realize hm hbig hab ht hp sep hz
  let f := fun t => encode (p t)
  let B := encode '' H
  have hf : Function.Injective f := by
    intro t u h
    have he : p t = p u := faithful hm h
    exact sep t u (by rw [he]; omega) (by rw [he]; omega)
  have hw (t) : (f t).count true = Y ∧ (f t).count false = m - 1 :=
    ⟨(encode_counts hm (p t)).1.trans (ht t), (encode_counts hm (p t)).2⟩
  have hhost (v) (hv : v ∈ B) : v.count true + m = Y ∧ v.count false = m - 1 ∧
      spectrum (List.replicate m true) v = {k | 1 ≤ k ∧ k ≤ m} := by
    obtain ⟨x, hx, rfl⟩ := hv
    obtain ⟨h₁, h₂⟩ := encode_counts hm x
    refine ⟨by rw [h₁, hH x hx], h₂, ?_⟩
    have hs := inserted_spectrum true m (spineB m) (List.ofFn x)
      (by simp [spineB]) (width hm x) (by omega)
    have hwid : (spineB m).length + 1 = m := by simp only [spineB, List.length_replicate]; omega
    rwa [hwid, min_self] at hs
  have hfin : B.Finite := by
    apply (words_size hm (Y - m)).1.subset
    intro v hv
    obtain ⟨h₁, h₂, _⟩ := hhost v hv
    exact ⟨by omega, h₂⟩
  have hne : B.Nonempty := by
    let x : Counts m := fun i => if a = i then Y else 0
    have hy : mass x = Y := by simp [mass, x]
    obtain ⟨ha, hb⟩ := encode_counts hm x
    have h : encode x ∈ fixedDegreeInsertion m A B :=
      (hc m (by omega) _).mpr ⟨ha.trans hy, hb, fun t _ => (hr t).2⟩
    obtain ⟨_, _, v, hv, _⟩ := stage_to_mask h
    exact ⟨v, hv⟩
  exact ⟨B, f, hfin, hne, hhost, hf, hw, hc,
    degree_one_card hm hf hw hr (hc 1 (by decide)), higher_card hf hw hc,
    spectrum_eq hne hr hf hw hc⟩

/-- Every finite set of positive integers containing one is the spectrum
of a unary singleton and finite nonempty binary hosts. -/
theorem finite_spectra (S : Set ℕ) (hfin : S.Finite) (h1 : 1 ∈ S)
    (hpos : ∀ k ∈ S, 0 < k) :
    ∃ (m : ℕ) (B : Set (List Bool)), 2 ≤ m ∧ B.Finite ∧ B.Nonempty ∧
      degrees {List.replicate m true} B = S := by
  classical
  let T := S \ {1}
  have ht : T.Finite := hfin.sdiff
  let _ := ht.fintype
  let e := (Fintype.equivFin T).symm
  let r := fun t => (e t).val
  obtain ⟨b, hb⟩ := hfin.bddAbove
  have hr (t) : 2 ≤ r t ∧ r t ≤ max 2 b := by
    have he : r t ∈ T := (e t).property
    have hpos' := hpos (r t) he.1
    have hne : r t ≠ 1 := he.2
    exact ⟨by omega, le_trans (hb he.1) (le_max_right _ _)⟩
  obtain ⟨B, f, hB, hn, _, _, _, _, _, _, hd⟩ :=
    prescribe (max 2 b) (Fintype.card T) (le_max_left _ _) r hr
  refine ⟨max 2 b, B, le_max_left _ _, hB, hn, hd.trans ?_⟩
  ext k
  constructor
  · rintro (rfl | ⟨t, rfl⟩)
    · exact h1
    · exact (e t).property.1
  · intro hk
    by_cases he : k = 1
    · exact Or.inl he
    · let u : T := ⟨k, hk, he⟩
      exact Or.inr ⟨e.symm u, congrArg Subtype.val (e.apply_symm_apply u)⟩

end D5.S1.Words.PrescribedInsertionMultiplicities
