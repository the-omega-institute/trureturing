/- GID: D5/S3/Combinatorics/Partitions/SaganSundaramEL/NonbottomIntervals
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/SaganSundaramEL/NonbottomIntervals
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Greedy cover labels transfer to nonbottom intervals in the divisible restriction. -/
import D5.S3.Combinatorics.Partitions.SaganSundaramEL.DivisibleCuts

/-! Strict and weak EL labels on nonbottom-source intervals of the divisible face poset. -/
namespace Rossi.SaganDivisible

open Finset CutLocality D5.S3.Combinatorics.Graph.PrefixHamming
open scoped Classical

noncomputable section

variable {d n m : ℕ}

private abbrev native (x : DivisibleChain d n) : Face n := (x.val : Face n)

/-- A saturated chain in the divisible face poset, with nonbottom endpoints. -/
inductive DivisibleSaturatedChain : DivisibleChain d n → DivisibleChain d n → Type
  | nil (x : DivisibleChain d n) : DivisibleSaturatedChain x x
  | cons {x y z : DivisibleChain d n}
      (cover : (x : DivisibleFace d n) ⋖ (y : DivisibleFace d n))
      (tail : DivisibleSaturatedChain y z) : DivisibleSaturatedChain x z

namespace DivisibleSaturatedChain

def toNative : {x y : DivisibleChain d n} → DivisibleSaturatedChain x y →
    GreedyIntervals.SaturatedChain (x.val : Face n) (y.val : Face n)
  | _, _, .nil x => .nil (native x)
  | _, _, .cons h t => .cons ((cover_iff_native _ _).mp h) t.toNative

private def retain (x : DivisibleChain d n) (v : Face n) (h : native x ≤ v) :
    DivisibleChain d n :=
  match v with
  | none => (WithBot.coe_ne_bot (le_bot_iff.mp h)).elim
  | some v => ⟨v, x.property.1, cutDivisible_of_le (WithBot.coe_le_coe.mp h) x.property.2⟩

private theorem native_retain (x : DivisibleChain d n) (v : Face n) (h : native x ≤ v) :
    native (retain x v h) = v := by
  cases v using WithBot.recBotCoe with
  | bot => exact (WithBot.coe_ne_bot (le_bot_iff.mp h)).elim
  | coe => rfl

private def lift {a b : Face n} (c : GreedyIntervals.SaturatedChain a b)
    (x y : DivisibleChain d n) (ha : native x = a) (hb : native y = b) :
    DivisibleSaturatedChain x y := by
  induction c generalizing x y with
  | nil a =>
    have h : x = y := by
      apply Subtype.ext
      exact WithBot.coe_injective (ha.trans hb.symm)
    subst y
    exact .nil x
  | @cons a v b h t ih =>
    let z := retain x v (ha ▸ h.lt.le)
    have hz : native z = v := native_retain _ _ _
    have hcover : native x ⋖ native z := by simpa only [ha, hz] using h
    exact .cons ((cover_iff_native x z).mpr hcover) (ih z y hz hb)

private theorem lift_toNative {x y : DivisibleChain d n}
    (c : DivisibleSaturatedChain x y) : lift c.toNative x y rfl rfl = c := by
  induction c with
  | nil x => rfl
  | @cons x z y h t ih =>
    change DivisibleSaturatedChain.cons h (lift t.toNative z y rfl rfl) = .cons h t
    exact congrArg (DivisibleSaturatedChain.cons h) ih

private theorem toNative_lift {a b : Face n} (c : GreedyIntervals.SaturatedChain a b)
    (x y : DivisibleChain d n) (ha : native x = a) (hb : native y = b) :
    HEq (lift c x y ha hb).toNative c := by
  induction c generalizing x y with
  | nil a =>
    have h : x = y := Subtype.ext (WithBot.coe_injective (ha.trans hb.symm))
    subst y
    subst a
    rfl
  | @cons a v b h t ih =>
    subst a
    subst b
    cases v using WithBot.recBotCoe with
    | bot => exact (WithBot.coe_ne_bot (le_bot_iff.mp h.lt.le)).elim
    | coe v =>
      rw [lift, toNative]
      let z := retain x (v : Face n) h.lt.le
      have hz : native z = (v : Face n) := rfl
      have ht := eq_of_heq (ih z y hz rfl)
      exact heq_of_eq (congrArg (GreedyIntervals.SaturatedChain.cons h) ht)

/-- Forgetting the divisibility proofs gives exactly the native saturated chains. -/
private def nativeEquiv (x y : DivisibleChain d n) :
    DivisibleSaturatedChain x y ≃ GreedyIntervals.SaturatedChain (x.val : Face n) (y.val : Face n) where
  toFun := toNative
  invFun c := lift c x y rfl rfl
  left_inv := lift_toNative
  right_inv c := eq_of_heq (toNative_lift c x y rfl rfl)

def word (label : DivisibleChain d n → DivisibleChain d n → ℕ) :
    {x y : DivisibleChain d n} → DivisibleSaturatedChain x y → List ℕ
  | _, _, .nil _ => []
  | x, _, .cons (y := y) _ t => label x y :: t.word label

theorem eq_nil (x : DivisibleChain d n) (c : DivisibleSaturatedChain x x) :
    c = .nil x := by
  generalize he : x = y at c
  cases c with
  | nil => rfl
  | @cons _ z _ h t =>
    have hle : (z : DivisibleFace d n) ≤ (y : DivisibleFace d n) :=
      forget_le_iff.mp t.toNative.le
    exact (h.lt.not_ge (he ▸ hle)).elim

end DivisibleSaturatedChain

open DivisibleSaturatedChain

private theorem blocks_le (hd : 0 < d) (hn : n = d * m) (p : DivisiblePartition d n) :
    p.val.separators + 1 ≤ m := by
  classical
  have hcard : n = ∑ i : Fin (p.val.separators + 1),
      (univ.filter fun a => p.val.blockOf a = i).card := by
    simpa using (card_eq_sum_card_fiberwise (f := p.val.blockOf)
      (s := univ) (t := univ) (fun _ _ => mem_univ _))
  have hmin (i : Fin (p.val.separators + 1)) :
      d ≤ (univ.filter fun a => p.val.blockOf a = i).card := by
    obtain ⟨a, ha⟩ := p.val.onto i
    exact Nat.le_of_dvd (card_pos.mpr ⟨a, by simp [ha]⟩) (p.property i)
  have hmul : d * (p.val.separators + 1) ≤ n := calc
    d * (p.val.separators + 1) ≤ ∑ i : Fin (p.val.separators + 1),
        (univ.filter fun a => p.val.blockOf a = i).card := by
      simpa [Finset.sum_const, Nat.mul_comm] using
        (Finset.sum_le_sum (s := (univ : Finset (Fin (p.val.separators + 1))))
          (fun i _ => hmin i))
    _ = n := hcard.symm
  exact Nat.le_of_mul_le_mul_left (hn ▸ hmul) hd

private theorem units_le_ground (hd : 0 < d) (hn : n = d * m) : m ≤ n := by
  simpa only [Nat.one_mul, ← hn] using Nat.mul_le_mul_right m hd

private theorem partition_cases (x : DivisibleChain d n) :
    ∃ p : DivisiblePartition d n, divisiblePartitionsEquiv p = x :=
  divisiblePartitionsEquiv.surjective x

private theorem cover_merge_cases {x y : DivisibleChain d n}
    (h : (x : DivisibleFace d n) ⋖ (y : DivisibleFace d n)) :
    ∃ (p : DivisiblePartition d n) (i : Fin p.val.separators),
      x = divisiblePartitionsEquiv p ∧ y = divisiblePartitionsEquiv (merge p i) := by
  obtain ⟨p, rfl⟩ := partition_cases x
  obtain ⟨q, rfl⟩ := partition_cases y
  obtain ⟨i, rfl, _⟩ := (restricted_cover_iff_merge p q).mp h
  exact ⟨p, i, rfl, rfl⟩

/-- The registered source rank is the number of block units minus the number of blocks. -/
private def divisibleRank (m : ℕ) (x : DivisibleChain d n) : ℕ :=
  m - ((occupied x.val).card + 1)

theorem divisibleRank_partition (m : ℕ) (p : DivisiblePartition d n) :
    divisibleRank m (divisiblePartitionsEquiv p) = m - (p.val.separators + 1) := by
  change m - ((GreedyIntervals.present p.val).card + 1) = _
  have hp : GreedyIntervals.present p.val = univ.image (cutRank p.val) := by
    ext e
    simp [mem_occupied_iff_cutRank]
  rw [hp, card_image_of_injective _ (cutRank_strictMono p.val).injective, card_univ,
    Fintype.card_fin]

private theorem divisibleRank_cover_succ (hd : 0 < d) (hn : n = d * m) {x y : DivisibleChain d n}
    (h : (x : DivisibleFace d n) ⋖ (y : DivisibleFace d n)) :
    divisibleRank m y = divisibleRank m x + 1 := by
  obtain ⟨p, i, rfl, rfl⟩ := cover_merge_cases h
  have hblocks := blocks_le hd hn p
  have hi := i.isLt
  rw [divisibleRank_partition, divisibleRank_partition]
  change m - ((p.val.separators - 1) + 1) = m - (p.val.separators + 1) + 1
  omega

/-- For a bad deleted cut the label is m-k+b. For a good cut it is N-g. -/
def registeredMergeLabel (m : ℕ) (p : OrderedPartition n) (e : Rank n) : ℕ :=
  if BadAtRank p e then m - (p.separators + 1) + (GreedyIntervals.badRight p e).card
  else n.choose 2 - (GreedyIntervals.goodRight p e).card

/-- The registered strict label on nonbottom covers of the divisible face poset. -/
def registeredEdgeLabel (m : ℕ) (x y : DivisibleChain d n) : ℕ :=
  let s := occupied x.val \ occupied y.val
  if h : s.Nonempty then
    registeredMergeLabel m (divisiblePartitionsEquiv.symm x).val (s.min' h)
  else 0

theorem registeredEdgeLabel_merge (m : ℕ) (p : DivisiblePartition d n)
    (i : Fin p.val.separators) :
    registeredEdgeLabel m (divisiblePartitionsEquiv p) (divisiblePartitionsEquiv (merge p i)) =
      registeredMergeLabel m p.val (cutRank p.val i) := by
  have hp := divisiblePartitionsEquiv.symm_apply_apply p
  simp only [registeredEdgeLabel, hp]
  change (if h : (GreedyIntervals.present p.val \ GreedyIntervals.present (mergeAt p.val i)).Nonempty
    then registeredMergeLabel m p.val
      ((GreedyIntervals.present p.val \ GreedyIntervals.present (mergeAt p.val i)).min' h)
    else 0) = _
  have hi := mem_occupied_iff_cutRank.mpr ⟨i, rfl⟩
  have hs : GreedyIntervals.present p.val \ GreedyIntervals.present (mergeAt p.val i) =
      {cutRank p.val i} := by
    change occupied p.val.toCuts \ occupied (mergeAt p.val i).toCuts = _
    rw [occupied_mergeAt]
    ext e
    by_cases he : e = cutRank p.val i <;> simp [he, hi]
  rw [hs]
  simp

/-- The uniform downward translation of the bad label range. -/
def relabel (n m a : ℕ) : ℕ := if a ≤ n - 2 then a - (n - m) else a

private theorem relabel_lt_iff {a b : ℕ} (ha : n - m ≤ a) (hb : n - m ≤ b) :
    relabel n m a < relabel n m b ↔ a < b := by
  unfold relabel
  split <;> split <;> omega

private theorem relabel_eq_iff {a b : ℕ} (ha : n - m ≤ a) (hb : n - m ≤ b) :
    relabel n m a = relabel n m b ↔ a = b := by
  unfold relabel
  split <;> split <;> omega

private theorem good_threshold (hn : 2 ≤ n) : n - 2 < n.choose 2 - (n - 2) := by
  have hgap : 2 * (n - 2) < n.choose 2 := by
    obtain ⟨s, rfl⟩ : ∃ s, n = s + 2 := ⟨n - 2, by omega⟩
    rw [show s + 2 = (s + 1) + 1 by omega, Nat.choose_succ_succ',
      Nat.choose_one_right, Nat.choose_succ_succ', Nat.choose_one_right]
    omega
  omega

private theorem rightCounts_le (p : OrderedPartition n) (i : Fin p.separators) :
    (GreedyIntervals.badRight p (cutRank p i)).card ≤ p.separators - 1 ∧
    (GreedyIntervals.goodRight p (cutRank p i)).card ≤ p.separators - 1 := by
  classical
  let r := cutRank p i
  let rest := (univ.erase i).image (cutRank p)
  have hsub (S : Finset (Rank n))
      (hs : ∀ e ∈ S, e ∈ GreedyIntervals.present p ∧ r < e) :
      S.card ≤ p.separators - 1 := by
    have hin : S ⊆ rest := by
      intro e he
      obtain ⟨j, rfl⟩ := mem_occupied_iff_cutRank.mp (hs e he).1
      exact mem_image.mpr ⟨j, mem_erase.mpr ⟨fun eq => by
        subst j
        exact lt_irrefl r (hs _ he).2, mem_univ _⟩, rfl⟩
    exact (card_le_card hin).trans (by
      dsimp [rest]
      exact card_image_le.trans (by simp))
  exact ⟨hsub _ fun _ he => ⟨(GreedyIntervals.mem_badRight.mp he).1,
    (GreedyIntervals.mem_badRight.mp he).2.1⟩,
    hsub _ fun _ he => ⟨(GreedyIntervals.mem_goodRight.mp he).1,
      (GreedyIntervals.mem_goodRight.mp he).2.1⟩⟩

private theorem sourceRank_le_mergeLabel {p : OrderedPartition n} (i : Fin p.separators)
    (hn : 2 ≤ n) : GreedyIntervals.sourceRank p ≤ GreedyIntervals.mergeLabel p (cutRank p i) := by
  have hk : p.separators + 1 ≤ n := by
    simpa using Fintype.card_le_of_surjective _ p.onto
  have hi := i.isLt
  have hr := (rightCounts_le p i).2
  have hN := good_threshold hn
  unfold GreedyIntervals.mergeLabel GreedyIntervals.sourceRank
  split <;> omega

/-- On each cover the registered label is the native label with the bad range shifted. -/
theorem registeredEdgeLabel_eq_relabel (hd : 0 < d) (hn : n = d * m) (hn₂ : 2 ≤ n)
    {x y : DivisibleChain d n} (h : (x : DivisibleFace d n) ⋖ (y : DivisibleFace d n)) :
    registeredEdgeLabel m x y =
      relabel n m (GreedyIntervals.edgeLabel hn₂ (x.val : Face n) (y.val : Face n)) := by
  obtain ⟨p, i, rfl, rfl⟩ := cover_merge_cases h
  rw [registeredEdgeLabel_merge]
  change registeredMergeLabel m p.val (cutRank p.val i) =
    relabel n m (GreedyIntervals.edgeLabel hn₂ p.val.toCuts (mergeAt p.val i).toCuts)
  rw [GreedyIntervals.edgeLabel_merge]
  have hc := rightCounts_le p.val i
  have hi := i.isLt
  have hk := blocks_le hd hn p
  have hm := units_le_ground hd hn
  have hg := good_threshold hn₂
  by_cases hb : BadAtRank p.val (cutRank p.val i) <;>
    simp only [registeredMergeLabel, GreedyIntervals.mergeLabel, hb, ite_true, ite_false,
      GreedyIntervals.sourceRank, relabel] <;> split <;> omega

private theorem native_label_lower_bound (hd : 0 < d) (hn : n = d * m) (hn₂ : 2 ≤ n)
    {x y : DivisibleChain d n} (h : (x : DivisibleFace d n) ⋖ (y : DivisibleFace d n)) :
    n - m ≤ GreedyIntervals.edgeLabel hn₂ (native x) (native y) := by
  obtain ⟨p, i, rfl, rfl⟩ := cover_merge_cases h
  change n - m ≤ GreedyIntervals.edgeLabel hn₂ p.val.toCuts (mergeAt p.val i).toCuts
  rw [GreedyIntervals.edgeLabel_merge]
  have hlabel := sourceRank_le_mergeLabel i hn₂
  have hk := blocks_le hd hn p
  unfold GreedyIntervals.sourceRank at hlabel
  omega

private theorem registeredWord_eq_map (hd : 0 < d) (hn : n = d * m) (hn₂ : 2 ≤ n)
    {x y : DivisibleChain d n} (c : DivisibleSaturatedChain x y) :
    c.word (registeredEdgeLabel m) =
      (c.toNative.word (GreedyIntervals.edgeLabel hn₂)).map (relabel n m) := by
  induction c with
  | nil => rfl
  | cons h _ ih =>
    simp only [word, toNative, GreedyIntervals.SaturatedChain.word, List.map_cons, ih,
      registeredEdgeLabel_eq_relabel hd hn hn₂ h]

private theorem native_word_lower_bound (hd : 0 < d) (hn : n = d * m) (hn₂ : 2 ≤ n)
    {x y : DivisibleChain d n} (c : DivisibleSaturatedChain x y) :
    ∀ a ∈ c.toNative.word (GreedyIntervals.edgeLabel hn₂), n - m ≤ a := by
  induction c with
  | nil => simp [toNative, GreedyIntervals.SaturatedChain.word]
  | cons h _ ih =>
    simp only [toNative, GreedyIntervals.SaturatedChain.word, List.mem_cons]
    rintro a (rfl | ha)
    · exact native_label_lower_bound hd hn hn₂ h
    · exact ih a ha

private theorem relabel_lex_iff {w v : List ℕ}
    (hw : ∀ a ∈ w, n - m ≤ a) (hv : ∀ b ∈ v, n - m ≤ b) :
    List.Lex (· < ·) (w.map (relabel n m)) (v.map (relabel n m)) ↔ List.Lex (· < ·) w v := by
  induction w generalizing v with
  | nil => cases v <;> simp
  | cons a w ih =>
    cases v with
    | nil => simp
    | cons b v =>
      have ha := hw a (List.mem_cons_self ..)
      have hb := hv b (List.mem_cons_self ..)
      have ht := ih (fun x hx => hw x (List.mem_cons_of_mem a hx))
        (fun y hy => hv y (List.mem_cons_of_mem b hy))
      simp only [List.map_cons, List.cons_lex_cons_iff, relabel_lt_iff ha hb,
        relabel_eq_iff ha hb, ht]

private theorem registered_rising_iff_native (hd : 0 < d) (hn : n = d * m) (hn₂ : 2 ≤ n)
    {x y : DivisibleChain d n} (c : DivisibleSaturatedChain x y) :
    (c.word (registeredEdgeLabel m)).IsChain (· < ·) ↔
      (c.toNative.word (GreedyIntervals.edgeLabel hn₂)).IsChain (· < ·) := by
  rw [registeredWord_eq_map hd hn hn₂, List.isChain_map]
  have hb := native_word_lower_bound hd hn hn₂ c
  exact List.IsChain.iff_of_mem_imp (fun a b ha hc => relabel_lt_iff (hb a ha) (hb b hc))

private theorem registered_lex_iff_native (hd : 0 < d) (hn : n = d * m) (hn₂ : 2 ≤ n)
    {x y : DivisibleChain d n} (c t : DivisibleSaturatedChain x y) :
    List.Lex (· < ·) (c.word (registeredEdgeLabel m)) (t.word (registeredEdgeLabel m)) ↔
      List.Lex (· < ·) (c.toNative.word (GreedyIntervals.edgeLabel hn₂))
        (t.toNative.word (GreedyIntervals.edgeLabel hn₂)) := by
  rw [registeredWord_eq_map hd hn hn₂, registeredWord_eq_map hd hn hn₂]
  exact relabel_lex_iff (native_word_lower_bound hd hn hn₂ c) (native_word_lower_bound hd hn hn₂ t)

/-- With one divisor unit there is just one nonbottom face. -/
private theorem one_unit_nonbottom_eq (hn : n = d)
    (x y : DivisibleChain d n) : x = y := by
  have hempty (z : DivisibleChain d n) : z.val.cuts = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro c hc
    have hpos := (z.val.proper c hc).1
    have hlt := (z.val.proper c hc).2
    have hdiv := z.property.2.2 c hc
    have hle := Nat.le_of_dvd hpos hdiv
    omega
  exact Subtype.ext (CutChain.ext_cuts ((hempty x).trans (hempty y).symm))

/-- Every nonbottom-source interval has a unique strictly rising chain whose word
is strictly lexicographically earlier than the word of every other chain. -/
theorem registered_strict_el_above_bottom (hd : 0 < d) (hn : n = d * m)
    {x y : DivisibleChain d n} (hxy : (x : DivisibleFace d n) ≤ (y : DivisibleFace d n)) :
    ∃ c : DivisibleSaturatedChain x y, (c.word (registeredEdgeLabel m)).IsChain (· < ·) ∧
      (∀ t : DivisibleSaturatedChain x y,
        (t.word (registeredEdgeLabel m)).IsChain (· < ·) → t = c) ∧
      (∀ t : DivisibleSaturatedChain x y, t ≠ c →
        List.Lex (· < ·) (c.word (registeredEdgeLabel m)) (t.word (registeredEdgeLabel m))) := by
  by_cases hm : 2 ≤ m
  · have hn₂ := hm.trans (units_le_ground hd hn)
    let e := nativeEquiv x y
    have hle : native x ≤ native y := forget_le_iff.mpr hxy
    obtain ⟨c, hr, hu, hl⟩ := GreedyIntervals.strict_el_above_bottom hn₂ WithBot.coe_ne_bot hle
    have hc : (e.symm c).toNative = c := e.apply_symm_apply c
    refine ⟨e.symm c, ?_, ?_, ?_⟩
    · apply (registered_rising_iff_native hd hn hn₂ _).mpr
      rwa [hc]
    · intro t ht
      apply e.injective
      change t.toNative = (e.symm c).toNative
      rw [hc]
      exact hu _ ((registered_rising_iff_native hd hn hn₂ _).mp ht)
    · intro t ht
      apply (registered_lex_iff_native hd hn hn₂ _ _).mpr
      rw [hc]
      apply hl
      intro he
      apply ht
      apply e.injective
      change t.toNative = (e.symm c).toNative
      exact he.trans hc.symm
  · have hpos := x.property.1
    have hm₁ : m = 1 := by
      by_contra h
      have hm₀ : m = 0 := by omega
      simp [hm₀] at hn
      omega
    have hnd : n = d := by simpa [hm₁] using hn
    obtain rfl := one_unit_nonbottom_eq hnd x y
    exact ⟨.nil x, List.IsChain.nil, fun t _ => eq_nil x t,
      fun t ht => (ht (eq_nil x t)).elim⟩

private theorem divisibleRank_le_registeredEdgeLabel (hd : 0 < d) (hn : n = d * m)
    {x y : DivisibleChain d n} (h : (x : DivisibleFace d n) ⋖ (y : DivisibleFace d n)) :
    divisibleRank m x ≤ registeredEdgeLabel m x y := by
  obtain ⟨p, i, rfl, rfl⟩ := cover_merge_cases h
  rw [divisibleRank_partition, registeredEdgeLabel_merge, registeredMergeLabel]
  by_cases hb : BadAtRank p.val (cutRank p.val i)
  · rw [ite_eq_left hb]
    exact Nat.le_add_right _ _
  · rw [ite_eq_right hb]
    have hk := blocks_le hd hn p
    have hi := i.isLt
    have hm := units_le_ground hd hn
    have hlabel := sourceRank_le_mergeLabel i (by omega)
    rw [GreedyIntervals.sourceRank, GreedyIntervals.mergeLabel, ite_eq_right hb] at hlabel
    omega

/-- Weak labels subtract the registered rank of the source face. -/
def registeredWeakEdgeLabel (m : ℕ) (x y : DivisibleChain d n) : ℕ :=
  registeredEdgeLabel m x y - divisibleRank m x

theorem registeredWeakEdgeLabel_merge (m : ℕ) (p : DivisiblePartition d n)
    (i : Fin p.val.separators) :
    registeredWeakEdgeLabel m (divisiblePartitionsEquiv p) (divisiblePartitionsEquiv (merge p i)) =
      if BadAtRank p.val (cutRank p.val i) then
        (GreedyIntervals.badRight p.val (cutRank p.val i)).card
      else n.choose 2 - (m - (p.val.separators + 1)) -
        (GreedyIntervals.goodRight p.val (cutRank p.val i)).card := by
  rw [registeredWeakEdgeLabel, registeredEdgeLabel_merge, divisibleRank_partition,
    registeredMergeLabel]
  split <;> omega

/-- A chain starting at rank r subtracts r, r+1, and so on from its word. -/
private def subtractSourceRanks : ℕ → List ℕ → List ℕ
  | _, [] => []
  | r, a :: w => (a - r) :: subtractSourceRanks (r + 1) w

private def RankBound : ℕ → List ℕ → Prop
  | _, [] => True
  | r, a :: w => r ≤ a ∧ RankBound (r + 1) w

private theorem registeredWord_rankBound (hd : 0 < d) (hn : n = d * m)
    {x y : DivisibleChain d n} (c : DivisibleSaturatedChain x y) :
    RankBound (divisibleRank m x) (c.word (registeredEdgeLabel m)) := by
  induction c with
  | nil => trivial
  | cons h _ ih =>
    exact ⟨divisibleRank_le_registeredEdgeLabel hd hn h,
      divisibleRank_cover_succ hd hn h ▸ ih⟩

private theorem registeredWeakWord_eq_subtractSourceRanks (hd : 0 < d) (hn : n = d * m)
    {x y : DivisibleChain d n} (c : DivisibleSaturatedChain x y) :
    c.word (registeredWeakEdgeLabel m) =
      subtractSourceRanks (divisibleRank m x) (c.word (registeredEdgeLabel m)) := by
  induction c with
  | nil => rfl
  | cons h _ ih =>
    simp only [word, registeredWeakEdgeLabel, subtractSourceRanks, ih,
      divisibleRank_cover_succ hd hn h]

private theorem subtractSourceRanks_rising_iff {r : ℕ} {w : List ℕ} (hw : RankBound r w) :
    (subtractSourceRanks r w).IsChain (· ≤ ·) ↔ w.IsChain (· < ·) := by
  induction w generalizing r with
  | nil => simp [subtractSourceRanks]
  | cons a w ih =>
    cases w with
    | nil => simp [subtractSourceRanks]
    | cons b w =>
      change r ≤ a ∧ (r + 1 ≤ b ∧ RankBound (r + 1 + 1) w) at hw
      have hab : a - r ≤ b - (r + 1) ↔ a < b := by omega
      simp only [subtractSourceRanks, List.isChain_cons_cons]
      exact and_congr hab (ih hw.2)

private theorem subtractSourceRanks_lex_iff {r : ℕ} {w v : List ℕ}
    (hw : RankBound r w) (hv : RankBound r v) :
    List.Lex (· < ·) (subtractSourceRanks r w) (subtractSourceRanks r v) ↔ List.Lex (· < ·) w v := by
  induction w generalizing r v with
  | nil => cases v <;> simp [subtractSourceRanks]
  | cons a w ih =>
    cases v with
    | nil => simp [subtractSourceRanks]
    | cons b v =>
      change r ≤ a ∧ RankBound (r + 1) w at hw
      change r ≤ b ∧ RankBound (r + 1) v at hv
      have hlt : a - r < b - r ↔ a < b := by omega
      have heq : a - r = b - r ↔ a = b := by omega
      simp only [subtractSourceRanks, List.cons_lex_cons_iff, hlt, heq, ih hw.2 hv.2]

theorem registered_weak_rising_iff_strict (hd : 0 < d) (hn : n = d * m)
    {x y : DivisibleChain d n} (c : DivisibleSaturatedChain x y) :
    (c.word (registeredWeakEdgeLabel m)).IsChain (· ≤ ·) ↔
      (c.word (registeredEdgeLabel m)).IsChain (· < ·) := by
  rw [registeredWeakWord_eq_subtractSourceRanks hd hn]
  exact subtractSourceRanks_rising_iff (registeredWord_rankBound hd hn c)

theorem registered_weak_lex_iff_strict (hd : 0 < d) (hn : n = d * m)
    {x y : DivisibleChain d n} (c t : DivisibleSaturatedChain x y) :
    List.Lex (· < ·) (c.word (registeredWeakEdgeLabel m)) (t.word (registeredWeakEdgeLabel m)) ↔
      List.Lex (· < ·) (c.word (registeredEdgeLabel m)) (t.word (registeredEdgeLabel m)) := by
  rw [registeredWeakWord_eq_subtractSourceRanks hd hn, registeredWeakWord_eq_subtractSourceRanks hd hn]
  exact subtractSourceRanks_lex_iff (registeredWord_rankBound hd hn c)
    (registeredWord_rankBound hd hn t)

/-- The same lexicographically first chain is uniquely weakly rising for the weak labels. -/
theorem registered_weak_el_above_bottom (hd : 0 < d) (hn : n = d * m)
    {x y : DivisibleChain d n} (hxy : (x : DivisibleFace d n) ≤ (y : DivisibleFace d n)) :
    ∃ c : DivisibleSaturatedChain x y, (c.word (registeredWeakEdgeLabel m)).IsChain (· ≤ ·) ∧
      (∀ t : DivisibleSaturatedChain x y,
        (t.word (registeredWeakEdgeLabel m)).IsChain (· ≤ ·) → t = c) ∧
      (∀ t : DivisibleSaturatedChain x y, t ≠ c →
        List.Lex (· < ·) (c.word (registeredWeakEdgeLabel m))
          (t.word (registeredWeakEdgeLabel m))) := by
  obtain ⟨c, hr, hu, hl⟩ := registered_strict_el_above_bottom hd hn hxy
  exact ⟨c, (registered_weak_rising_iff_strict hd hn c).mpr hr,
    fun t ht => hu t ((registered_weak_rising_iff_strict hd hn t).mp ht),
    fun t ht => (registered_weak_lex_iff_strict hd hn c t).mpr (hl t ht)⟩

end
end Rossi.SaganDivisible
