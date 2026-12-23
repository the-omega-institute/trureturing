/- GID: D5/S3/Combinatorics/FairDivision/AnholcerC5Refutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FairDivision/AnholcerC5Refutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/Combinatorics/FairDivision/AnholcerC5Refutation.claim; result=D5/S3/Combinatorics/FairDivision/AnholcerC5Refutation.result; claim=D5/S3/Combinatorics/FairDivision/AnholcerC5Refutation.claim
   digest: No fixed thirteen-turn word guarantees EFX on the five-cycle. -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Finset.Sort

/-!
# Thirteen goods on the five-cycle

The negative answer to Problem 7.4's second question, “Is 13 ∈ σ(C₅)?”,
of Anholcer, Bartkowiak, Bosek and Grytczuk (arXiv:2612.02800v1).
The proof uses the top-block rankings of arXiv:2611.41596v1, Lemma 6.1,
and forces more early turns than the first eight positions can accommodate.
Lean turn indices start at zero.
-/

open Finset

namespace D5.S3.Combinatorics.FairDivision.AnholcerC5Refutation

private abbrev Word (Agent : Type*) (n : ℕ) := Fin n → Agent

/-- A ranking assigns each good a distinct position, with position zero best. -/
private abbrev Ranking (n : ℕ) := Equiv.Perm (Fin n)

private abbrev Profile (Agent : Type*) (n : ℕ) := Agent → Ranking n

private def score {n : ℕ} (r : Ranking n) (g : Fin n) : ℕ := n - (r g).val

private theorem score_le {n : ℕ} (r : Ranking n) (g : Fin n) : score r g ≤ n :=
  Nat.sub_le _ _

/-- The scores of a ranking are exactly the positive Borda values. -/
private theorem score_bijOn {n : ℕ} (r : Ranking n) :
    Set.BijOn (score r) Set.univ (Set.Icc 1 n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g _
    change 1 ≤ n - (r g).val ∧ n - (r g).val ≤ n
    have := (r g).isLt
    omega
  · intro t _ u _ h
    apply r.injective
    apply Fin.ext
    unfold score at h
    have := (r t).isLt
    have := (r u).isLt
    omega
  · intro v hv
    have hv' : 1 ≤ v ∧ v ≤ n := hv
    let position : Fin n := ⟨n - v, by omega⟩
    refine ⟨r.symm position, Set.mem_univ _, ?_⟩
    rw [score, r.apply_symm_apply]
    change n - (n - v) = v
    omega

private theorem score_injective {n : ℕ} (r : Ranking n) : Function.Injective (score r) :=
  fun _ _ h => (score_bijOn r).injOn (Set.mem_univ _) (Set.mem_univ _) h

/-- Each turn takes the favourite of its agent among the remaining goods.
A permutation `pick` makes the remaining goods exactly the images of that turn
and all later turns. -/
private def Sincere {Agent : Type*} {n : ℕ} (w : Word Agent n) (p : Profile Agent n)
    (pick : Equiv.Perm (Fin n)) : Prop :=
  ∀ t u, t < u → score (p (w t)) (pick u) < score (p (w t)) (pick t)

private theorem greedy_exists {Agent : Type*} {n : ℕ} (w : Word Agent n)
    (v : Agent → Fin n → ℕ) (hinj : ∀ i, Function.Injective (v i)) :
    ∃ pick : Equiv.Perm (Fin n), ∀ t u, t < u → v (w t) (pick u) < v (w t) (pick t) := by
  induction n with
  | zero =>
    exact ⟨Equiv.refl _, fun t => Fin.elim0 t⟩
  | succ n ih =>
    obtain ⟨first, _, hmax⟩ := exists_max_image univ (v (w 0)) univ_nonempty
    let remaining := first.succAbove
    obtain ⟨tail, htail⟩ := ih (fun t => w t.succ) (fun i t => v i (remaining t))
      (fun i => (hinj i).comp Fin.succAbove_right_injective)
    let next : Fin (n + 1) → Fin (n + 1) :=
      Fin.cases first (fun t => remaining (tail t))
    have hinjNext : Function.Injective next := by
      intro t u
      induction t using Fin.cases with
      | zero =>
        induction u using Fin.cases with
        | zero =>
          intro _
          rfl
        | succ u => exact fun he => (Fin.ne_succAbove first (tail u) he).elim
      | succ t =>
        induction u using Fin.cases with
        | zero => exact fun he => (Fin.succAbove_ne first (tail t) he).elim
        | succ u =>
          exact fun he => congrArg Fin.succ (tail.injective (Fin.succAbove_right_injective he))
    let pick := Equiv.ofBijective next hinjNext.bijective_of_finite
    refine ⟨pick, fun t u => ?_⟩
    refine Fin.cases ?_ (fun t => ?_) t <;> refine Fin.cases ?_ (fun u => ?_) u
    · exact fun h => (lt_irrefl _ h).elim
    · intro _
      exact lt_of_le_of_ne (hmax (remaining (tail u)) (mem_univ _))
        ((hinj (w 0)).ne (Fin.succAbove_ne first _))
    · intro h
      exact (not_lt_of_ge (Fin.zero_le _) h).elim
    · intro h
      exact htail t u (Fin.succ_lt_succ_iff.mp h)

private theorem sincere_unique {Agent : Type*} {n : ℕ} {w : Word Agent n} {p : Profile Agent n}
    {first second : Equiv.Perm (Fin n)} (hfirst : Sincere w p first) (hsecond : Sincere w p second) :
    first = second := by
  apply Equiv.ext
  intro t
  induction t using Fin.strong_induction_on with
  | h t ih =>
    by_contra hne
    let u := second.symm (first t)
    let v := first.symm (second t)
    have hu : second u = first t := second.apply_symm_apply _
    have hv : first v = second t := first.apply_symm_apply _
    have htu : t < u := by
      rcases lt_trichotomy u t with hlt | heq | hgt
      · exact (hlt.ne (first.injective ((ih u hlt).trans hu))).elim
      · exact (hne (by simpa only [heq] using hu.symm)).elim
      · exact hgt
    have htv : t < v := by
      rcases lt_trichotomy v t with hlt | heq | hgt
      · exact (hlt.ne (second.injective ((ih v hlt).symm.trans hv))).elim
      · exact (hne (by simpa only [heq] using hv)).elim
      · exact hgt
    have h₁ := hfirst t v htv
    have h₂ := hsecond t u htu
    rw [hv] at h₁
    rw [hu] at h₂
    exact (lt_asymm h₁ h₂)

/-- Every positive-Borda profile gives a unique sincere run of a fixed word. -/
private theorem sincere_existsUnique {Agent : Type*} {n : ℕ} (w : Word Agent n) (p : Profile Agent n) :
    ∃! pick, Sincere w p pick := by
  obtain ⟨pick, hpick⟩ := greedy_exists w (fun i => score (p i)) (fun i => score_injective (p i))
  exact ⟨pick, hpick, fun other hother => sincere_unique hother hpick⟩

private def turns {Agent : Type*} [DecidableEq Agent] {n : ℕ}
    (w : Word Agent n) (i : Agent) : Finset (Fin n) :=
  univ.filter fun t => w t = i

@[simp] private theorem mem_turns {Agent : Type*} [DecidableEq Agent] {n : ℕ}
    {w : Word Agent n} {i : Agent} {t : Fin n} : t ∈ turns w i ↔ w t = i := by
  simp [turns]

private def bundle {Agent : Type*} [DecidableEq Agent] {n : ℕ}
    (w : Word Agent n) (pick : Equiv.Perm (Fin n)) (i : Agent) : Finset (Fin n) :=
  (turns w i).map pick.toEmbedding

@[simp] private theorem bundle_refl {Agent : Type*} [DecidableEq Agent] {n : ℕ}
    (w : Word Agent n) (i : Agent) : bundle w (Equiv.refl _) i = turns w i := by
  ext t
  simp [bundle]

private def value {n : ℕ} (r : Ranking n) (s : Finset (Fin n)) : ℕ :=
  ∑ g ∈ s, score r g

private def EFX {Agent : Type*} [DecidableEq Agent] {n : ℕ} (edge : Agent → Agent → Prop)
    (w : Word Agent n) (p : Profile Agent n) (pick : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j, edge i j → ∀ g ∈ bundle w pick j,
    value (p i) ((bundle w pick j).erase g) ≤ value (p i) (bundle w pick i)

private def Universal {Agent : Type*} [DecidableEq Agent] {n : ℕ} (edge : Agent → Agent → Prop)
    (w : Word Agent n) : Prop :=
  ∀ p, ∃ pick, Sincere w p pick ∧ EFX edge w p pick

section Promotion

variable {n : ℕ}

/-- Promoted goods precede the others. Within either block, use turn order. -/
private def precedes (block : Finset (Fin n)) (t u : Fin n) : Prop :=
  (t ∈ block ∧ u ∉ block) ∨ ((t ∈ block ↔ u ∈ block) ∧ t < u)

private instance (block : Finset (Fin n)) : DecidableRel (precedes block) :=
  fun t u => inferInstanceAs (Decidable
    ((t ∈ block ∧ u ∉ block) ∨ ((t ∈ block ↔ u ∈ block) ∧ t < u)))

private theorem precedes_trans {block : Finset (Fin n)} {a b c : Fin n}
    (hab : precedes block a b) (hbc : precedes block b c) : precedes block a c := by
  rcases hab with ⟨ha, hb⟩ | ⟨hab, hlt⟩
  · rcases hbc with ⟨hb', _⟩ | ⟨hbc, _⟩
    · exact (hb hb').elim
    · exact Or.inl ⟨ha, fun h => hb (hbc.mpr h)⟩
  · rcases hbc with ⟨hb, hc⟩ | ⟨hbc, hlt'⟩
    · exact Or.inl ⟨hab.mpr hb, hc⟩
    · exact Or.inr ⟨hab.trans hbc, hlt.trans hlt'⟩

private theorem precedes_total {block : Finset (Fin n)} {t u : Fin n} (h : t ≠ u) :
    precedes block t u ∨ precedes block u t := by
  by_cases ht : t ∈ block <;> by_cases hu : u ∈ block
  · rcases lt_or_gt_of_ne h with h | h
    · exact Or.inl (Or.inr ⟨iff_of_true ht hu, h⟩)
    · exact Or.inr (Or.inr ⟨iff_of_true hu ht, h⟩)
  · exact Or.inl (Or.inl ⟨ht, hu⟩)
  · exact Or.inr (Or.inl ⟨hu, ht⟩)
  · rcases lt_or_gt_of_ne h with h | h
    · exact Or.inl (Or.inr ⟨iff_of_false ht hu, h⟩)
    · exact Or.inr (Or.inr ⟨iff_of_false hu ht, h⟩)

private def before (block : Finset (Fin n)) (t : Fin n) : Finset (Fin n) :=
  univ.filter fun u => precedes block u t

@[simp] private theorem mem_before {block : Finset (Fin n)} {t u : Fin n} :
    u ∈ before block t ↔ precedes block u t := by simp [before]

private theorem notMem_before (block : Finset (Fin n)) (t : Fin n) :
    t ∉ before block t := by simp [precedes]

private theorem card_before_lt {block : Finset (Fin n)} {t u : Fin n}
    (h : precedes block t u) : (before block t).card < (before block u).card := by
  apply card_lt_card
  have hab : before block t ⊆ before block u := by
    intro x hx
    exact mem_before.mpr (precedes_trans (mem_before.mp hx) h)
  exact (ssubset_iff_of_subset hab).mpr ⟨t, mem_before.mpr h, notMem_before block t⟩

private def position (block : Finset (Fin n)) (t : Fin n) : Fin n :=
  ⟨(before block t).card, by
    have h := card_lt_card ((ssubset_iff_of_subset (subset_univ (before block t))).mpr
      ⟨t, mem_univ t, notMem_before block t⟩)
    simpa using h⟩

/-- Stable promotion defines a positive-Borda ranking for any block of turns. -/
private noncomputable def promote (block : Finset (Fin n)) : Ranking n :=
  Equiv.ofBijective (position block) (Function.Injective.bijective_of_finite (by
    intro t u heq
    by_contra h
    have hv := congrArg Fin.val heq
    change (before block t).card = (before block u).card at hv
    rcases precedes_total (block := block) h with h | h
    · exact (Nat.ne_of_lt (card_before_lt h)) hv
    · exact (Nat.ne_of_gt (card_before_lt h)) hv))

private theorem score_promote (block : Finset (Fin n)) (t : Fin n) :
    score (promote block) t = n - (before block t).card := rfl

private theorem promoted_score_bound {block : Finset (Fin n)} {t : Fin n}
    (ht : t ∈ block) : n + 1 - block.card ≤ score (promote block) t := by
  rw [score_promote]
  have hsub : before block t ⊆ block := by
    intro x hx
    rcases mem_before.mp hx with ⟨_, hn⟩ | ⟨h, _⟩
    · exact (hn ht).elim
    · exact h.mpr ht
  have hcard := card_lt_card ((ssubset_iff_of_subset hsub).mpr
    ⟨t, ht, notMem_before block t⟩)
  omega

private theorem unpromoted_score {block : Finset (Fin n)} {t : Fin n}
    (ht : t ∉ block) (h : ∀ u ∈ block, u < t) : score (promote block) t = n - t.val := by
  rw [score_promote]
  have heq : before block t = Iio t := by
    ext u
    rw [mem_before, mem_Iio]
    constructor
    · rintro (⟨hu, _⟩ | ⟨_, hu⟩)
      · exact h u hu
      · exact hu
    · intro hu
      by_cases hm : u ∈ block
      · exact Or.inl ⟨hm, ht⟩
      · exact Or.inr ⟨iff_of_false hm ht, hu⟩
  rw [heq, Fin.card_Iio]

private theorem score_promote_lt {block : Finset (Fin n)} {t u : Fin n}
    (h : precedes block t u) : score (promote block) u < score (promote block) t := by
  have hlt := card_before_lt h
  have hn := (position block u).isLt
  change (before block u).card < n at hn
  simp only [score_promote]
  omega

private theorem score_chronological_lt {t u : Fin n} (h : t < u) :
    score (Equiv.refl _) u < score (Equiv.refl _) t := by
  change n - u.val < n - t.val
  have := u.isLt
  have : t.val < u.val := h
  omega

variable {Agent : Type*} [DecidableEq Agent]

/-- Only the observer changes her ranking. -/
private noncomputable def promotionProfile (i : Agent) (block : Finset (Fin n)) : Profile Agent n :=
  fun j => if j = i then promote block else Equiv.refl _

/-- If a promoted good comes after an own pick, that pick must also be promoted. -/
private theorem promotion_sincere (w : Word Agent n) (i : Agent) (block : Finset (Fin n))
    (h : ∀ t ∈ turns w i, ∀ u ∈ block, t < u → t ∈ block) :
    Sincere w (promotionProfile i block) (Equiv.refl _) := by
  intro t u htu
  change score (promotionProfile i block (w t)) u < score (promotionProfile i block (w t)) t
  by_cases hi : w t = i
  · rw [promotionProfile, ite_eq_left hi]
    apply score_promote_lt
    by_cases hu : u ∈ block
    · exact Or.inr ⟨iff_of_true (h t (mem_turns.mpr hi) u hu htu) hu, htu⟩
    · by_cases ht : t ∈ block
      · exact Or.inl ⟨ht, hu⟩
      · exact Or.inr ⟨iff_of_false ht hu, htu⟩
  · rw [promotionProfile, ite_eq_right hi]
    exact score_chronological_lt htu

private theorem promoted_comparison {edge : Agent → Agent → Prop} {w : Word Agent n}
    (h : Universal edge w) {i j : Agent} (hij : edge i j) (block : Finset (Fin n))
    (hs : ∀ t ∈ turns w i, ∀ u ∈ block, t < u → t ∈ block)
    {target : Finset (Fin n)} (ht : target ⊆ turns w j)
    (hc : target.card < (turns w j).card) :
    value (promote block) target ≤ value (promote block) (turns w i) := by
  obtain ⟨g, hg, hnot⟩ := exists_mem_notMem_of_card_lt_card hc
  obtain ⟨pick, hpick, hefx⟩ := h (promotionProfile i block)
  obtain ⟨canonical, _, hunique⟩ := sincere_existsUnique w (promotionProfile i block)
  have hp : pick = Equiv.refl _ :=
    (hunique pick hpick).trans (hunique _ (promotion_sincere w i block hs)).symm
  subst pick
  have he := hefx i j hij g (by simpa using hg)
  simp only [bundle_refl, promotionProfile] at he
  refine le_trans ?_ he
  exact sum_le_sum_of_subset (by
    intro x hx
    exact mem_erase.mpr ⟨fun h => hnot (h ▸ hx), ht hx⟩)

end Promotion

section EdgeBounds

variable {Agent : Type*} [DecidableEq Agent]
variable {edge : Agent → Agent → Prop} {w : Word Agent 13} {i j : Agent}

private theorem disjoint_turns {n : ℕ} (w : Word Agent n) (hij : i ≠ j) :
    Disjoint (turns w i) (turns w j) := by
  refine disjoint_left.mpr fun t hi hj => hij ?_
  exact (mem_turns.mp hi).symm.trans (mem_turns.mp hj)

private theorem turns_ne {n : ℕ} {w : Word Agent n} {x y : Fin n}
    (hij : i ≠ j) (hx : x ∈ turns w i) (hy : y ∈ turns w j) : x ≠ y := by
  intro h
  subst y
  exact disjoint_left.mp (disjoint_turns w hij) hx hy

/-- An observer with at most two goods can tolerate at most one extra target good. -/
private theorem count_gap (h : Universal edge w) (hij : edge i j)
    (hi : (turns w i).card ≤ 2) : (turns w j).card ≤ (turns w i).card + 1 := by
  by_contra! hgap
  obtain ⟨target, hsub, hcard⟩ := exists_subset_card_eq (show (turns w i).card + 1 ≤
    (turns w j).card by omega)
  let block := turns w i ∪ target
  have hblock : block.card ≤ 5 := by
    have := card_union_le (turns w i) target
    change (turns w i ∪ target).card ≤ 5
    omega
  have he := promoted_comparison h hij block
    (fun t ht _ _ _ => mem_union_left _ ht) hsub (by omega)
  have hlo : target.card * 9 ≤ value (promote block) target := by
    unfold value
    rw [← sum_const_nat (f := fun _ : Fin 13 => 9) (fun _ _ => rfl)]
    apply sum_le_sum
    intro t ht
    have hscore := promoted_score_bound (block := block) (show t ∈ block from mem_union_right _ ht)
    omega
  have hhi : value (promote block) (turns w i) ≤ (turns w i).card * 13 := by
    unfold value
    rw [← sum_const_nat (f := fun _ : Fin 13 => 13) (fun _ _ => rfl)]
    exact sum_le_sum fun t _ => score_le _ t
  omega

private theorem sorted_pair {α : Type*} [LinearOrder α] {s : Finset α} (h : s.card = 2) :
    ∃ a b, a < b ∧ s = {a, b} := by
  let f := s.orderEmbOfFin h
  refine ⟨f 0, f 1, f.strictMono (by decide), ?_⟩
  rw [← image_orderEmbOfFin_univ s h]
  change univ.image f = _
  have he : (univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [he]
  simp

private theorem sorted_triple {α : Type*} [LinearOrder α] {s : Finset α} (h : s.card = 3) :
    ∃ a b c, a < b ∧ b < c ∧ s = {a, b, c} := by
  let f := s.orderEmbOfFin h
  refine ⟨f 0, f 1, f 2, f.strictMono (by decide), f.strictMono (by decide), ?_⟩
  rw [← image_orderEmbOfFin_univ s h]
  change univ.image f = _
  have he : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [he]
  simp

/-- If the target picks twice before the observer's second turn, the remaining
own turns must contribute at least ten chronological points. -/
private theorem second_pick_value (h : Universal edge w) (hij : edge i j) (hne : i ≠ j)
    {a b x y : Fin 13} {tail : Finset (Fin 13)}
    (hown : turns w i = insert a tail) (hab : a < b) (htail : ∀ t ∈ tail, b ≤ t)
    (hx : x ∈ turns w j) (hy : y ∈ turns w j) (hxy : x < y) (hyb : y < b)
    (hj : (turns w j).card = 3) :
    10 ≤ ∑ t ∈ tail, (13 - t.val) := by
  have ha : a ∈ turns w i := by simp [hown]
  have hax := turns_ne hne ha hx
  have hay := turns_ne hne ha hy
  let block : Finset (Fin 13) := {a, x, y}
  have hblock : block.card = 3 := by
    simp [block, card_insert_of_notMem, hax, hay, hxy.ne]
  have hbefore : ∀ u ∈ block, u < b := by
    intro u hu
    simp only [block, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact hab
    · exact hxy.trans hyb
    · exact hyb
  have hs : ∀ t ∈ turns w i, ∀ u ∈ block, t < u → t ∈ block := by
    intro t ht u hu htu
    rw [hown, mem_insert] at ht
    rcases ht with rfl | ht
    · simp [block]
    · exact (not_lt_of_ge ((htail t ht).trans htu.le) (hbefore u hu)).elim
  have hsub : ({x, y} : Finset (Fin 13)) ⊆ turns w j :=
    insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩
  have hc : ({x, y} : Finset (Fin 13)).card < (turns w j).card := by
    simp [hj, hxy.ne]
  have he := promoted_comparison h hij block hs hsub hc
  have hnot : ∀ t ∈ tail, t ∉ block := by
    intro t ht hb
    exact (not_lt_of_ge (htail t ht)) (hbefore t hb)
  have hchron : ∀ t ∈ tail, score (promote block) t = 13 - t.val := by
    intro t ht
    exact unpromoted_score (hnot t ht) fun u hu => (hbefore u hu).trans_le (htail t ht)
  have hna : a ∉ tail := fun hmem => (not_lt_of_ge (htail a hmem)) hab
  have hv : value (promote block) (turns w i) =
      score (promote block) a + ∑ t ∈ tail, (13 - t.val) := by
    rw [value, hown, sum_insert hna]
    congr 1
    exact sum_congr rfl hchron
  have hsum : value (promote block) {x, y} =
      score (promote block) x + score (promote block) y := by
    rw [value, sum_insert (by simpa using hxy.ne), sum_singleton]
  rw [hv, hsum] at he
  have hlx := promoted_score_bound (block := block) (t := x) (by simp [block])
  have hly := promoted_score_bound (block := block) (t := y) (by simp [block])
  rw [hblock] at hlx hly
  have hdistinct := (score_injective (promote block)).ne hxy.ne
  have hcap := score_le (promote block) a
  omega

private theorem pair_second_bound (h : Universal edge w) (hij : edge i j) (hne : i ≠ j)
    {a b x y : Fin 13} (hown : turns w i = {a, b}) (hab : a < b)
    (hx : x ∈ turns w j) (hy : y ∈ turns w j) (hxy : x < y) (hyb : y < b)
    (hj : (turns w j).card = 3) : b.val ≤ 3 := by
  have hv := second_pick_value h hij hne (tail := {b}) hown hab (by simp)
    hx hy hxy hyb hj
  simp only [sum_singleton] at hv
  omega

private theorem triple_second_bound (h : Universal edge w) (hij : edge i j) (hne : i ≠ j)
    {a b c x y : Fin 13} (hown : turns w i = {a, b, c}) (hab : a < b) (hbc : b < c)
    (hx : x ∈ turns w j) (hy : y ∈ turns w j) (hxy : x < y) (hyb : y < b)
    (hj : (turns w j).card = 3) : b.val < 8 := by
  have ht : ∀ t ∈ ({b, c} : Finset (Fin 13)), b ≤ t := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact le_rfl
    · exact hbc.le
  have hv := second_pick_value h hij hne hown hab ht hx hy hxy hyb hj
  rw [sum_insert (by simpa using hbc.ne), sum_singleton] at hv
  have : b.val < c.val := hbc
  have := c.isLt
  omega

private def prefixCount (w : Word Agent 13) (i : Agent) : ℕ :=
  ((Iio (8 : Fin 13)).filter fun t => w t = i).card

private theorem prefix_two {a b : Fin 13} (ha : a ∈ turns w i) (hb : b ∈ turns w i)
    (hab : a < b) (h8 : b.val < 8) : 2 ≤ prefixCount w i := by
  have hs : ({a, b} : Finset (Fin 13)) ⊆ (Iio (8 : Fin 13)).filter fun t => w t = i := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    have hab' : a.val < b.val := hab
    rcases ht with hta | htb
    · subst t
      exact mem_filter.mpr ⟨mem_Iio.mpr (show a < (8 : Fin 13) from
        show a.val < 8 by omega), mem_turns.mp ha⟩
    · subst t
      exact mem_filter.mpr ⟨mem_Iio.mpr h8, mem_turns.mp hb⟩
  simpa [prefixCount, hab.ne] using card_le_card hs

/-- On an edge between triple owners, both second picks fall in the first eight turns. -/
private theorem triples_early (h : Universal edge w) (hij : edge i j) (hji : edge j i)
    (hne : i ≠ j) (hi : (turns w i).card = 3) (hj : (turns w j).card = 3) :
    2 ≤ prefixCount w i ∧ 2 ≤ prefixCount w j := by
  obtain ⟨a, b, c, hab, hbc, he⟩ := sorted_triple hi
  obtain ⟨x, y, z, hxy, hyz, he'⟩ := sorted_triple hj
  have ha : a ∈ turns w i := by simp [he]
  have hb : b ∈ turns w i := by simp [he]
  have hx : x ∈ turns w j := by simp [he']
  have hy : y ∈ turns w j := by simp [he']
  rcases lt_or_gt_of_ne (turns_ne hne hb hy) with hby | hyb
  · have h8 := triple_second_bound h hji hne.symm he' hxy hyz ha hb hab hby hi
    exact ⟨prefix_two ha hb hab (lt_trans hby h8), prefix_two hx hy hxy h8⟩
  · have h8 := triple_second_bound h hij hne he hab hbc hx hy hxy hyb hj
    exact ⟨prefix_two ha hb hab h8, prefix_two hx hy hxy (lt_trans hyb h8)⟩

/-- A pair owner adjacent to an early triple owner also picks twice by turn eight. -/
private theorem pair_next_to_early (h : Universal edge w) (hij : edge i j) (hne : i ≠ j)
    (hi : (turns w i).card = 2) (hj : (turns w j).card = 3)
    (hj8 : 2 ≤ prefixCount w j) : 2 ≤ prefixCount w i := by
  obtain ⟨a, b, hab, he⟩ := sorted_pair hi
  have ha : a ∈ turns w i := by simp [he]
  have hb : b ∈ turns w i := by simp [he]
  by_cases h8 : b.val < 8
  · exact prefix_two ha hb hab h8
  · obtain ⟨s, hsub, hcard⟩ := exists_subset_card_eq hj8
    obtain ⟨x, y, hxy, hset⟩ := sorted_pair hcard
    have hx := mem_filter.mp (hsub (show x ∈ s by simp [hset]))
    have hy := mem_filter.mp (hsub (show y ∈ s by simp [hset]))
    have hy8 : y < (8 : Fin 13) := mem_Iio.mp hy.1
    change y.val < 8 at hy8
    have hyb : y < b := show y.val < b.val by omega
    have h3 := pair_second_bound h hij hne he hab (mem_turns.mpr hx.2)
      (mem_turns.mpr hy.2) hxy hyb hj
    omega

/-- A triple owner picking entirely after turn eight cannot have an adjacent
pair owner picking entirely within those eight turns. -/
private theorem late_triple (h : Universal edge w) (hij : edge i j)
    (hi : (turns w i).card = 3) (hi8 : prefixCount w i = 0)
    (hj : (turns w j).card = 2) (hj8 : 2 ≤ prefixCount w j) : False := by
  obtain ⟨a, b, c, hab, hbc, he⟩ := sorted_triple hi
  have hlate : ∀ t ∈ turns w i, 8 ≤ t.val := by
    intro t ht
    by_contra! ht8
    have hm : t ∈ (Iio (8 : Fin 13)).filter fun t => w t = i :=
      mem_filter.mpr ⟨mem_Iio.mpr ht8, mem_turns.mp ht⟩
    have hpos := card_pos.mpr ⟨t, hm⟩
    exact (Nat.ne_of_gt hpos) hi8
  have ha8 := hlate a (by simp [he])
  have hb8 := hlate b (by simp [he])
  have hc8 := hlate c (by simp [he])
  obtain ⟨x, hx⟩ : ((Iio (8 : Fin 13)).filter fun t => w t = j).Nonempty :=
    card_pos.mp (by unfold prefixCount at hj8; omega)
  have hx8 : x < (8 : Fin 13) := mem_Iio.mp (mem_filter.mp hx).1
  change x.val < 8 at hx8
  let block : Finset (Fin 13) := {x}
  have hbefore : ∀ t ∈ turns w i, ∀ u ∈ block, u < t := by
    intro t ht u hu
    have ht8 := hlate t ht
    have : u = x := by simpa [block] using hu
    subst u
    exact show x.val < t.val by omega
  have hs : ∀ t ∈ turns w i, ∀ u ∈ block, t < u → t ∈ block := by
    intro t ht u hu htu
    exact (lt_asymm htu (hbefore t ht u hu)).elim
  have hsub : block ⊆ turns w j := singleton_subset_iff.mpr (mem_turns.mpr (mem_filter.mp hx).2)
  have hefx := promoted_comparison h hij block hs hsub (by simp [block, hj])
  have hscore : ∀ t ∈ turns w i, score (promote block) t = 13 - t.val := by
    intro t ht
    exact unpromoted_score (fun hm => (lt_irrefl t) (hbefore t ht t hm)) (hbefore t ht)
  have hown : value (promote block) (turns w i) =
      (13 - a.val) + ((13 - b.val) + (13 - c.val)) := by
    unfold value
    rw [sum_congr rfl hscore, he,
      sum_insert (by simp [hab.ne, (hab.trans hbc).ne]), sum_insert (by simpa using hbc.ne),
      sum_singleton]
  have hblock : block.card = 1 := card_singleton x
  have htarget := promoted_score_bound (block := block) (t := x) (mem_singleton_self x)
  rw [hblock] at htarget
  rw [hown, show value (promote block) block = score (promote block) x by simp [value, block]] at hefx
  have hab' : a.val < b.val := hab
  have hbc' : b.val < c.val := hbc
  have := c.isLt
  omega

end EdgeBounds

section Cycle

/-- Both orientations of the five-cycle, including the edge from four to zero. -/
private abbrev C5 := (SimpleGraph.cycleGraph 5).Adj

private theorem cycle_symm {i j : Fin 5} (h : C5 i j) : C5 j i :=
  SimpleGraph.Adj.symm h

private theorem cycle_ne {i j : Fin 5} (h : C5 i j) : i ≠ j :=
  SimpleGraph.Adj.ne h

private theorem cycle_edges (i : Fin 5) :
    C5 i (i + 1) ∧ C5 (i + 1) (i + 2) ∧ C5 (i + 4) (i + 3) ∧ C5 i (i + 4) := by
  fin_cases i <;> decide

private theorem sum_five (s : Fin 5 → ℕ) :
    (∑ i, s i) = s 0 + s 1 + s 2 + s 3 + s 4 := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  show s 0 + (s 1 + (s 2 + (s 3 + s 4))) = _
  omega

private theorem sum_around (s : Fin 5 → ℕ) (i : Fin 5) :
    (∑ j, s j) = s i + s (i + 1) + s (i + 2) + s (i + 3) + s (i + 4) := by
  calc
    (∑ j, s j) = ∑ j, s (i + j) := (Equiv.sum_comp (Equiv.addLeft i) s).symm
    _ = _ := by rw [sum_five, add_zero]

private theorem sum_turn_counts {Agent : Type*} [Fintype Agent] [DecidableEq Agent] {n : ℕ}
    (w : Word Agent n) (s : Finset (Fin n)) :
    (∑ i, (s.filter fun t => w t = i).card) = s.card := by
  simpa using sum_card_fiberwise_eq_card_filter s (univ : Finset Agent) w

private theorem sum_bundle_sizes (w : Word (Fin 5) 13) :
    (∑ i, (turns w i).card) = 13 := by
  simpa [turns] using sum_turn_counts w univ

private theorem sum_prefix_counts (w : Word (Fin 5) 13) :
    (∑ i, prefixCount w i) = 8 := by
  unfold prefixCount
  rw [sum_turn_counts, Fin.card_Iio]
  rfl

private theorem bundle_sizes (w : Word (Fin 5) 13) (h : Universal C5 w) :
    ∀ i, (turns w i).card = 2 ∨ (turns w i).card = 3 := by
  let size (i : Fin 5) := (turns w i).card
  have total (i : Fin 5) : size i + size (i + 1) + size (i + 2) +
      size (i + 3) + size (i + 4) = 13 :=
    (sum_around size i).symm.trans (sum_bundle_sizes w)
  have gap {i j : Fin 5} (hij : C5 i j) (hi : size i ≤ 2) : size j ≤ size i + 1 :=
    count_gap h hij hi
  have lower (i : Fin 5) : 2 ≤ size i := by
    by_contra! hi
    obtain ⟨e₁, e₂, e₃, e₄⟩ := cycle_edges i
    have h1 := gap e₁ (by omega)
    have h4 := gap e₄ (by omega)
    have h2 := gap e₂ (by omega)
    have h3 := gap e₃ (by omega)
    have ht := total i
    omega
  intro i
  change size i = 2 ∨ size i = 3
  have high : size i ≤ 3 := by
    by_contra! hi
    obtain ⟨e₁, _, _, e₄⟩ := cycle_edges i
    have h1 : 3 ≤ size (i + 1) := by
      by_contra! h1
      have := gap (cycle_symm e₁) (by omega)
      omega
    have h4 : 3 ≤ size (i + 4) := by
      by_contra! h4
      have := gap (cycle_symm e₄) (by omega)
      omega
    have h2 := lower (i + 2)
    have h3 := lower (i + 3)
    have ht := total i
    omega
  have lo := lower i
  omega

private def pairs (w : Word (Fin 5) 13) : Finset (Fin 5) :=
  univ.filter fun i => (turns w i).card = 2

private theorem mem_pairs {w : Word (Fin 5) 13} {i : Fin 5} :
    i ∈ pairs w ↔ (turns w i).card = 2 := by simp [pairs]

private theorem two_pairs (w : Word (Fin 5) 13) (h : Universal C5 w) :
    (pairs w).card = 2 := by
  have hcomplement (i : Fin 5) : (turns w i).card +
      (if (turns w i).card = 2 then 1 else 0) = 3 := by
    rcases bundle_sizes w h i with hi | hi <;> simp [hi]
  have ht : (∑ i, ((turns w i).card + (if (turns w i).card = 2 then 1 else 0))) = 15 := by
    simp [hcomplement]
  rw [sum_add_distrib, sum_bundle_sizes] at ht
  unfold pairs
  rw [Finset.card_filter]
  omega

/-- An edge of the triple owners forces each endpoint and each adjacent pair
owner to pick twice by turn eight. -/
private def forcedEarly (small : Finset (Fin 5)) (i : Fin 5) : Prop :=
  ∃ j k, C5 j k ∧ j ∉ small ∧ k ∉ small ∧
    (i = j ∨ i = k ∨ (i ∈ small ∧ (C5 i j ∨ C5 i k)))

private instance (small : Finset (Fin 5)) (i : Fin 5) : Decidable (forcedEarly small i) :=
  inferInstanceAs (Decidable (∃ j k, C5 j k ∧ j ∉ small ∧ k ∉ small ∧
    (i = j ∨ i = k ∨ (i ∈ small ∧ (C5 i j ∨ C5 i k)))))

/-- The adjacent-pair geometry forces every vertex early. In the
separated-pair geometry the only possible exception is a triple vertex next
to a pair. This finite split ranges over vertex pairs of the cycle. -/
private theorem pair_geometry (small : Finset (Fin 5)) (h : small.card = 2) :
    (∀ i, forcedEarly small i) ∨
      ∃ i j, i ∉ small ∧ j ∈ small ∧ C5 i j ∧ ∀ k, k ≠ i → forcedEarly small k := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h
  fin_cases a <;> fin_cases b
  all_goals first | exact (hab rfl).elim | decide

private theorem forced_early_of_universal {w : Word (Fin 5) 13} {i : Fin 5}
    (h : Universal C5 w) (hf : forcedEarly (pairs w) i) :
    2 ≤ prefixCount w i := by
  have triple {j : Fin 5} (hj : j ∉ pairs w) : (turns w j).card = 3 :=
    (bundle_sizes w h j).resolve_left fun he => hj (mem_pairs.mpr he)
  obtain ⟨j, k, ejk, hj, hk, hp⟩ := hf
  obtain ⟨hj8, hk8⟩ := triples_early h ejk (cycle_symm ejk) (cycle_ne ejk) (triple hj) (triple hk)
  rcases hp with rfl | rfl | ⟨hi, eij | eik⟩
  · exact hj8
  · exact hk8
  · exact pair_next_to_early h eij (cycle_ne eij) (mem_pairs.mp hi) (triple hj) hj8
  · exact pair_next_to_early h eik (cycle_ne eik) (mem_pairs.mp hi) (triple hk) hk8

/-- The second question of Problem 7.4 asks for a fixed universal thirteen-turn
word on the five-cycle. -/
def claim : Prop :=
  ∃ w : Fin 13 → Fin 5, ∀ p : Fin 5 → Equiv.Perm (Fin 13),
    ∃ pick : Equiv.Perm (Fin 13), Sincere w p pick ∧ EFX C5 w p pick

/-- The negative answer to the second question of Problem 7.4:
no fixed thirteen-turn word guarantees EFX on the five-cycle for every
positive Borda profile. -/
theorem result : ¬ claim := by
  rintro ⟨w, h⟩
  have htotal := sum_prefix_counts w
  rcases pair_geometry (pairs w) (two_pairs w h) with hall | ⟨i, j, hi, hj, hij, hrest⟩
  · have hearly : ∀ i, 2 ≤ prefixCount w i := fun i => forced_early_of_universal h (hall i)
    have hsum : (∑ _ : Fin 5, 2) ≤ ∑ i, prefixCount w i :=
      sum_le_sum fun i _ => hearly i
    simp [htotal] at hsum
  · have hothers : ∀ k ≠ i, 2 ≤ prefixCount w k :=
      fun k hk => forced_early_of_universal h (hrest k hk)
    have hsum : (∑ _ ∈ (univ : Finset (Fin 5)).erase i, 2) ≤
        ∑ k ∈ (univ : Finset (Fin 5)).erase i, prefixCount w k :=
      sum_le_sum fun k hk => hothers k (mem_erase.mp hk).1
    have herase : ((univ : Finset (Fin 5)).erase i).card = 4 := by
      rw [card_erase_of_mem (mem_univ i)]
      decide
    simp only [sum_const, herase, Nat.nsmul_eq_mul] at hsum
    have hs := add_sum_erase (univ : Finset (Fin 5)) (prefixCount w) (mem_univ i)
    rw [htotal] at hs
    have hi8 : prefixCount w i = 0 := by omega
    have hi3 := (bundle_sizes w h i).resolve_left fun he => hi (mem_pairs.mpr he)
    exact late_triple h hij hi3 hi8 (mem_pairs.mp hj) (hothers j (cycle_ne hij).symm)

end Cycle

end D5.S3.Combinatorics.FairDivision.AnholcerC5Refutation
