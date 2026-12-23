/- GID: D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationOrder
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationOrder
   mirror-E: none(waiver:symbolic-permutation-query-bounds)
   anchors: []
   utility: none
   digest: Exact adaptive and fixed-address query bounds for a demonstrated order of permutation composition. -/

import D5.S3.ConceptDynamics.Coding.DecisionTrees.PermutationQueryOrder
import D5.S3.ConceptDynamics.Experiment.PassiveAdaptiveTranscriptUpperBound
import D5.S3.ConceptDynamics.Restoration.TargetRecoveryCriterion
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Exact adaptive and fixed-address bounds for a demonstrated order of composition. -/

set_option autoImplicit false

namespace D5.S3.ConceptDynamics.Coding.DecisionTrees.DemonstratedPermutationOrder

open D5.S3.ConceptDynamics.Coding.DecisionTrees.PermutationQueryOrder
open D5.S3.ConceptDynamics.Experiment.PassiveAdaptiveTranscriptUpperBound
open D5.S3.ConceptDynamics.Restoration.TargetRecoveryCriterion

variable {I : Type*}

/-- A passive protocol that reads one entry from either permutation at a time. -/
abbrev Protocol (I : Type*) := PassiveProtocol (Key I) fun _ => I

/-- The four composition endpoints must differ, and the demonstration answer
must be the endpoint of one of the two orders. -/
def Admissible (d e x : I) (p : Input I) : Prop :=
  target d p ≠ target x p ∧ target d p ≠ target d p.swap ∧ target d p ≠ target x p.swap ∧
  target x p ≠ target d p.swap ∧ target x p ≠ target x p.swap ∧ target d p.swap ≠ target x p.swap ∧
  (e = target d p ∨ e = target d p.swap)

/-- The target is the query endpoint in the order selected by the demonstration. -/
def selected [DecidableEq I] (d e x : I) (p : Input I) : I :=
  if e = target d p then target x p else target x p.swap

/-- The legal inputs for a fixed public demonstration and query. -/
abbrev World (d e x : I) := {p : Input I // Admissible d e x p}

/-- Transcript of a tree on a legal pair, using the existing single-entry readout. -/
def observe {d e x : I} (tree : Protocol I) (p : World d e x) : List (Σ _ : Key I, I) :=
  runPassiveProtocol (Response := fun _ => I) (fun k (w : Input I) => answer w k) tree p.val

/-- The table of answers at the fixed addresses, with their keys as indices. -/
def fixedRead {d e x : I} (keys : Finset (Key I)) (p : World d e x) : keys → I :=
  fun k => answer p.val k.val

/-- First compute the forward demonstration and then execute the selected order. -/
private def four [DecidableEq I] (d e x : I) : Protocol I :=
  .query (false, d) fun i => .query (true, i) fun j =>
    .query (e != j, x) fun u => .query (e == j, u) fun _ => .stop

/-- The adaptive four-query protocol attains the bound on every legal input. -/
theorem adaptive_upper [DecidableEq I] (d e x : I) :
    ∃ (tree : Protocol I) (decode : List (Σ _ : Key I, I) → I),
      (fun w : World d e x => selected d e x w.val) = decode ∘ observe tree ∧
      ∀ w : World d e x, (observe tree w).length = 4 := by
  refine ⟨four d e x, fun l => (l.getLast?.map Sigma.snd).getD x, ?_, ?_⟩
  · funext w
    by_cases h : e = w.val.2 (w.val.1 d) <;>
      simp [observe, four, runPassiveProtocol, selected, target, answer, h]
  · intro w
    by_cases h : e = w.val.2 (w.val.1 d) <;>
      simp [observe, four, runPassiveProtocol, answer, h]

private theorem same_of_agree {d e x : I} (tree : Protocol I) (w z : World d e x)
    (h : ∀ entry ∈ observe tree w, answer w.val entry.1 = answer z.val entry.1) :
    observe tree w = observe tree z := by
  induction tree with
  | stop => rfl
  | query k next ih =>
    have hk : answer w.val k = answer z.val k := h ⟨k, answer w.val k⟩ (by simp [observe, runPassiveProtocol])
    have ht := ih (answer w.val k) (fun a ha => h a (by
      simp only [observe, runPassiveProtocol, List.mem_cons]
      exact Or.inr ha))
    simp only [observe, runPassiveProtocol]
    rw [← hk]
    exact congrArg (List.cons ⟨k, answer w.val k⟩) ht

private theorem fresh [Fintype I] {s : Finset I} (h : s.card < Fintype.card I) :
    ∃ a : I, a ∉ s := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := s) (t := Finset.univ) (by simpa using h)
  exact ⟨a, ha⟩

variable [Fintype I] [DecidableEq I]

private theorem adaptive_witnesses_distinct (n : 6 ≤ Fintype.card I) (d e x : I)
    (hde : d ≠ e) (hdx : d ≠ x) (hex : e ≠ x) :
    ∃ (w : World d e x) (v : Fin 4 → World d e x) (tag : Key I → Fin 4),
      (∀ j, selected d e x w.val ≠ selected d e x (v j).val) ∧
      ∀ j k, tag k ≠ j → answer w.val k = answer (v j).val k := by
  obtain ⟨m, hm⟩ := fresh (s := ({d, e, x} : Finset I)) (lt_of_le_of_lt Finset.card_le_three (by omega))
  obtain ⟨r, hr⟩ := fresh (s := ({d, e, x, m} : Finset I)) (lt_of_le_of_lt Finset.card_le_four (by omega))
  obtain ⟨s, hs⟩ := fresh (s := ({d, e, x, m, r} : Finset I)) (lt_of_le_of_lt Finset.card_le_five (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm hr hs
  obtain ⟨hmd, hme, hmx⟩ := hm
  obtain ⟨hrd, hre, hrx, hrm⟩ := hr
  obtain ⟨hsd, hse, hsx, hsm, hsr⟩ := hs
  let A := (Equiv.swap d e).trans (Equiv.swap x r)
  let B := (Equiv.swap e m).trans (Equiv.swap r s)
  let A₀ := (Equiv.swap d m).trans A
  let B₀ := (Equiv.swap d m).trans (Equiv.swap r s)
  let A₁ := (Equiv.swap x s).trans A
  let B₁ := (Equiv.swap x s).trans B
  let edit : Fin 4 → Input I := fun j =>
    if j = 0 then (A₀, B) else if j = 1 then (A, B₀) else if j = 2 then (A₁, B) else (A, B₁)
  let T₀ : Finset I := {d, e, m}
  let tag : Key I → Fin 4 := fun k =>
    if k.2 ∈ T₀ then (if k.1 then 1 else 0) else if k.1 then 3 else 2
  have hvalid : Admissible d e x (A, B) := by
    dsimp [Admissible, target, A, B]
    grind
  have hvalid' (j : Fin 4) : Admissible d e x (edit j) := by
    fin_cases j <;>
      norm_num [edit, Admissible, target, A, B, A₀, B₀, A₁, B₁, Equiv.trans_apply] <;>
      grind
  refine ⟨⟨(A, B), hvalid⟩, fun j => ⟨edit j, hvalid' j⟩, tag, ?_, ?_⟩
  · intro j
    fin_cases j <;>
      norm_num [edit, selected, target, A, B, A₀, B₀, A₁, B₁, Equiv.trans_apply] <;>
      grind
  · intro j k hk
    rcases k with ⟨b, k⟩
    have hs₀ : k ∈ T₀ ↔ k = d ∨ k = e ∨ k = m := by simp [T₀]
    by_cases hmem : k ∈ T₀
    all_goals
      fin_cases j <;> cases b <;>
        norm_num [tag, hmem] at hk <;>
        norm_num [edit, answer, Equiv.trans_apply, A₀, B₀, A₁, B₁]
    all_goals
      rw [hs₀] at hmem
      grind

-- If the demonstration answer coincides with an input, a different six-point
-- pattern supplies four disjoint blocks on which the answer is sensitive.
private theorem adaptive_witnesses_overlap (n : 6 ≤ Fintype.card I) (d e x : I)
    (hdx : d ≠ x) (he : e = d ∨ e = x) :
    ∃ (w : World d e x) (v : Fin 4 → World d e x) (tag : Key I → Fin 4),
      (∀ j, selected d e x w.val ≠ selected d e x (v j).val) ∧
      ∀ j k, tag k ≠ j → answer w.val k = answer (v j).val k := by
  obtain ⟨m, hm⟩ := fresh (s := ({d, x} : Finset I))
    (lt_of_le_of_lt Finset.card_le_two (by omega))
  obtain ⟨r, hr⟩ := fresh (s := ({d, x, m} : Finset I))
    (lt_of_le_of_lt Finset.card_le_three (by omega))
  obtain ⟨s, hs⟩ := fresh (s := ({d, x, m, r} : Finset I))
    (lt_of_le_of_lt Finset.card_le_four (by omega))
  obtain ⟨t, ht⟩ := fresh (s := ({d, x, m, r, s} : Finset I))
    (lt_of_le_of_lt Finset.card_le_five (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm hr hs ht
  obtain ⟨hmd, hmx⟩ := hm
  obtain ⟨hrd, hrx, hrm⟩ := hr
  obtain ⟨hsd, hsx, hsm, hsr⟩ := hs
  obtain ⟨htd, htx, htm, htr, hts⟩ := ht
  let changeAnswer : Equiv.Perm I := if e = d then Equiv.swap d x else Equiv.refl I
  let A := (((Equiv.swap d m).trans (Equiv.swap t s)).trans (Equiv.swap x t)).trans changeAnswer
  let B := (((Equiv.swap d r).trans (Equiv.swap t m)).trans (Equiv.swap x t)).trans changeAnswer
  let A₀ := ((Equiv.swap r s).trans (Equiv.swap d r)).trans A
  let B₀ := ((Equiv.swap s m).trans (Equiv.swap d s)).trans B
  let A₁ := (Equiv.swap x t).trans A
  let B₁ := (Equiv.swap t r).trans B
  let edit : Fin 4 → Input I := fun j =>
    if j = 0 then (A₀, B) else if j = 1 then (A, B₀) else if j = 2 then (A₁, B) else (A, B₁)
  let tag : Key I → Fin 4 := fun k =>
    if k.1 then (if k.2 ∈ ({d, m, s} : Finset I) then 1 else 3)
    else if k.2 ∈ ({d, r, s} : Finset I) then 0 else 2
  have hvalid : Admissible d e x (A, B) := by
    rcases he with rfl | rfl <;>
      simp [Admissible, target, A, B, changeAnswer, Equiv.trans_apply] <;> grind
  have hvalid' (j : Fin 4) : Admissible d e x (edit j) := by
    fin_cases j <;> rcases he with rfl | rfl <;>
      norm_num [edit, Admissible, target, A, B, A₀, B₀, A₁, B₁,
        changeAnswer, Equiv.trans_apply, hdx] <;> grind
  refine ⟨⟨(A, B), hvalid⟩, fun j => ⟨edit j, hvalid' j⟩, tag, ?_, ?_⟩
  · intro j
    fin_cases j <;> rcases he with rfl | rfl <;>
      norm_num [edit, selected, target, A, B, A₀, B₀, A₁, B₁,
        changeAnswer, Equiv.trans_apply, hdx] <;> grind
  · intro j k hk
    rcases k with ⟨b, k⟩
    by_cases ha : k ∈ ({d, r, s} : Finset I)
    all_goals
      by_cases hb : k ∈ ({d, m, s} : Finset I)
    all_goals
      fin_cases j <;> cases b <;>
        norm_num [tag, ha, hb] at hk <;>
        norm_num [edit, answer, Equiv.trans_apply, A₀, B₀, A₁, B₁]
    all_goals
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      grind

private theorem adaptive_witnesses (n : 6 ≤ Fintype.card I) (d e x : I) (hdx : d ≠ x) :
    ∃ (w : World d e x) (v : Fin 4 → World d e x) (tag : Key I → Fin 4),
      (∀ j, selected d e x w.val ≠ selected d e x (v j).val) ∧
      ∀ j k, tag k ≠ j → answer w.val k = answer (v j).val k := by
  by_cases he : e = d ∨ e = x
  · exact adaptive_witnesses_overlap n d e x hdx he
  · exact adaptive_witnesses_distinct n d e x (fun h => he (Or.inl h.symm)) hdx
      (fun h => he (Or.inr h))

/-- Every correct adaptive protocol has a legal execution of length at least four. -/
private theorem adaptive_lower (n : 6 ≤ Fintype.card I) (d e x : I)
    (hdx : d ≠ x)
    (tree : Protocol I)
    (h : ∃ decode, (fun w : World d e x => selected d e x w.val) = decode ∘ observe tree) :
    ∃ w : World d e x, 4 ≤ (observe tree w).length := by
  obtain ⟨w, v, tag, hchange, hkeep⟩ := adaptive_witnesses n d e x hdx
  let _ : Nonempty (World d e x) := ⟨w⟩
  have sound := (target_recovery_criterion (observe tree)
    (fun w : World d e x => selected d e x w.val)).1.mp h
  let tags := (observe tree w).map fun a => tag a.1
  have cover : Finset.univ ⊆ tags.toFinset := by
    intro j _
    apply List.mem_toFinset.mpr
    by_contra hj
    apply hchange j
    apply sound
    apply same_of_agree
    intro entry hentry
    apply hkeep
    intro he
    exact hj (List.mem_map.mpr ⟨entry, hentry, he⟩)
  refine ⟨w, ?_⟩
  simpa [tags] using (Finset.card_le_card cover).trans (List.toFinset_card_le tags)

/-- A deterministic adaptive protocol with uniform query budget `budget` exists
exactly when the demonstration and query inputs coincide or that budget is at least four. -/
theorem adaptive_budget_iff (n : 6 ≤ Fintype.card I) (d e x : I)
    (budget : ℕ) :
    (∃ (tree : Protocol I) (decode : List (Σ _ : Key I, I) → I),
      (fun w : World d e x => selected d e x w.val) = decode ∘ observe tree ∧
      ∀ w : World d e x, (observe tree w).length ≤ budget) ↔ d = x ∨ 4 ≤ budget := by
  constructor
  · rintro ⟨tree, decode, hdecode, hbudget⟩
    by_cases hdx : d = x
    · exact Or.inl hdx
    · obtain ⟨w, hw⟩ := adaptive_lower n d e x hdx tree ⟨decode, hdecode⟩
      exact Or.inr (hw.trans (hbudget w))
  · rintro (hdx | h)
    · refine ⟨.stop, fun _ => x, ?_, ?_⟩
      · funext w
        exact False.elim (w.property.1 (congrArg (fun a => target a w.val) hdx))
      · intro w
        exact False.elim (w.property.1 (congrArg (fun a => target a w.val) hdx))
    · obtain ⟨tree, decode, hdecode, hlength⟩ := adaptive_upper d e x
      exact ⟨tree, decode, hdecode, fun w => hlength w ▸ h⟩

private theorem perm_avoids_with_prescribed {J : Type*} [Fintype J]
    (f g : J ↪ I) (D F : Finset I)
    (hf : ∀ j, f j ∉ D) (hg : ∀ j, g j ∈ F)
    (hcard : D.card ≤ Fᶜ.card) :
    ∃ p : Equiv.Perm I, (∀ j, p (f j) = g j) ∧ ∀ x ∈ D, p x ∉ F := by
  obtain ⟨h⟩ : Nonempty (D ↪ ↥Fᶜ) := Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe] using hcard)
  let u : J ⊕ D → I := Sum.elim f Subtype.val
  let v : J ⊕ D → I := Sum.elim g fun x => (h x).val
  have hu : Function.Injective u := by
    intro a b hab
    cases a <;> cases b <;> dsimp [u] at hab
    · exact congrArg Sum.inl (f.injective hab)
    · exact False.elim (hf _ (hab ▸ Subtype.property _))
    · exact False.elim (hf _ (hab ▸ Subtype.property _))
    · exact congrArg Sum.inr (Subtype.ext hab)
  have hv : Function.Injective v := by
    intro a b hab
    cases a <;> cases b <;> dsimp [v] at hab
    · exact congrArg Sum.inl (g.injective hab)
    · exact False.elim ((Finset.mem_compl.mp (h _).property) (hab ▸ hg _))
    · exact False.elim ((Finset.mem_compl.mp (h _).property) (hab.symm ▸ hg _))
    · exact congrArg Sum.inr (h.injective (Subtype.ext hab))
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair u v hu hv
  refine ⟨p, fun j => hp (Sum.inl j), ?_⟩
  intro x hx
  have e := hp (Sum.inr ⟨x, hx⟩)
  change p x = (h ⟨x, hx⟩).val at e
  rw [e]
  exact Finset.mem_compl.mp (h ⟨x, hx⟩).property

omit [Fintype I] in
private theorem swap_pair_card (d x i j : I) (hdx : d ≠ x) :
    ({d, x, Equiv.swap i j d, Equiv.swap i j x} : Finset I).card ≤ 3 := by
  let τ := Equiv.swap i j
  change ({d, x, τ d, τ x} : Finset I).card ≤ 3
  by_cases hd : τ d = d
  · rw [hd]
    exact (Finset.card_le_card (show ({d, x, d, τ x}: Finset I) ⊆ {d, x, τ x} by intro a ha; simp at ha ⊢; grind)).trans
      Finset.card_le_three
  by_cases hx : τ x = x
  · rw [hx]
    exact (Finset.card_le_card (show ({d, x, τ d, x}: Finset I) ⊆ {d, x, τ d} by intro a ha; simp at ha ⊢; grind)).trans
      Finset.card_le_three
  have hd' : d = i ∨ d = j := by
    by_contra! h
    exact hd (Equiv.swap_apply_of_ne_of_ne h.1 h.2)
  have hx' : x = i ∨ x = j := by
    by_contra! h
    exact hx (Equiv.swap_apply_of_ne_of_ne h.1 h.2)
  have he : τ d = x ∧ τ x = d := by
    dsimp [τ]
    grind
  rw [he.1, he.2]
  exact (Finset.card_le_card (show ({d, x, x, d}: Finset I) ⊆ {d, x} by intro a ha; simp at ha ⊢; grind)).trans
    (Finset.card_le_two.trans (by decide))

private theorem omitted_first_table (n : 8 ≤ Fintype.card I) (d e x i j : I)
    (hdx : d ≠ x) (hij : i ≠ j) :
    ∃ (w z : World d e x), selected d e x w.val ≠ selected d e x z.val ∧
      ∀ k : Key I, (k.1 = true ∨ (k.2 ≠ i ∧ k.2 ≠ j)) →
        answer w.val k = answer z.val k := by
  obtain ⟨k, hk⟩ := fresh (s := ({d, x, i, j} : Finset I))
    (lt_of_le_of_lt Finset.card_le_four (by omega))
  let U : Finset I := {d, x, i, j}
  let F : Finset I := {d, x, e}
  have hc : U.card ≤ Fᶜ.card := by
    rw [Finset.card_compl]
    have hU : U.card ≤ 4 := Finset.card_le_four
    have hF : F.card ≤ 3 := Finset.card_le_three
    omega
  let u : Unit ↪ I := ⟨fun _ => k, fun a b _ => Subsingleton.elim a b⟩
  let v : Unit ↪ I := ⟨fun _ => e, fun a b _ => Subsingleton.elim a b⟩
  obtain ⟨A, hAe, hA⟩ := perm_avoids_with_prescribed u v U F
    (fun _ => hk) (by intro _; change e ∈ F; simp [F]) hc
  have he : A k = e := hAe ()
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  obtain ⟨hkd, hkx, hki, hkj⟩ := hk
  let τ := Equiv.swap i j
  let A' := τ.trans A
  have hin (a : I) (ha : a = d ∨ a = x) : τ a ∈ U := by
    dsimp [τ, U]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    grind
  let D : Finset I := ({d, x, τ d, τ x} : Finset I).image A
  have hD : ∀ a ∈ D, a ≠ d ∧ a ≠ x := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    have hbu : b ∈ U := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · simp [U]
      · simp [U]
      · exact hin d (Or.inl rfl)
      · exact hin x (Or.inr rfl)
    have h := hA b hbu
    simp only [F, Finset.mem_insert, Finset.mem_singleton, not_or] at h
    exact ⟨h.1, h.2.1⟩
  let M : Finset I := {k, i, e, A i, A j}
  have hc' : D.card ≤ Mᶜ.card := by
    rw [Finset.card_compl]
    have hD' : D.card ≤ 3 := Finset.card_image_le.trans (swap_pair_card d x i j hdx)
    have hM : M.card ≤ 5 := Finset.card_le_five
    omega
  let u' : Bool ↪ I := ⟨fun b => if b then x else d, by
    intro a b hab; cases a <;> cases b <;> simp_all⟩
  let v' : Bool ↪ I := ⟨fun b => if b then i else k, by
    intro a b hab; cases a <;> cases b <;> simp_all⟩
  obtain ⟨B, hB, havoids⟩ := perm_avoids_with_prescribed u' v' D M
    (by
      intro b
      cases b
      · exact fun h => (hD d h).1 rfl
      · exact fun h => (hD x h).2 rfl)
    (by
      intro b
      cases b
      · change k ∈ M; simp [M]
      · change i ∈ M; simp [M]) hc'
  have hBd : B d = k := hB false
  have hBx : B x = i := hB true
  have hq : τ k = k := Equiv.swap_apply_of_ne_of_ne hki hkj
  have hti : τ i = j := Equiv.swap_apply_left i j
  have hqi : A i ≠ A j := fun h => hij (A.injective h)
  have hAie : A i ≠ e := fun h => hki (A.injective (he.trans h.symm))
  have hAje : A j ≠ e := fun h => hkj (A.injective (he.trans h.symm))
  have hP (a : I) (ha : a = d ∨ a = x) :
      B (A a) ≠ e ∧ B (A a) ≠ A i ∧ B (A a) ≠ A j := by
    have h := havoids (A a) (Finset.mem_image.mpr ⟨a, by rcases ha with rfl | rfl <;> simp, rfl⟩)
    simp only [M, Finset.mem_insert, Finset.mem_singleton, not_or] at h
    exact h.2.2
  have hP' (a : I) (ha : a = d ∨ a = x) :
      B (A' a) ≠ e ∧ B (A' a) ≠ A i ∧ B (A' a) ≠ A j := by
    have h := havoids (A (τ a)) (Finset.mem_image.mpr ⟨τ a, by rcases ha with rfl | rfl <;> simp, rfl⟩)
    simp only [M, Finset.mem_insert, Finset.mem_singleton, not_or] at h
    exact h.2.2
  have hPd := hP d (Or.inl rfl)
  have hPx := hP x (Or.inr rfl)
  have hPd' := hP' d (Or.inl rfl)
  have hPx' := hP' x (Or.inr rfl)
  have hQd : A (B d) = e := hBd ▸ he
  have hQx : A (B x) = A i := congrArg A hBx
  have hQd' : A' (B d) = e := by rw [hBd]; change A (τ k) = e; rw [hq, he]
  have hQx' : A' (B x) = A j := by rw [hBx]; change A (τ i) = A j; rw [hti]
  have hpne : B (A d) ≠ B (A x) := fun h => hdx (A.injective (B.injective h))
  have hpne' : B (A' d) ≠ B (A' x) := fun h => hdx (A'.injective (B.injective h))
  have hv : Admissible d e x (A, B) := by
    dsimp [Admissible, target]
    grind
  have hv' : Admissible d e x (A', B) := by
    dsimp [Admissible, target]
    grind
  refine ⟨⟨(A, B), hv⟩, ⟨(A', B), hv'⟩, ?_, ?_⟩
  · change selected d e x (A, B) ≠ selected d e x (A', B)
    unfold selected target
    dsimp only [Prod.fst, Prod.snd, Prod.swap]
    rw [ite_eq_right (Ne.symm hPd.1), ite_eq_right (Ne.symm hPd'.1), hQx, hQx']
    exact hqi
  · rintro ⟨b, a⟩ ha
    cases b
    · simp only [Bool.false_eq_true, false_or] at ha
      have hf : τ a = a := Equiv.swap_apply_of_ne_of_ne ha.1 ha.2
      change A a = A (τ a)
      rw [hf]
    · rfl

private theorem omitted_table (n : 8 ≤ Fintype.card I) (d e x i j : I)
    (hdx : d ≠ x) (hij : i ≠ j) (b : Bool) :
    ∃ (w z : World d e x), selected d e x w.val ≠ selected d e x z.val ∧
      ∀ k : Key I, (k.1 ≠ b ∨ (k.2 ≠ i ∧ k.2 ≠ j)) →
        answer w.val k = answer z.val k := by
  obtain ⟨w, z, hchange, hkeep⟩ := omitted_first_table n d e x i j hdx hij
  cases b
  · refine ⟨w, z, hchange, ?_⟩
    intro k hk
    exact hkeep k (by simpa using hk)
  · have valid (w : World d e x) : Admissible d e x w.val.swap := by
      have h := w.property
      simp only [Admissible, Prod.swap_swap] at h ⊢
      grind
    have invariant (w : World d e x) : selected d e x w.val.swap = selected d e x w.val := by
      have h := w.property
      simp only [Admissible] at h
      simp only [selected, Prod.swap_swap]
      split <;> split <;> grind
    refine ⟨⟨w.val.swap, valid w⟩, ⟨z.val.swap, valid z⟩, ?_, ?_⟩
    · simpa only [invariant] using hchange
    · rintro ⟨b, k⟩ hk
      cases b
      · exact hkeep (true, k) (Or.inl rfl)
      · apply hkeep (false, k)
        exact Or.inr (by simpa using hk)

omit [Fintype I] in
private theorem perm_eq_of_agree_except (p q : Equiv.Perm I) (x : I)
    (h : ∀ i, i ≠ x → p i = q i) : p x = q x := by
  obtain ⟨y, hy⟩ := q.surjective (p x)
  by_cases hxy : y = x
  · simpa [hxy] using hy.symm
  · have hp := h y hxy
    exact False.elim (hxy (p.injective (hp.trans hy)))

/-- A fixed-address protocol succeeds on the entire promise class exactly when
the promise is empty because `d = x`, or at most one entry per table is unread. -/
theorem fixed_recoverable_iff (n : 8 ≤ Fintype.card I) (d e x : I)
    (keys : Finset (Key I)) :
    (∃ decode, (fun w : World d e x => selected d e x w.val) = decode ∘ fixedRead keys) ↔
      d = x ∨ ∀ (b : Bool) (i j : I), (b, i) ∉ keys → (b, j) ∉ keys → i = j := by
  by_cases hdx : d = x
  · refine iff_of_true ⟨fun _ => x, ?_⟩ (Or.inl hdx)
    funext w
    exact False.elim (w.property.1 (congrArg (fun a => target a w.val) hdx))
  rw [or_iff_right hdx]
  obtain ⟨w, _, _, _⟩ := omitted_first_table n d e x d x hdx hdx
  let _ : Nonempty (World d e x) := ⟨w⟩
  refine (target_recovery_criterion (fixedRead keys) (fun w : World d e x => selected d e x w.val)).1.trans ?_
  constructor
  · intro recover b i j hi hj
    by_contra hij
    obtain ⟨w, z, hchange, hkeep⟩ := omitted_table n d e x i j hdx hij b
    apply hchange (recover ?_)
    funext k
    apply hkeep k.val
    rcases k with ⟨⟨c, a⟩, ha⟩
    by_cases hcb : c = b
    · subst c
      exact Or.inr ⟨fun h => hi (h ▸ ha), fun h => hj (h ▸ ha)⟩
    · exact Or.inl hcb
  · intro h w z hread
    have hentry (b : Bool) (i : I) (hi : (b, i) ∈ keys) :
        answer w.val (b, i) = answer z.val (b, i) := congrFun hread ⟨(b, i), hi⟩
    have hleft : w.val.1 = z.val.1 := by
      ext i
      by_cases hi : (false, i) ∈ keys
      · exact hentry false i hi
      · apply perm_eq_of_agree_except _ _ i
        intro j hji
        by_contra hj
        exact hji (h false j i (fun hj' => hj (hentry false j hj')) hi)
    have hright : w.val.2 = z.val.2 := by
      ext i
      by_cases hi : (true, i) ∈ keys
      · exact hentry true i hi
      · apply perm_eq_of_agree_except _ _ i
        intro j hji
        by_contra hj
        exact hji (h true j i (fun hj' => hj (hentry true j hj')) hi)
    exact congrArg (selected d e x) (Prod.ext hleft hright)

/-- Any correct fixed set of addresses has size at least twice the number of
entries in a table minus two. -/
private theorem fixed_lower (n : 8 ≤ Fintype.card I) (d e x : I) (hdx : d ≠ x)
    (keys : Finset (Key I))
    (h : ∃ decode, (fun w : World d e x => selected d e x w.val) = decode ∘ fixedRead keys) :
    2 * (Fintype.card I - 1) ≤ keys.card := by
  have missed := ((fixed_recoverable_iff n d e x keys).mp h).resolve_left hdx
  have bound : keysᶜ.card ≤ (Finset.univ : Finset Bool).card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro a _; exact Finset.mem_univ _
    · rintro ⟨b, i⟩ hi ⟨c, j⟩ hj hbc
      change b = c at hbc
      subst c
      exact Prod.ext rfl (missed b i j (Finset.mem_compl.mp hi) (Finset.mem_compl.mp hj))
  have hsum := Finset.card_compl_add_card keys
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_bool] at bound hsum
  omega

/-- Omitting one specified address in each table attains the fixed-address bound. -/
private theorem fixed_upper (n : 8 ≤ Fintype.card I) (d e x omitKey : I) :
    ∃ keys : Finset (Key I), keys.card = 2 * (Fintype.card I - 1) ∧
      ∃ decode, (fun w : World d e x => selected d e x w.val) = decode ∘ fixedRead keys := by
  let omitted : Finset (Key I) := {(false, omitKey), (true, omitKey)}
  refine ⟨omittedᶜ, ?_, ?_⟩
  · rw [Finset.card_compl]
    have h : omitted.card = 2 := Finset.card_pair (by intro h; cases congrArg Prod.fst h)
    simp only [Fintype.card_prod, Fintype.card_bool, h]
    omega
  · apply (fixed_recoverable_iff n d e x _).mpr
    apply Or.inr
    intro b i j hi hj
    simp only [Finset.mem_compl, not_not, omitted, Finset.mem_insert, Finset.mem_singleton] at hi hj
    grind

/-- A fixed set of addresses with budget `budget` suffices exactly when the
demonstration and query inputs coincide or the budget is at least twice the table size minus two. -/
theorem fixed_budget_iff (n : 8 ≤ Fintype.card I) (d e x : I)
    (budget : ℕ) :
    (∃ (keys : Finset (Key I)) (decode : (keys → I) → I), keys.card ≤ budget ∧
      (fun w : World d e x => selected d e x w.val) = decode ∘ fixedRead keys) ↔
      d = x ∨ 2 * (Fintype.card I - 1) ≤ budget := by
  constructor
  · rintro ⟨keys, decode, hbudget, hdecode⟩
    by_cases hdx : d = x
    · exact Or.inl hdx
    · exact Or.inr ((fixed_lower n d e x hdx keys ⟨decode, hdecode⟩).trans hbudget)
  · rintro (hdx | h)
    · refine ⟨∅, fun _ => x, Nat.zero_le _, ?_⟩
      funext w
      exact False.elim (w.property.1 (congrArg (fun a => target a w.val) hdx))
    · obtain ⟨keys, hcard, decode, hdecode⟩ := fixed_upper n d e x x
      exact ⟨keys, decode, hcard.symm ▸ h, hdecode⟩

end D5.S3.ConceptDynamics.Coding.DecisionTrees.DemonstratedPermutationOrder
