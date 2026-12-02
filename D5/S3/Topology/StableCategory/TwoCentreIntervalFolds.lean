/- GID: D5/S3/Topology/StableCategory/TwoCentreIntervalFolds
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/TwoCentreIntervalFolds
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Successive folds leave protected consecutive links or both tips of a missing pivot. -/

import D5.S3.Topology.StableCategory.SupportedVertexFold
import D5.S3.Topology.StableCategory.TwoCentreProtectedInterval
import D5.S3.Topology.StableCategory.CappedCycleTwoCentres

/-! Integrate the capped-cycle geometry and gap selection in the relative fold. -/

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.TwoCentreIntervalFolds

open CappedCycleSupport
open CappedCycleTwoCentres
open SupportedVertexFold
open D5.S3.Topology.StableCategory.TwoCentreProtectedInterval (exists_unprotected_gap_endpoint)
open Relation (ReflTransGen)

variable {n : ℕ}

/-- Retain precisely the centre vertices and the marked consecutive links. -/
noncomputable def trim (s : ZMod n) (k : ℕ) (S : Finset (Vertex n)) :
    Finset (Vertex n) := by
  classical
  exact S.filter fun v => match v with
    | Sum.inl _ => True
    | Sum.inr x => ∃ i < k, x = s + (i : ZMod n)

private theorem centre_mem_inl (p : ZMod 3) : (Sum.inl p : Vertex n) ∈ centres n := by
  simp [centres]

private theorem centre_mem_card {S : Finset (Vertex n)}
    (htwo : ∃ p q : ZMod 3, (Sum.inl p : Vertex n) ∈ S ∧ Sum.inl q ∈ S ∧ p ≠ q) :
    2 ≤ (centres n ∩ S).card := by
  obtain ⟨p, q, hp, hq, hpq⟩ := htwo
  have inclus : ({Sum.inl p, Sum.inl q} : Finset (Vertex n)) ⊆ centres n ∩ S := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact Finset.mem_inter.mpr ⟨centre_mem_inl p, hp⟩
    · rw [Finset.mem_singleton] at hw
      subst w
      exact Finset.mem_inter.mpr ⟨centre_mem_inl q, hq⟩
  have hne : (Sum.inl p : Vertex n) ≠ Sum.inl q := fun h => hpq (Sum.inl.inj h)
  have hcard := Finset.card_le_card inclus
  simpa only [Finset.card_insert_of_notMem (fun h => hne (Finset.mem_singleton.mp h)),
    Finset.card_singleton] using hcard

private theorem delete_of_gap {h3 : 3 ∣ n} {S : Finset (Vertex n)} {x : ZMod n}
    (htwo : 2 ≤ (centres n ∩ S).card) (hx : Sum.inr x ∈ S)
    (hgap : ((Sum.inr (x - 1) ∉ S ∧ Sum.inr (x - 2) ∉ S) ∨
        (Sum.inr (x + 1) ∉ S ∧ Sum.inr (x + 2) ∉ S)) ∨
      (residueCentre h3 x ∈ S ∧ (Sum.inr (x - 1) ∉ S ∨ Sum.inr (x + 1) ∉ S))) :
    Delete (cappedCycle h3) S (S.erase (Sum.inr x)) := by
  rcases hgap with hlong | ⟨hp, hshort⟩
  · obtain ⟨p, hp, expand⟩ := exists_centre_fold_of_two_missing_links htwo hlong
    obtain ⟨hpC, hpS⟩ := Finset.mem_inter.mp hp
    have hne : p ≠ Sum.inr x := by
      intro h
      subst p
      simp [centres] at hpC
    exact ⟨_, p, hx, hpS, hne, rfl, fun F hF hs hxF =>
      (expand F ⟨hF, hs⟩ hxF).1⟩
  · exact ⟨_, residueCentre h3 x, hx, hp, Sum.inl_ne_inr, rfl,
      fun F hF hs hxF => (insert_residueCentre_mem hp hshort ⟨hF, hs⟩ hxF).1⟩

/-- While protecting an adjacent pair or triple and retaining at least two
centres, remove all free links from a proper support. A protected triple
uses its middle residue. The adjacent-pair exception only concerns a unique
initial hole, so a deletion makes that exception vacuous. -/
theorem interval_folds {h3 : 3 ∣ n} (hn : 6 ≤ n)
    {s : ZMod n} {k : ℕ} (hk : k = 2 ∨ k = 3) (S : Finset (Vertex n))
    (htwo : ∃ p q : ZMod 3, (Sum.inl p : Vertex n) ∈ S ∧
      Sum.inl q ∈ S ∧ p ≠ q)
    (hprotected : ∀ i < k, Sum.inr (s + (i : ZMod n)) ∈ S)
    (hmissing : ∃ x : ZMod n, Sum.inr x ∉ S)
    (htriple : k = 3 → residueCentre h3 (s + 1) ∈ S)
    (hpair : k = 2 → ∀ i : ℕ, (i = k ∨ i = n - 1) →
      Sum.inr (s + (i : ZMod n)) ∉ S →
      (∀ j < n, Sum.inr (s + (j : ZMod n)) ∉ S → j = i) →
      (i = k → residueCentre h3 (s + 3) ∈ S) ∧
      (i = n - 1 → residueCentre h3 (s - 2) ∈ S)) :
    ReflTransGen (Delete (cappedCycle h3)) S (trim s k S) := by
  classical
  let : NeZero n := ⟨by omega⟩
  revert htwo hprotected hmissing htriple hpair
  refine Finset.strongInductionOn S ?_
  intro S ih htwo hprotected hmissing htriple hpair
  by_cases heq : S = trim s k S
  · rw [← heq]
  have outside : ¬ S ⊆ trim s k S := fun h =>
    heq (Finset.Subset.antisymm h (Finset.filter_subset _ _))
  obtain ⟨v, hv, hnot⟩ := Finset.not_subset.mp outside
  have extra : ∃ x : ZMod n, Sum.inr x ∈ S ∧
      ∀ i < k, x ≠ s + (i : ZMod n) := by
    cases v with
    | inl p => exact (hnot (Finset.mem_filter.mpr ⟨hv, trivial⟩)).elim
    | inr x =>
      exact ⟨x, hv, fun i hi hxi => hnot (Finset.mem_filter.mpr ⟨hv, i, hi, hxi⟩)⟩
  obtain ⟨x, hx, hfree, hgap⟩ := exists_unprotected_gap_endpoint hn h3 hk htwo
    hprotected hmissing extra htriple hpair
  have remove := delete_of_gap (centre_mem_card htwo) hx hgap
  let T := S.erase (Sum.inr x)
  have net : trim s k T = trim s k S := by
    ext w
    simp only [trim, Finset.mem_filter, T, Finset.mem_erase]
    refine ⟨fun ⟨⟨_, hS⟩, hP⟩ => ⟨hS, hP⟩, fun ⟨hS, hP⟩ => ⟨⟨?_, hS⟩, hP⟩⟩
    rintro rfl
    obtain ⟨i, hi, he⟩ := hP
    exact hfree i hi he
  obtain ⟨y, hy⟩ := hmissing
  have hyT : Sum.inr y ∉ T := fun h => hy (Finset.mem_of_mem_erase h)
  have hxT : Sum.inr x ∉ T := Finset.notMem_erase _ _
  have hxy : x ≠ y := fun e => hy (e ▸ hx)
  have noSingle : ∀ i : ℕ, ¬ (∀ j < n,
      Sum.inr (s + (j : ZMod n)) ∉ T → j = i) := by
    intro i h
    have atOffset (x : ZMod n) : s + ((x - s).val : ZMod n) = x := by
      rw [ZMod.natCast_zmod_val, add_comm s, sub_add_cancel]
    have hxi := h (x - s).val (ZMod.val_lt _) (by rwa [atOffset x])
    have hyi := h (y - s).val (ZMod.val_lt _) (by rwa [atOffset y])
    exact hxy ((atOffset x).symm.trans ((congrArg (fun j : ℕ => s + (j : ZMod n))
      (hxi.trans hyi.symm)).trans (atOffset y)))
  have preserved : ∀ i < k, Sum.inr (s + (i : ZMod n)) ∈ T :=
    fun i hi => Finset.mem_erase.mpr
      ⟨fun h => hfree i hi (Sum.inr.inj h.symm), hprotected i hi⟩
  obtain ⟨p, q, hp, hq, hpq⟩ := htwo
  have recursive := ih T (Finset.erase_ssubset hx)
    ⟨p, q, Finset.mem_erase.mpr ⟨Sum.inl_ne_inr, hp⟩,
      Finset.mem_erase.mpr ⟨Sum.inl_ne_inr, hq⟩, hpq⟩
    preserved ⟨y, hyT⟩ (fun h => Finset.mem_erase.mpr ⟨Sum.inl_ne_inr, htriple h⟩)
    (fun _ i _ _ h => (noSingle i h).elim)
  rw [net] at recursive
  exact .head remove recursive

/-- A missing pivot can be treated as protected when choosing a gap outside
its two tips. For the sole missing pivot, use a distance-two fold instead. -/
theorem delete_outside_tips {h3 : 3 ∣ n} (hn : 6 ≤ n)
    {S : Finset (Vertex n)} (c : ZMod n)
    (htwo : ∃ p q : ZMod 3, (Sum.inl p : Vertex n) ∈ S ∧ Sum.inl q ∈ S ∧ p ≠ q)
    (hc : Sum.inr c ∉ S) (hcentre : residueCentre h3 c ∈ S)
    (hl : Sum.inr (c - 1) ∈ S) (hr : Sum.inr (c + 1) ∈ S)
    (extra : ∃ x : ZMod n, Sum.inr x ∈ S ∧ x ≠ c - 1 ∧ x ≠ c + 1) :
    ∃ x : ZMod n, Sum.inr x ∈ S ∧ x ≠ c - 1 ∧ x ≠ c + 1 ∧
      Delete (cappedCycle h3) S (S.erase (Sum.inr x)) := by
  classical
  by_cases hm : ∃ y : ZMod n, y ≠ c ∧ Sum.inr y ∉ S
  · let selected (z : ZMod n) : Prop := z = c ∨ Sum.inr z ∈ S
    have atZero : c - 1 + ((0 : ℕ) : ZMod n) = c - 1 := by simp
    have atOne : c - 1 + ((1 : ℕ) : ZMod n) = c := by simp
    have atTwo : c - 1 + ((2 : ℕ) : ZMod n) = c + 1 := by
      rw [Nat.cast_ofNat, ← one_add_one_eq_two, ← add_assoc, sub_add_cancel]
    have hinterval : ∀ i : ℕ, i < 3 → selected (c - 1 + (i : ZMod n)) := by
      intro i hi
      have hiCases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hiCases with rfl | rfl | rfl
      · rw [atZero]
        exact Or.inr hl
      · rw [atOne]
        exact Or.inl rfl
      · rw [atTwo]
        exact Or.inr hr
    obtain ⟨y, hyc, hy⟩ := hm
    obtain ⟨x, hx, hxl, hxr⟩ := extra
    have free : ∃ z, selected z ∧ ∀ i : ℕ, i < 3 → z ≠ c - 1 + (i : ZMod n) := by
      refine ⟨x, Or.inr hx, ?_⟩
      intro i hi
      have hiCases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hiCases with rfl | rfl | rfl
      · rwa [atZero]
      · rw [atOne]
        intro he
        exact hc (he ▸ hx)
      · rwa [atTwo]
    obtain ⟨v, hv, hvfree, hgap⟩ := exists_unprotected_gap_endpoint
      (selected := selected) (retained := fun p => (Sum.inl p : Vertex n) ∈ S)
      hn h3 (Or.inr rfl) htwo hinterval ⟨y, fun h => h.elim hyc hy⟩
      free (fun _ => by rwa [sub_add_cancel]) (fun he => by omega)
    have hvS : Sum.inr v ∈ S := hv.elim
      (fun h => (hvfree 1 (by decide) (h.trans atOne.symm)).elim) id
    have missing {z : ZMod n} (hz : ¬ selected z) : Sum.inr z ∉ S :=
      fun h => hz (Or.inr h)
    have gap : ((Sum.inr (v - 1) ∉ S ∧ Sum.inr (v - 2) ∉ S) ∨
        (Sum.inr (v + 1) ∉ S ∧ Sum.inr (v + 2) ∉ S)) ∨
      (residueCentre h3 v ∈ S ∧ (Sum.inr (v - 1) ∉ S ∨ Sum.inr (v + 1) ∉ S)) := by
      rcases hgap with (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) | ⟨hp, h₁ | h₁⟩
      · exact Or.inl (Or.inl ⟨missing h₁, missing h₂⟩)
      · exact Or.inl (Or.inr ⟨missing h₁, missing h₂⟩)
      · exact Or.inr ⟨hp, Or.inl (missing h₁)⟩
      · exact Or.inr ⟨hp, Or.inr (missing h₁)⟩
    exact ⟨v, hvS, by simpa only [atZero] using hvfree 0 (by decide),
      by simpa only [atTwo] using hvfree 2 (by decide),
      delete_of_gap (centre_mem_card htwo) hvS gap⟩
  · have allOther : ∀ z : ZMod n, z ≠ c → Sum.inr z ∈ S := by
      intro z hzc
      by_contra h
      exact hm ⟨z, hzc, h⟩
    obtain ⟨x, p, _, hx, hp, survive, expand⟩ :=
      exists_distance_two_fold_of_sole_missing_pivot (h3 := h3) hn
        (centre_mem_card htwo) hc allOther
    have hxl : x ≠ c - 1 := by
      intro he
      exact (Finset.notMem_erase (Sum.inr x) S)
        (survive (by simp [he]))
    have hxr : x ≠ c + 1 := by
      intro he
      exact (Finset.notMem_erase (Sum.inr x) S)
        (survive (by simp [he]))
    obtain ⟨hpC, hpS⟩ := Finset.mem_inter.mp hp
    have hne : p ≠ Sum.inr x := by
      rintro rfl
      simp [centres] at hpC
    exact ⟨x, hx, hxl, hxr, ⟨Sum.inr x, p, hx, hpS, hne, rfl,
      fun F hF hs hxF => (expand F ⟨hF, hs⟩ hxF).1⟩⟩

/-- With both cap tips protected and the pivot missing, eliminate every
other link by repeatedly folding toward a retained centre. -/
theorem tip_folds {h3 : 3 ∣ n} (hn : 6 ≤ n) (c : ZMod n) (S : Finset (Vertex n))
    (htwo : ∃ p q : ZMod 3, (Sum.inl p : Vertex n) ∈ S ∧ Sum.inl q ∈ S ∧ p ≠ q)
    (hc : Sum.inr c ∉ S) (hcentre : residueCentre h3 c ∈ S)
    (hl : Sum.inr (c - 1) ∈ S) (hr : Sum.inr (c + 1) ∈ S) :
    ReflTransGen (Delete (cappedCycle h3)) S (trim (c - 1) 3 S) := by
  classical
  have atZero : c - 1 + ((0 : ℕ) : ZMod n) = c - 1 := by simp
  have atOne : c - 1 + ((1 : ℕ) : ZMod n) = c := by simp
  have atTwo : c - 1 + ((2 : ℕ) : ZMod n) = c + 1 := by
    rw [Nat.cast_ofNat, ← one_add_one_eq_two, ← add_assoc, sub_add_cancel]
  revert htwo hc hcentre hl hr
  refine Finset.strongInductionOn S ?_
  intro S ih htwo hc hcentre hl hr
  by_cases heq : S = trim (c - 1) 3 S
  · rw [← heq]
  have outside : ¬ S ⊆ trim (c - 1) 3 S := fun h =>
    heq (Finset.Subset.antisymm h (Finset.filter_subset _ _))
  obtain ⟨v, hv, hnot⟩ := Finset.not_subset.mp outside
  have extra : ∃ x : ZMod n, Sum.inr x ∈ S ∧ x ≠ c - 1 ∧ x ≠ c + 1 := by
    cases v with
    | inl p => exact (hnot (Finset.mem_filter.mpr ⟨hv, trivial⟩)).elim
    | inr x =>
      exact ⟨x, hv, fun h => hnot (Finset.mem_filter.mpr ⟨hv, 0, by decide,
        h.trans atZero.symm⟩), fun h => hnot (Finset.mem_filter.mpr ⟨hv, 2, by decide,
        h.trans atTwo.symm⟩)⟩
  obtain ⟨x, hx, hxl, hxr, remove⟩ := delete_outside_tips hn c htwo hc hcentre hl hr extra
  have hxc : x ≠ c := fun he => hc (he ▸ hx)
  let T := S.erase (Sum.inr x)
  have keep : trim (c - 1) 3 T = trim (c - 1) 3 S := by
    ext w
    simp only [trim, Finset.mem_filter, T, Finset.mem_erase]
    refine ⟨fun ⟨⟨_, hS⟩, hP⟩ => ⟨hS, hP⟩, fun ⟨hS, hP⟩ => ⟨⟨?_, hS⟩, hP⟩⟩
    rintro rfl
    obtain ⟨i, hi, he⟩ := hP
    have hiCases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hiCases with rfl | rfl | rfl
    · exact hxl (he.trans atZero)
    · exact hxc (he.trans atOne)
    · exact hxr (he.trans atTwo)
  obtain ⟨p, q, hp, hq, hpq⟩ := htwo
  have recursive := ih T (Finset.erase_ssubset hx)
    ⟨p, q, Finset.mem_erase.mpr ⟨Sum.inl_ne_inr, hp⟩,
      Finset.mem_erase.mpr ⟨Sum.inl_ne_inr, hq⟩, hpq⟩
    (fun h => hc (Finset.mem_of_mem_erase h))
    (Finset.mem_erase.mpr ⟨Sum.inl_ne_inr, hcentre⟩)
    (Finset.mem_erase.mpr ⟨fun he => hxl (Sum.inr.inj he.symm), hl⟩)
    (Finset.mem_erase.mpr ⟨fun he => hxr (Sum.inr.inj he.symm), hr⟩)
  rw [keep] at recursive
  exact .head remove recursive

end D5.S3.Topology.StableCategory.TwoCentreIntervalFolds
