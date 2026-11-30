/- GID: D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedBlockLocal
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/JoinAttachments/CyclicStackedBlockLocal
   mirror-E: none(waiver:no-computational-evidence)
   anchors: []
   utility: none
   digest: Complement generator rows have small union and consecutive anchor endpoints. -/

import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

/-! The facet-local calculation takes place on the lifted line, before
reducing the labels modulo the period. -/

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.JoinAttachments.CyclicStackedBlockLocal

/-- Width hypotheses for a sequence of boundaries, on the lifted line. -/
structure Widths (D : ℕ) (a : ℕ → ℕ) : Prop where
  strict : StrictMono a
  minWidth : ∀ j, a j + 2 ≤ a (j + 1)
  maxWidth : ∀ j, a (j + 1) ≤ a j + (D - 2)
  pairWidth : ∀ j, a (j + 2) ≤ a j + D
  tripleWidth : ∀ j, a j + D ≤ a (j + 3)

/-- A support generator ending at vertex `r` in block `j`. Its first
row point is `u` and its endpoint row point is the anchor `a j`.
A crossing edge selects its right endpoint. A large support selects the
anchor if present, and otherwise selects its rightmost vertex. -/
def Generator (D : ℕ) (a : ℕ → ℕ) (F : Finset ℕ) (j r u : ℕ) : Prop :=
  a j ≤ r ∧ r < a (j + 1) ∧ r ∈ F ∧
    ((∃ x ∈ F, x < a (j - 1) ∧ u = r) ∨
      ∃ e : Finset ℕ, e ⊆ F ∧ e.card = D - 1 ∧ r ∈ e ∧
        (∀ x ∈ e, x ≤ r) ∧ e ⊆ Finset.Ico (a (j - 1)) (a (j + 1)) ∧
        u = (if a j ∈ e then a j else r))

private theorem generator_bounds {D : ℕ} {a : ℕ → ℕ} {F : Finset ℕ} {j r u : ℕ}
    (h : Generator D a F j r u) : a j ≤ u ∧ u ≤ r := by
  obtain ⟨hl, _, _, hkind⟩ := h
  rcases hkind with ⟨_, _, _, rfl⟩ | ⟨e, _, _, _, _, _, hu⟩
  · exact ⟨hl, le_rfl⟩
  · rw [hu]
    split <;> omega

/-- A facet window meets exactly three or four consecutive blocks. -/
theorem window_blocks {D : ℕ} {a : ℕ → ℕ} (w : Widths D a)
    {p b c : ℕ} (hb : a b ≤ p) (hb' : p < a (b + 1))
    (hc : a c ≤ p + D) (hc' : p + D < a (c + 1)) :
    c = b + 2 ∨ c = b + 3 := by
  have hp := w.pairWidth b
  have ht := w.tripleWidth (b + 1)
  have hlow : b + 2 ≤ c := by
    by_contra! h
    have hm := w.strict.monotone (show c + 1 ≤ b + 2 by omega)
    omega
  have hhigh : c ≤ b + 3 := by
    by_contra! h
    have hm := w.strict.monotone (show b + 1 + 3 ≤ c by omega)
    omega
  omega

/-- A large generator ending in the second block and missing that block's
anchor fills both initial blocks except for this anchor. Consequently the
facet window starts at the initial anchor and ends at the third anchor. -/
private theorem missing_early_anchor {D : ℕ} (hD : 5 ≤ D)
    {a : ℕ → ℕ} (w : Widths D a) {F e : Finset ℕ} {p b r : ℕ}
    (hf : F ⊆ Finset.Icc p (p + D))
    (hb : a b ≤ p)
    (heF : e ⊆ F) (hecard : e.card = D - 1)
    (hr : r ∈ e) (hmax : ∀ x ∈ e, x ≤ r)
    (he : e ⊆ Finset.Ico (a b) (a (b + 2)))
    (hmiss : a (b + 1) ∉ e) :
    p = a b ∧ a (b + 2) = p + D ∧ r = a (b + 2) - 1 := by
  let T := Finset.Ico (a b) (a (b + 2))
  have hanchor : a (b + 1) ∈ T := Finset.mem_Ico.mpr
    ⟨w.strict.monotone (by omega), w.strict (by omega)⟩
  have hes : e ⊆ T.erase (a (b + 1)) :=
    fun x hx => Finset.mem_erase.mpr ⟨fun h => hmiss (h ▸ hx), he hx⟩
  have hle := Finset.card_le_card hes
  rw [Finset.card_erase_of_mem hanchor, Nat.card_Ico, hecard] at hle
  have hp := w.pairWidth b
  have hend : a (b + 2) = a b + D := by omega
  have hEq : e = T.erase (a (b + 1)) :=
    Finset.eq_of_subset_of_card_le hes (by
      rw [Finset.card_erase_of_mem hanchor, Nat.card_Ico, hecard, hend]
      omega)
  have hfirst : a b ∈ e := by
    rw [hEq]
    exact Finset.mem_erase.mpr
      ⟨(w.strict (show b < b + 1 by omega)).ne,
        Finset.mem_Ico.mpr ⟨le_rfl, w.strict (by omega)⟩⟩
  have hp' := (Finset.mem_Icc.mp (hf (heF hfirst))).1
  have hw : a (b + 1) + 2 ≤ a (b + 2) := w.minWidth (b + 1)
  have hlast : a (b + 2) - 1 ∈ e := by
    rw [hEq]
    exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_Ico.mpr (by omega)⟩
  have hlastle := hmax _ hlast
  have hrbound := (Finset.mem_Ico.mp (he hr)).2
  omega

/-- The manuscript's facet-local union bound, with arbitrary block widths
satisfying the local inequalities. The set `S` contains all first and
endpoint row values, and `B` contains the endpoint values. Each value
has a genuine generator witness in the given window. -/
theorem facet_local_support {D : ℕ} (hD : 5 ≤ D)
    {a : ℕ → ℕ} (w : Widths D a) {F S B : Finset ℕ} {p b c : ℕ}
    (hf : F ⊆ Finset.Icc p (p + D))
    (hb : a b ≤ p) (hb' : p < a (b + 1))
    (hc : a c ≤ p + D) (hc' : p + D < a (c + 1))
    (hS : ∀ z ∈ S, ∃ j r u, Generator D a F j r u ∧ (z = u ∨ z = a j))
    (hB : ∀ z ∈ B, ∃ j r u, Generator D a F j r u ∧ z = a j) :
    S ⊆ Finset.Icc p (p + D) ∧ S.card ≤ D - 1 ∧
      B ⊆ {a (c - 1), a c} := by
  have hblocks := window_blocks w hb hb' hc hc'
  have index_bounds {j r u : ℕ} (hg : Generator D a F j r u) :
      b + 1 ≤ j ∧ j ≤ c := by
    obtain ⟨hl, hu, hr, hk⟩ := hg
    have hw := Finset.mem_Icc.mp (hf hr)
    have hbj : b ≤ j := by
      by_contra! h
      have hm := w.strict.monotone (show j + 1 ≤ b by omega)
      omega
    have hjc : j ≤ c := by
      by_contra! h
      have hm := w.strict.monotone (show c + 1 ≤ j by omega)
      omega
    refine ⟨?_, hjc⟩
    by_contra! h
    have heq : j = b := by omega
    subst j
    rcases hk with ⟨x, hx, hlt, _⟩ | ⟨e, heF, hcard, _, _, he, _⟩
    · have hx' := (Finset.mem_Icc.mp (hf hx)).1
      have hm := w.strict.monotone (show b - 1 ≤ b by omega)
      omega
    · have hs : e ⊆ Finset.Ico (a b) (a (b + 1)) := by
        intro x hx
        exact Finset.mem_Ico.mpr
          ⟨hb.trans (Finset.mem_Icc.mp (hf (heF hx))).1, (Finset.mem_Ico.mp (he hx)).2⟩
      have hle := Finset.card_le_card hs
      rw [Nat.card_Ico, hcard] at hle
      have hwidth := w.maxWidth b
      omega
  have early_large {j r u : ℕ} (hg : Generator D a F j r u) (hj : j = b + 1) :
      ∃ e : Finset ℕ, e ⊆ F ∧ e.card = D - 1 ∧ r ∈ e ∧
        (∀ x ∈ e, x ≤ r) ∧ e ⊆ Finset.Ico (a b) (a (b + 2)) ∧
        u = (if a (b + 1) ∈ e then a (b + 1) else r) := by
    subst j
    rcases hg.2.2.2 with ⟨x, hx, hlt, _⟩ | h
    · have hx' := (Finset.mem_Icc.mp (hf hx)).1
      have he : b + 1 - 1 = b := by omega
      rw [he] at hlt
      omega
    · simpa only [Nat.add_sub_cancel] using h
  have support : S ⊆ Finset.Icc p (p + D) := by
    intro z hz
    obtain ⟨j, r, u, hg, hz⟩ := hS z hz
    have hi := index_bounds hg
    have hl := w.strict.monotone hi.1
    have hu := Finset.mem_Icc.mp (hf hg.2.2.1)
    have hv := generator_bounds hg
    rcases hz with rfl | rfl <;> exact Finset.mem_Icc.mpr (by omega)
  refine ⟨support, ?_, ?_⟩
  · rcases hblocks with h2 | h3
    · by_cases hex : ∃ j r u, Generator D a F j r u ∧ j = b + 1 ∧ u ≠ a j
      · obtain ⟨j, r, u, hg, hj, hne⟩ := hex
        obtain ⟨e, heF, hecard, hr, hmax, he, hu⟩ := early_large hg hj
        have hmiss : a (b + 1) ∉ e := by
          intro h
          rw [hj] at hne
          exact hne (by simpa [h] using hu)
        have hspecial := missing_early_anchor hD w hf hb heF hecard hr hmax he hmiss
        have hsub : S ⊆ {a (b + 1), a (b + 2) - 1, a (b + 2)} := by
          intro z hz
          obtain ⟨j', r', u', hg', hz'⟩ := hS z hz
          have hi := index_bounds hg'
          have hv := generator_bounds hg'
          have hh := Finset.mem_Icc.mp (hf hg'.2.2.1)
          have hj' : j' = b + 1 ∨ j' = b + 2 := by omega
          rcases hj' with rfl | rfl
          · obtain ⟨e', heF', hecard', hr', hmax', he', hu'⟩ := early_large hg' rfl
            by_cases hm : a (b + 1) ∈ e'
            · have hu'' : u' = a (b + 1) := by simpa [hm] using hu'
              rcases hz' with rfl | rfl <;> simp [hu'']
            · have hlast := missing_early_anchor hD w hf hb heF' hecard' hr' hmax' he' hm
              have hu'' : u' = a (b + 2) - 1 := by simpa [hm, hlast.2.2] using hu'
              rcases hz' with rfl | rfl <;> simp [hu'']
          · have hu'' : u' = a (b + 2) := by omega
            rcases hz' with rfl | rfl <;> simp [hu'']
        have hle := Finset.card_le_card hsub
        have hcard : ({a (b + 1), a (b + 2) - 1, a (b + 2)} : Finset ℕ).card ≤ 3 := by
          have h1 := Finset.card_insert_le (a (b + 1)) ({a (b + 2) - 1, a (b + 2)} : Finset ℕ)
          have h2 := Finset.card_insert_le (a (b + 2) - 1) ({a (b + 2)} : Finset ℕ)
          simp at h2
          omega
        omega
      · have hsub : S ⊆ insert (a (b + 1)) (Finset.Ico (a (b + 2)) (a (b + 3))) := by
          intro z hz
          obtain ⟨j, r, u, hg, hz'⟩ := hS z hz
          have hi := index_bounds hg
          have hv := generator_bounds hg
          have hj : j = b + 1 ∨ j = b + 2 := by omega
          rcases hj with rfl | rfl
          · have hu : u = a (b + 1) := by
              by_contra! h
              exact hex ⟨_, _, _, hg, rfl, h⟩
            rcases hz' with rfl | rfl <;> simp [hu]
          · refine Finset.mem_insert_of_mem ?_
            rcases hz' with rfl | rfl
            · exact Finset.mem_Ico.mpr ⟨hv.1, hv.2.trans_lt hg.2.1⟩
            · exact Finset.mem_Ico.mpr ⟨le_rfl, w.strict (by omega)⟩
        have hle := Finset.card_le_card hsub
        have hcard := Finset.card_insert_le (a (b + 1)) (Finset.Ico (a (b + 2)) (a (b + 3)))
        rw [Nat.card_Ico] at hcard
        have hw : a (b + 3) ≤ a (b + 2) + (D - 2) := w.maxWidth (b + 2)
        omega
    · have hwidth : a (b + 2) + 2 ≤ a (b + 3) := w.minWidth (b + 2)
      have hwidth' : a (b + 1) + 2 ≤ a (b + 2) := w.minWidth (b + 1)
      have hend : a (b + 3) ≤ p + D := by simpa only [h3] using hc
      have noearly {j r u : ℕ} (hg : Generator D a F j r u) : b + 2 ≤ j := by
        have hi := index_bounds hg
        by_contra! h
        have hj : j = b + 1 := by omega
        obtain ⟨e, heF, hecard, _, _, he, _⟩ := early_large hg hj
        have hsub : e ⊆ Finset.Ico p (a (b + 2)) := by
          intro x hx
          exact Finset.mem_Ico.mpr
            ⟨(Finset.mem_Icc.mp (hf (heF hx))).1, (Finset.mem_Ico.mp (he hx)).2⟩
        have hle := Finset.card_le_card hsub
        rw [Nat.card_Ico, hecard] at hle
        omega
      have hsub : S ⊆ Finset.Icc (a (b + 2)) (p + D) := by
        intro z hz
        obtain ⟨j, r, u, hg, hz'⟩ := hS z hz
        have hm := w.strict.monotone (noearly hg)
        have hu := generator_bounds hg
        have hr := Finset.mem_Icc.mp (hf hg.2.2.1)
        rcases hz' with rfl | rfl <;> exact Finset.mem_Icc.mpr (by omega)
      have hle := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hle
      omega
  · intro z hz
    obtain ⟨j, r, u, hg, rfl⟩ := hB z hz
    have hi := index_bounds hg
    have hj : j = c - 1 ∨ j = c := by
      rcases hblocks with h2 | h3
      · omega
      · have hj' : b + 2 ≤ j := by
          by_contra! h
          obtain ⟨e, heF, hecard, _, _, he, _⟩ := early_large hg (by omega)
          have hsub : e ⊆ Finset.Ico p (a (b + 2)) := by
            intro x hx
            exact Finset.mem_Ico.mpr
              ⟨(Finset.mem_Icc.mp (hf (heF hx))).1, (Finset.mem_Ico.mp (he hx)).2⟩
          have hle := Finset.card_le_card hsub
          rw [Nat.card_Ico, hecard] at hle
          have hw : a (b + 2) + 2 ≤ a (b + 3) := w.minWidth (b + 2)
          rw [h3] at hc
          omega
        omega
    rcases hj with rfl | rfl <;> simp


run_cmd do
  for decl in [``Widths, ``Generator, ``window_blocks, ``facet_local_support] do
    let axioms ← Lean.collectAxioms decl
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axioms for {decl}: {axioms}"

end D5.S3.Topology.StableCategory.JoinAttachments.CyclicStackedBlockLocal
