/- GID: D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedBlockFence
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/JoinAttachments/CyclicStackedBlockFence
   mirror-E: none(waiver:no-computational-evidence)
   anchors: []
   utility: none
   digest: The old complement fence is obtained from intrinsic support generators. -/

import D5.S3.Topology.StableCategory.JoinAttachments.CyclicStackedBlockComplexes
import D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeSubcomplexGluing

/-! The local union bound transfers to every facet through the intrinsic
clockwise order on short supports. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.Topology.StableCategory.JoinAttachments.CyclicStackedBlockFence

open CyclicStackedBlockProfile CyclicStackedBlockLocal CyclicStackedBlockComplexes
open CyclicStackedWindows
open RelativeConeSubcomplexGluing (OldComplement complementInclusion)
open BarycentricGraphDistance (Face)
open Relation (EqvGen)

variable {D n : ℕ} [NeZero n]

/-- Minimal support types of the complement of the small-face complex. -/
def IsGenerator (P : Profile D n) (e : Finset (Fin (n + 1))) : Prop :=
  e ∈ cyclicStacked D n ∧
    ((e.card = 2 ∧ ¬ AllNear P e) ∨ (e.card = D - 1 ∧ AllNear P e))

theorem generator_exists (P : Profile D n) (hD : 5 ≤ D)
    {s : Finset (Fin (n + 1))} (hs : s ∈ cyclicStacked D n) (hout : s ∉ smallComplex P) :
    ∃ e ⊆ s, IsGenerator P e := by
  classical
  by_cases hn : AllNear P s
  · have hc : D - 1 ≤ s.card := by
      by_contra! h
      exact hout ⟨hs, by omega, hn⟩
    obtain ⟨e, hes, hcard⟩ := Finset.exists_subset_card_eq hc
    have hne : e.Nonempty := Finset.card_pos.mp (by omega)
    exact ⟨e, hes, (cyclicStacked D n).isRelLowerSet_faces hs |>.2 hes hne,
      Or.inr ⟨hcard, fun x hx y hy => hn x (hes hx) y (hes hy)⟩⟩
  · unfold AllNear at hn
    push Not at hn
    obtain ⟨x, hx, y, hy, hxy⟩ := hn
    have hne : x ≠ y := by
      intro he
      subst y
      exact hxy (Or.inl (Nat.ModEq.refl _))
    let e : Finset (Fin (n + 1)) := {x,y}
    have hes : e ⊆ s := by
      intro v hv
      simp only [e, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> assumption
    exact ⟨e, hes, (cyclicStacked D n).isRelLowerSet_faces hs |>.2 hes (by simp [e]),
      Or.inl ⟨by simp [e, hne], fun hh => hxy (hh x (by simp [e]) y (by simp [e]))⟩⟩

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Intrinsic rightmost vertex of a short old face. -/
def rightVertex (hn : 2 * D < n) (e : Finset (Fin (n + 1))) : Fin (n + 1) :=
  if h : e ∈ cyclicStacked D n then
    (Classical.choose (face_existsUnique_rightmost hn h).exists).castSucc
  else Fin.last n

private theorem right_mem (hn : 2 * D < n) {e : Finset (Fin (n + 1))}
    (he : e ∈ cyclicStacked D n) :
    rightVertex hn e ∈ e := by
  rw [rightVertex, dif_pos he]
  exact (Classical.choose_spec (face_existsUnique_rightmost hn he).exists).1

def lastVertex (P : Profile D n) (hn : 2 * D < n) (e : Finset (Fin (n + 1))) :=
  fold P (rightVertex hn e)

def firstVertex (P : Profile D n) (hn : 2 * D < n) (e : Finset (Fin (n + 1))) :=
  if e.card = D - 1 ∧ lastVertex P hn e ∈ e then lastVertex P hn e else rightVertex hn e

private theorem first_mem (P : Profile D n) (hn : 2 * D < n)
    {e : Finset (Fin (n + 1))} (he : e ∈ cyclicStacked D n) :
    firstVertex P hn e ∈ e := by
  unfold firstVertex
  split
  · rename_i h
    exact h.2
  · exact right_mem hn he

private theorem rank_label {p t : ℕ} (hn : D < n) (ht : t ∈ Finset.Icc p (p + D)) :
    rank (Fin.ofNat n p) (Fin.ofNat n t) = t - p := by
  have hw := Finset.mem_Icc.mp ht
  have he : Fin.ofNat n t = advance (Fin.ofNat n p) (t - p) :=
    Fin.castSuccEmb.injective (by
      change label n t = (advance (Fin.ofNat n p) (t-p)).castSucc
      calc
        label n t = label n (p + (t-p)) := congrArg (label n) (by omega)
        _ = _ := label_add _ _)
  rw [he, rank_advance _ (by omega : t - p < n)]

private theorem rightVertex_chart (hn : 2 * D < n) {p : ℕ}
    {e : Finset (Fin (n + 1))} (he : e ∈ cyclicStacked D n)
    (hwin : e ⊆ window D (Fin.ofNat n p)) {r : ℕ}
    (hr : r ∈ chart D p e) (hmax : ∀ t ∈ chart D p e, t ≤ r) :
    rightVertex hn e = label n r := by
  have hunique := existsUnique_rightmost hn
    ((cyclicStacked D n).isRelLowerSet_faces he).1 hwin
  have hrw := (mem_chart.mp hr).1
  have hright : (Fin.ofNat n r).castSucc ∈ e ∧
      ∀ x : Fin n, x.castSucc ∈ e →
      x = Fin.ofNat n r ∨ (0 < rank x (Fin.ofNat n r) ∧ rank x (Fin.ofNat n r) ≤ D) := by
    refine ⟨(mem_chart.mp hr).2, ?_⟩
    intro x hx
    obtain ⟨t, ht, htx⟩ : ∃ t ∈ chart D p e, label n t = x.castSucc :=
      Finset.mem_image.mp (by rwa [chart_image (by omega : D < n) hwin])
    have htx' : Fin.ofNat n t = x := Fin.castSuccEmb.injective htx
    have htw := (mem_chart.mp ht).1
    have hle := hmax t ht
    by_cases heq : t = r
    · exact Or.inl (by simpa [heq] using htx'.symm)
    · apply Or.inr
      rw [← htx']
      apply (rank_lt_iff_short hn
        (castSucc_mem_window.mp (label_mem_window htw (by omega : D < n)))
        (castSucc_mem_window.mp (label_mem_window hrw (by omega : D < n)))).mp
      rw [rank_label (by omega : D < n) htw, rank_label (by omega : D < n) hrw]
      have ht' := Finset.mem_Icc.mp htw
      omega
  obtain ⟨q, hq, huniq⟩ := hunique
  have h1 := huniq _ hright
  have h2 := huniq _ (Classical.choose_spec (face_existsUnique_rightmost hn he).exists)
  rw [rightVertex, dif_pos he]
  exact congrArg Fin.castSucc (h2.trans h1.symm)

private theorem allNear_of_local_pair (P : Profile D n) (hn : D < n) {p j : ℕ}
    {e : Finset (Fin (n + 1))} (hwin : e ⊆ window D (Fin.ofNat n p))
    (hpair : ∀ x ∈ chart D p e, j ≤ P.block x ∧ P.block x ≤ j + 1) :
    AllNear P e := by
  intro x hx y hy
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ chart D p e, label n t = x :=
    Finset.mem_image.mp (by rwa [chart_image hn hwin])
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ chart D p e, label n u = y :=
    Finset.mem_image.mp (by rwa [chart_image hn hwin])
  have hb := hpair t ht
  have hc := hpair u hu
  rcases le_total t u with h | h
  · exact (pair_near_in_chart P (mem_chart.mp ht).1 (mem_chart.mp hu).1 h).mpr (by omega)
  · exact nearIndex_symm ((pair_near_in_chart P (mem_chart.mp hu).1 (mem_chart.mp ht).1 h).mpr
      (by omega))

/-- Every actual old generator has a lifted generator in any window
containing the ambient old face. Its two row choices reduce to the
intrinsic choices on the old cycle. -/
theorem generator_chart (P : Profile D n) (hD : 5 ≤ D) (hn : 2 * D < n)
    {p : ℕ} {s e : Finset (Fin (n + 1))}
    (hs : s ⊆ window D (Fin.ofNat n p)) (he : e ⊆ s) (hg : IsGenerator P e) :
    ∃ j r u, Generator D P.a (chart D p s) j r u ∧
      u ∈ Finset.Icc p (p + D) ∧ P.a j ∈ Finset.Icc p (p + D) ∧
      firstVertex P hn e = label n u ∧ lastVertex P hn e = label n (P.a j) := by
  have hn' : D < n := by omega
  let E := chart D p e
  have hwin := he.trans hs
  have hne := chart_nonempty hn' hwin ((cyclicStacked D n).isRelLowerSet_faces hg.1).1
  let r := E.max' hne
  have hr : r ∈ E := Finset.max'_mem _ _
  have hmax : ∀ x ∈ E, x ≤ r := fun x hx => Finset.le_max' E x hx
  let j := P.block r
  let b := P.block p
  have hrw := Finset.mem_Icc.mp (mem_chart.mp hr).1
  have hl : P.a j ≤ r := P.lower r
  have hu : r < P.a (j + 1) := P.upper r
  have hp : p < P.a (b + 1) := P.upper p
  have hbj : b ≤ j := P.block_mono hrw.1
  have hbi : b + 1 ≤ j := by
    by_contra! h
    have heq : j = b := by omega
    have hsame : ∀ x ∈ E, P.block x = b := by
      intro x hx
      have h1 := P.block_mono (Finset.mem_Icc.mp (mem_chart.mp hx).1).1
      have h2 := P.block_mono (hmax x hx)
      change b ≤ P.block x at h1
      change P.block x ≤ j at h2
      omega
    rcases hg.2 with ⟨_, hcross⟩ | ⟨hcard, _⟩
    · exact hcross (allNear_of_local_pair P hn' hwin
        (j := b) (fun x hx => by rw [hsame x hx]; omega))
    · have hsub : E ⊆ Finset.Ico (P.a b) (P.a (b+1)) := by
        intro x hx
        have h1 := P.lower x
        have h2 := P.upper x
        rw [hsame x hx] at h1 h2
        exact Finset.mem_Ico.mpr ⟨h1, h2⟩
      have hc := Finset.card_le_card hsub
      change (chart D p e).card ≤ _ at hc
      rw [chart_card hn' hwin, hcard, Nat.card_Ico] at hc
      have hw := P.widths.maxWidth b
      omega
  have ha : P.a j ∈ Finset.Icc p (p + D) := by
    have hm := P.widths.strict.monotone hbi
    exact Finset.mem_Icc.mpr (by omega)
  have hright := rightVertex_chart hn hg.1 hwin hr hmax
  have hlast : lastVertex P hn e = label n (P.a j) := by
    rw [lastVertex, hright, fold_label]
  have hanchor : P.a j ∈ E ↔ lastVertex P hn e ∈ e := by
    rw [hlast]
    exact ⟨fun h => (mem_chart.mp h).2, fun h => mem_chart.mpr ⟨ha, h⟩⟩
  have hre : r ∈ chart D p s := chart_mono he hr
  rcases hg.2 with ⟨hcard, hcross⟩ | ⟨hcard, hnear⟩
  · have hx : ∃ x ∈ E, x < P.a (j - 1) := by
      by_contra! h
      apply hcross
      apply allNear_of_local_pair P hn' hwin (j := j - 1)
      intro x hx
      have hup : P.block x ≤ j := P.block_mono (hmax x hx)
      have hlo : j - 1 ≤ P.block x := by
        rw [← P.block_anchor (j - 1)]
        exact P.block_mono (h x hx)
      omega
    obtain ⟨x, hx, hlt⟩ := hx
    refine ⟨j, r, r, ⟨hl, hu, hre, Or.inl ⟨x, chart_mono he hx, hlt, rfl⟩⟩,
      (mem_chart.mp hr).1, ha, ?_, hlast⟩
    rw [firstVertex, if_neg (by omega : ¬ (e.card = D - 1 ∧ lastVertex P hn e ∈ e))]
    exact hright
  · have hsub : E ⊆ Finset.Ico (P.a (j - 1)) (P.a (j + 1)) := by
      intro x hx
      have hle := hmax x hx
      have hb := (pair_near_in_chart P (mem_chart.mp hx).1 (mem_chart.mp hr).1 hle).mp
        (hnear _ (mem_chart.mp hx).2 _ (mem_chart.mp hr).2)
      have hm := P.widths.strict.monotone (show j - 1 ≤ P.block x by
        change j ≤ P.block x + 1 at hb
        omega)
      have hx' := P.lower x
      exact Finset.mem_Ico.mpr ⟨hm.trans hx', hle.trans_lt hu⟩
    have hEcard : E.card = D - 1 := (chart_card hn' hwin).trans hcard
    let u := if P.a j ∈ E then P.a j else r
    refine ⟨j, r, u, ⟨hl, hu, hre, Or.inr ⟨E, chart_mono he, hEcard, hr, hmax, hsub, rfl⟩⟩,
      ?_, ha, ?_, hlast⟩
    · dsimp [u]
      split <;> first | exact ha | exact (mem_chart.mp hr).1
    · by_cases hm : P.a j ∈ E
      · have hm' := hanchor.mp hm
        rw [firstVertex, if_pos ⟨hcard, hm'⟩, hlast]
        simp [u, hm]
      · have hm' : lastVertex P hn e ∉ e := fun h => hm (hanchor.mpr h)
        rw [firstVertex, if_neg (fun h => hm' h.2), hright]
        simp [u, hm]

/-- The union of all values of a generator selection. -/
def row (P : Profile D n) (pick : Finset (Fin (n + 1)) → Fin (n + 1))
    (s : Finset (Fin (n + 1))) : Finset (Fin (n + 1)) :=
  (s.powerset.filter (IsGenerator P)).image pick

theorem row_mono (P : Profile D n) (pick : Finset (Fin (n + 1)) → Fin (n + 1)) :
    Monotone (row P pick) := by
  intro s t h v hv
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨hes, hg⟩ := Finset.mem_filter.mp he
  exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hes).trans h), hg⟩, rfl⟩

theorem row_nonempty (P : Profile D n) (hD : 5 ≤ D)
    (pick : Finset (Fin (n + 1)) → Fin (n + 1))
    {s : Finset (Fin (n + 1))} (hs : s ∈ cyclicStacked D n) (hout : s ∉ smallComplex P) :
    (row P pick s).Nonempty := by
  obtain ⟨e, he, hg⟩ := generator_exists P hD hs hout
  exact ⟨pick e, Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr he, hg⟩, rfl⟩⟩

theorem firstRow_subset (P : Profile D n) (hn : 2 * D < n)
    (s : Finset (Fin (n + 1))) : row P (firstVertex P hn) s ⊆ s := by
  intro v hv
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
  exact (Finset.mem_powerset.mp (Finset.mem_filter.mp he).1)
    (first_mem P hn (Finset.mem_filter.mp he).2.1)

/-- Both rows land in old faces, with the last row lying in the anchor cycle. -/
theorem rows_land (P : Profile D n) (hD : 5 ≤ D) (hn : 2 * D < n)
    {s : Finset (Fin (n + 1))} (hs : s ∈ cyclicStacked D n) (hout : s ∉ smallComplex P) :
    row P (firstVertex P hn) s ∪ row P (lastVertex P hn) s ∈ cyclicStacked D n ∧
      row P (lastVertex P hn) s ∈ anchorCycle P := by
  let A := row P (firstVertex P hn) s
  let B := row P (lastVertex P hn) s
  obtain ⟨_, i, d, hsub⟩ := mem_cyclicStacked.mp hs
  let p := i.val
  have hi : Fin.ofNat n p = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hwin : s ⊆ window D (Fin.ofNat n p) := by
    rw [hi]
    exact hsub.trans (Finset.erase_subset _ _)
  have hn' : D < n := by omega
  have hrow (v : Fin (n + 1)) (hv : v ∈ A ∪ B) :
      ∃ j r u, Generator D P.a (chart D p s) j r u ∧
        u ∈ Finset.Icc p (p + D) ∧ P.a j ∈ Finset.Icc p (p + D) ∧
        (v = label n u ∨ v = label n (P.a j)) := by
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hes, hg⟩ := Finset.mem_filter.mp he
      obtain ⟨j, r, u, hG, hu, ha, hA, _⟩ :=
        generator_chart P hD hn hwin (Finset.mem_powerset.mp hes) hg
      exact ⟨j, r, u, hG, hu, ha, Or.inl hA⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hes, hg⟩ := Finset.mem_filter.mp he
      obtain ⟨j, r, u, hG, hu, ha, _, hB⟩ :=
        generator_chart P hD hn hwin (Finset.mem_powerset.mp hes) hg
      exact ⟨j, r, u, hG, hu, ha, Or.inr hB⟩
  have hsupport : A ∪ B ⊆ window D (Fin.ofNat n p) := by
    intro v hv
    obtain ⟨j, r, u, hg, hu, ha, hv'⟩ := hrow v hv
    rcases hv' with rfl | rfl
    · exact label_mem_window hu hn'
    · exact label_mem_window ha hn'
  let S := chart D p (A ∪ B)
  let T := chart D p B
  have hS : ∀ z ∈ S, ∃ j r u, Generator D P.a (chart D p s) j r u ∧
      (z = u ∨ z = P.a j) := by
    intro z hz
    obtain ⟨j, r, u, hg, hu, ha, he⟩ := hrow _ (mem_chart.mp hz).2
    refine ⟨j, r, u, hg, ?_⟩
    rcases he with he | he
    · exact Or.inl (label_injective_on hn' (mem_chart.mp hz).1 hu he)
    · exact Or.inr (label_injective_on hn' (mem_chart.mp hz).1 ha he)
  have hT : ∀ z ∈ T, ∃ j r u, Generator D P.a (chart D p s) j r u ∧ z = P.a j := by
    intro z hz
    obtain ⟨e, he, hval⟩ := Finset.mem_image.mp (mem_chart.mp hz).2
    obtain ⟨hes, hg⟩ := Finset.mem_filter.mp he
    obtain ⟨j, r, u, hG, _, ha, _, hB⟩ :=
      generator_chart P hD hn hwin (Finset.mem_powerset.mp hes) hg
    exact ⟨j, r, u, hG, label_injective_on hn' (mem_chart.mp hz).1 ha (hval.symm.trans hB)⟩
  have hlocal := facet_local_support hD P.widths (F := chart D p s)
    (S := S) (B := T) (fun _ hx => (mem_chart.mp hx).1)
    (P.lower p) (P.upper p) (P.lower (p+D)) (P.upper (p+D)) hS hT
  have hB : B.Nonempty := row_nonempty P hD _ hs hout
  have hcard := hlocal.2.1
  change (chart D p (A∪B)).card ≤ D - 1 at hcard
  rw [chart_card hn' hsupport] at hcard
  refine ⟨face_of_small_window (by omega) hn'
    (hB.mono Finset.subset_union_right) hcard hsupport, hB, P.block (p+D) - 1, ?_⟩
  have hc : 1 ≤ P.block (p+D) := by
    have hh := window_blocks P.widths (P.lower p) (P.upper p) (P.lower (p+D)) (P.upper (p+D))
    omega
  have himage := chart_image hn' (Finset.Subset.trans Finset.subset_union_right hsupport)
  intro v hv
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ T, label n z = v :=
    Finset.mem_image.mp (by change v ∈ (chart D p B).image _; rwa [himage])
  have hz' := hlocal.2.2 hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
  rcases hz' with rfl | rfl
  · simp [anchorEdge]
  · simp [anchorEdge, show P.block (p + D) - 1 + 1 = P.block (p + D) by omega]

end

run_cmd do
  for decl in [``IsGenerator, ``generator_exists, ``rightVertex, ``lastVertex, ``firstVertex, ``generator_chart, ``row, ``row_mono, ``row_nonempty, ``firstRow_subset, ``rows_land] do
    let axioms ← Lean.collectAxioms decl
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axioms for {decl}: {axioms}"

end D5.S3.Topology.StableCategory.JoinAttachments.CyclicStackedBlockFence
