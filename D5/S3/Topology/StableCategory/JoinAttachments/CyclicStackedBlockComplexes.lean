/- GID: D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedBlockComplexes
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/JoinAttachments/CyclicStackedBlockComplexes
   mirror-E: none(waiver:no-computational-evidence)
   anchors: []
   utility: none
   digest: Small supports and anchor edges of an arbitrary periodic block profile. -/

import D5.S3.Topology.StableCategory.JoinAttachments.CyclicStackedBlockProfile

/-! The small-face subcomplex and the anchor cycle are independent of the
choice of lifted chart. -/

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.JoinAttachments.CyclicStackedBlockComplexes

open CyclicStackedBlockProfile CyclicStackedBlockLocal
open CyclicStackedWindows

variable {D n : ℕ} [NeZero n]

/-- The lift of a face to an interval of span D. -/
def chart (D : ℕ) (p : ℕ) (s : Finset (Fin (n + 1))) : Finset ℕ :=
  (Finset.Icc p (p + D)).filter fun x => label n x ∈ s

theorem mem_chart {p x : ℕ} {s : Finset (Fin (n + 1))} :
    x ∈ chart D p s ↔ x ∈ Finset.Icc p (p + D) ∧ label n x ∈ s :=
  Finset.mem_filter

theorem chart_mono {p : ℕ} {s t : Finset (Fin (n + 1))} (h : s ⊆ t) :
    chart D p s ⊆ chart D p t :=
  fun _ hx => mem_chart.mpr ⟨(mem_chart.mp hx).1, h (mem_chart.mp hx).2⟩

theorem chart_image {p : ℕ} (hn : D < n) {s : Finset (Fin (n + 1))}
    (hs : s ⊆ window D (Fin.ofNat n p)) :
    (chart D p s).image (label n) = s := by
  ext v
  constructor
  · intro hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    exact (mem_chart.mp hx).2
  · intro hv
    obtain ⟨x, hx, rfl⟩ := mem_window.mp (hs hv)
    let i := Fin.ofNat n p
    change rank i x ≤ D at hx
    have he : label n (p + rank i x) = x.castSucc := by
      rw [label_add, advance_rank]
    exact Finset.mem_image.mpr
      ⟨p + rank i x, mem_chart.mpr ⟨Finset.mem_Icc.mpr (by omega), he ▸ hv⟩, he⟩

theorem chart_card {p : ℕ} (hn : D < n) {s : Finset (Fin (n + 1))}
    (hs : s ⊆ window D (Fin.ofNat n p)) :
    (chart D p s).card = s.card := by
  have h : ((chart D p s).image (label n)).card = (chart D p s).card :=
    Finset.card_image_of_injOn (fun _ hx _ hy h =>
      label_injective_on (n := n) hn (mem_chart.mp hx).1 (mem_chart.mp hy).1 h)
  rw [chart_image hn hs] at h
  exact h.symm

theorem chart_nonempty {p : ℕ} (hn : D < n) {s : Finset (Fin (n + 1))}
    (hs : s ⊆ window D (Fin.ofNat n p)) (hne : s.Nonempty) :
    (chart D p s).Nonempty := by
  apply Finset.card_pos.mp
  rw [chart_card hn hs]
  exact Finset.card_pos.mpr hne

/-- Block residues are equal or cyclically adjacent. -/
def NearIndex (k i j : ℕ) : Prop :=
  i ≡ j [MOD k] ∨ i + 1 ≡ j [MOD k] ∨ j + 1 ≡ i [MOD k]

theorem nearIndex_symm {k i j : ℕ} (h : NearIndex k i j) : NearIndex k j i := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem nearIndex_congr {k i j i' j' : ℕ} (hi : i ≡ i' [MOD k])
    (hj : j ≡ j' [MOD k]) (h : NearIndex k i j) : NearIndex k i' j' := by
  rcases h with h | h | h
  · exact Or.inl (hi.symm.trans (h.trans hj))
  · exact Or.inr (Or.inl ((hi.symm.add_right 1).trans (h.trans hj)))
  · exact Or.inr (Or.inr ((hj.symm.add_right 1).trans (h.trans hi)))

theorem nearIndex_small {k i j : ℕ} (hk : 6 ≤ k)
    (hij : i ≤ j) (hsmall : j ≤ i + 3) :
    NearIndex k i j ↔ j ≤ i + 1 := by
  have hdelta : j - i < k := by omega
  have hdelta' : j - i + 1 < k := by omega
  have he : j = i + (j - i) := by omega
  have he' : j + 1 = i + (j - i + 1) := by omega
  constructor
  · intro h
    rcases h with h | h | h
    · have hc : i + 0 ≡ i + (j - i) [MOD k] := by simpa only [Nat.add_zero, ← he] using h
      have hm := Nat.ModEq.add_left_cancel' i hc
      change 0 % k = (j - i) % k at hm
      rw [Nat.zero_mod, Nat.mod_eq_of_lt hdelta] at hm
      omega
    · have hc : i + 1 ≡ i + (j - i) [MOD k] := by simpa only [← he] using h
      have hm := Nat.ModEq.add_left_cancel' i hc
      change 1 % k = (j - i) % k at hm
      rw [Nat.mod_eq_of_lt (by omega : 1 < k), Nat.mod_eq_of_lt hdelta] at hm
      omega
    · have hc : i + (j - i + 1) ≡ i + 0 [MOD k] := by simpa only [Nat.add_zero, ← he'] using h
      have hm := Nat.ModEq.add_left_cancel' i hc
      change (j - i + 1) % k = 0 % k at hm
      rw [Nat.mod_eq_of_lt hdelta', Nat.zero_mod] at hm
      omega
  · intro h
    have hj : j = i ∨ j = i + 1 := by omega
    rcases hj with rfl | rfl
    · exact Or.inl (Nat.ModEq.refl _)
    · exact Or.inr (Or.inl (Nat.ModEq.refl _))

def Near (P : Profile D n) (x y : Fin (n + 1)) : Prop :=
  NearIndex P.k (P.block x.val) (P.block y.val)

def AllNear (P : Profile D n) (s : Finset (Fin (n + 1))) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, Near P x y

theorem near_label (P : Profile D n) (x y : ℕ) :
    Near P (label n x) (label n y) ↔ NearIndex P.k (P.block x) (P.block y) := by
  have hx : P.block (label n x).val ≡ P.block x [MOD P.k] := P.block_mod x
  have hy : P.block (label n y).val ≡ P.block y [MOD P.k] := P.block_mod y
  exact ⟨nearIndex_congr hx hy, nearIndex_congr hx.symm hy.symm⟩

theorem index_span (P : Profile D n) {p x y : ℕ}
    (hx : x ∈ Finset.Icc p (p + D)) (hy : y ∈ Finset.Icc p (p + D)) :
    P.block x ≤ P.block y + 3 := by
  have hb := P.lower p
  have hb' := P.upper p
  have hc := P.lower (p + D)
  have hc' := P.upper (p + D)
  have hspan := window_blocks P.widths hb hb' hc hc'
  have hx' := P.block_mono (Finset.mem_Icc.mp hx).2
  have hy' := P.block_mono (Finset.mem_Icc.mp hy).1
  omega

theorem pair_near_in_chart (P : Profile D n) {p x y : ℕ}
    (hx : x ∈ Finset.Icc p (p + D)) (hy : y ∈ Finset.Icc p (p + D))
    (hxy : x ≤ y) :
    Near P (label n x) (label n y) ↔ P.block y ≤ P.block x + 1 :=
  (near_label P x y).trans
    (nearIndex_small P.six (P.block_mono hxy) (index_span P hy hx))

/-- A small support whose vertices occupy at most two consecutive blocks. -/
def smallComplex (P : Profile D n) : PreAbstractSimplicialComplex (Fin (n + 1)) where
  faces := {s | s ∈ cyclicStacked D n ∧ s.card ≤ D - 2 ∧ AllNear P s}
  isRelLowerSet_faces := by
    rintro s ⟨hs, hcard, hnear⟩
    refine ⟨(cyclicStacked D n).isRelLowerSet_faces hs |>.1, ?_⟩
    intro t hts ht
    exact ⟨(cyclicStacked D n).isRelLowerSet_faces hs |>.2 hts ht,
      (Finset.card_le_card hts).trans hcard, fun x hx y hy => hnear x (hts hx) y (hts hy)⟩

theorem smallComplex_le (P : Profile D n) : smallComplex P ≤ cyclicStacked D n :=
  fun _ h => h.1

/-- The edge between two successive anchors in the prescribed cycle. -/
def anchorEdge (P : Profile D n) (j : ℕ) : Finset (Fin (n + 1)) :=
  {label n (P.a j), label n (P.a (j + 1))}

def anchorCycle (P : Profile D n) : PreAbstractSimplicialComplex (Fin (n + 1)) where
  faces := {s | s.Nonempty ∧ ∃ j, s ⊆ anchorEdge P j}
  isRelLowerSet_faces := by
    rintro s ⟨hs, j, hsub⟩
    exact ⟨hs, fun _ ht hne => ⟨hne, j, ht.trans hsub⟩⟩

theorem anchorCycle_le (P : Profile D n) (hD : 5 ≤ D) (hn : D < n) :
    anchorCycle P ≤ cyclicStacked D n := by
  rintro s ⟨hs, j, hsub⟩
  have hp := P.widths.pairWidth j
  have hmon := P.widths.strict.monotone (show j + 1 ≤ j + 2 by omega)
  apply face_of_small_window (i := Fin.ofNat n (P.a j)) (by omega) hn hs
  · have hc := Finset.card_le_card hsub
    have hle := Finset.card_insert_le (label n (P.a j)) ({label n (P.a (j + 1))} : Finset _)
    have hone : ({label n (P.a (j + 1))} : Finset _).card = 1 := Finset.card_singleton _
    change s.card ≤ D - 1
    change s.card ≤ ({label n (P.a j), label n (P.a (j + 1))} : Finset _).card at hc
    omega
  · intro v hv
    have h := hsub hv
    simp only [anchorEdge, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact label_mem_window (p := P.a j) (Finset.mem_Icc.mpr (by omega)) hn
    · exact label_mem_window (p := P.a j) (Finset.mem_Icc.mpr (by
        have h' := P.widths.strict.monotone (show j ≤ j + 1 by omega)
        omega)) hn

/-- A lifted small face lies in an actual pair of consecutive blocks. -/
theorem near_chart_pair (P : Profile D n) {p : ℕ} (hn : D < n)
    {s : Finset (Fin (n + 1))} (hs : s ⊆ window D (Fin.ofNat n p))
    (hne : s.Nonempty) (hnear : AllNear P s) :
    ∃ j, ∀ x ∈ chart D p s, j ≤ P.block x ∧ P.block x ≤ j + 1 := by
  let T := chart D p s
  have ht := chart_nonempty hn hs hne
  let m := T.min' ht
  have hm : m ∈ T := Finset.min'_mem _ _
  refine ⟨P.block m, ?_⟩
  intro x hx
  have hmx : m ≤ x := Finset.min'_le _ _ hx
  exact ⟨P.block_mono hmx, (pair_near_in_chart P (mem_chart.mp hm).1 (mem_chart.mp hx).1 hmx).mp
    (hnear _ (mem_chart.mp hm).2 _ (mem_chart.mp hx).2)⟩

theorem fold_small (P : Profile D n) (hn : D < n)
    {s : Finset (Fin (n + 1))} (hs : s ∈ smallComplex P) :
    (s.image (fold P) ∈ anchorCycle P) ∧
      ∃ i : Fin n, ∀ x ∈ s, x ∈ window D i ∧ fold P x ∈ window D i := by
  obtain ⟨hne, i, d, hsub⟩ := mem_cyclicStacked.mp hs.1
  let p := i.val
  have hi : Fin.ofNat n p = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hwin : s ⊆ window D (Fin.ofNat n p) := by
    rw [hi]
    exact hsub.trans (Finset.erase_subset _ _)
  obtain ⟨j, hj⟩ := near_chart_pair P hn hwin hne hs.2.2
  have choose_lift {x : Fin (n + 1)} (hx : x ∈ s) :
      ∃ t ∈ chart D p s, label n t = x := Finset.mem_image.mp (by rwa [chart_image hn hwin])
  have hpair := P.widths.pairWidth j
  have hspan {t : ℕ} (ht : t ∈ chart D p s) :
      P.a j ≤ t ∧ t < P.a (j + 2) := by
    have hb := hj t ht
    have hl := P.lower t
    have hu := P.upper t
    have h1 := P.widths.strict.monotone hb.1
    have h2 := P.widths.strict.monotone (show P.block t + 1 ≤ j + 2 by omega)
    omega
  refine ⟨⟨hne.image _, j, ?_⟩, Fin.ofNat n (P.a j), ?_⟩
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨t, ht, rfl⟩ := choose_lift hx
    have hb := hj t ht
    have h : P.block t = j ∨ P.block t = j + 1 := by omega
    rw [fold_label]
    rcases h with h | h <;> simp [anchorEdge, h]
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := choose_lift hx
    have h := hspan ht
    have hb := hj t ht
    have h1 := P.widths.strict.monotone hb.1
    have h2 := P.lower t
    rw [fold_label]
    exact ⟨label_mem_window (Finset.mem_Icc.mpr (by omega)) hn,
      label_mem_window (Finset.mem_Icc.mpr (by omega)) hn⟩

run_cmd do
  for decl in [``chart, ``mem_chart, ``chart_mono, ``chart_image, ``chart_card, ``chart_nonempty, ``NearIndex, ``nearIndex_symm, ``nearIndex_congr, ``nearIndex_small, ``Near, ``AllNear, ``near_label, ``index_span, ``pair_near_in_chart, ``smallComplex, ``smallComplex_le, ``anchorEdge, ``anchorCycle, ``anchorCycle_le, ``near_chart_pair, ``fold_small] do
    let axioms ← Lean.collectAxioms decl
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axioms for {decl}: {axioms}"

end D5.S3.Topology.StableCategory.JoinAttachments.CyclicStackedBlockComplexes
