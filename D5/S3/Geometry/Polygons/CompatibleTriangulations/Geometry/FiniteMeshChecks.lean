/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/FiniteMeshChecks
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Finite mesh checks for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.MeshCertificates
import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.SignTable

namespace CompatibleTriangulations

open Set

namespace FiniteMeshChecks

abbrev Face (I : Type) := Finset I
abbrev Faces (I : Type) := Finset (Face I)

def labels {I : Type} (faces : Faces I) : Set (Set I) :=
  {S | ∃ F ∈ faces, (↑F : Set I) = S}

theorem labels_insert {I : Type} [DecidableEq I] (S : Face I) (T : Faces I) :
    labels (insert S T) = insert (↑S : Set I) (labels T) := by
  ext U
  simp only [labels, mem_ofPred_eq, Finset.mem_insert, or_and_right, exists_or,
    mem_insert_iff, eq_comm, exists_eq_left']

theorem labels_absent {I : Type} {S : Face I} {T : Faces I}
    (h : S ∉ T) : (↑S : Set I) ∉ labels T := by
  rintro ⟨F,hF,hEq⟩
  exact h ((Finset.coe_injective hEq) ▸ hF)

theorem labels_single {I : Type} (F : Face I) :
    labels {F} = {(↑F : Set I)} := by
  ext U
  simp only [labels, mem_ofPred_eq, Finset.mem_singleton, mem_singleton_iff, eq_comm, exists_eq_left']

abbrev Positive (I : Type) := I → I → I → Bool

def Matches {I : Type} (p : I → CTPoint) (s : Positive I) : Prop :=
  ∀ i j k, i ≠ j → j ≠ k → k ≠ i →
    (s i j k = true ↔ 0 < ctDet (p i) (p j) (p k))

theorem turned_negative {I : Type} {p : I → CTPoint} {s : Positive I}
    (hp : ctGeneral p) (hm : Matches p s) {a b c : I}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (h : s a b c = false) :
    ctDet (p a) (p b) (p c) < 0 := by
  have hn := hp.2 a b c hab hbc hca
  exact lt_of_le_of_ne (le_of_not_gt fun pos => Bool.false_ne_true (h.symm.trans
    ((hm a b c hab hbc hca).mpr pos))) hn

def tripleDistinct {I : Type} [DecidableEq I] (a b c : I) : Bool :=
  decide (a ≠ b ∧ b ≠ c ∧ c ≠ a)

def onLeft {I : Type} [DecidableEq I] (s : Positive I) (a b c : I) : Bool :=
  decide (c = a ∨ c = b) || s a b c

def onRight {I : Type} [DecidableEq I] (s : Positive I) (a b c : I) : Bool :=
  decide (c = a ∨ c = b) || !(s a b c)

theorem onLeft_sound {I : Type} [DecidableEq I] {p : I → CTPoint}
    {s : Positive I} (hm : Matches p s) {a b c : I} (hab : a ≠ b)
    (h : onLeft s a b c = true) : 0 ≤ ctDet (p a) (p b) (p c) := by
  by_cases hac : c = a
  · subst c
    simp [ctDet]
  by_cases hbc : c = b
  · subst c
    have hz : ctDet (p a) (p b) (p b) = 0 := by unfold ctDet; ring
    rw [hz]
  have hpos : s a b c = true := by simpa [onLeft,hac,hbc] using h
  exact ((hm a b c hab (fun e => hbc e.symm) hac).mp hpos).le

theorem onRight_sound {I : Type} [DecidableEq I] {p : I → CTPoint}
    {s : Positive I} (hm : Matches p s) {a b c : I} (hab : a ≠ b)
    (h : onRight s a b c = true) : ctDet (p a) (p b) (p c) ≤ 0 := by
  by_cases hac : c = a
  · subst c
    simp [ctDet]
  by_cases hbc : c = b
  · subst c
    have hz : ctDet (p a) (p b) (p b) = 0 := by unfold ctDet; ring
    rw [hz]
  have hneg : s a b c = false := by simpa [onRight,hac,hbc] using h
  exact le_of_not_gt fun e => Bool.false_ne_true (hneg.symm.trans
    ((hm a b c hab (fun e => hbc e.symm) hac).mpr e))

theorem inside_sound {I : Type} {p : I → CTPoint} {s : Positive I}
    (hp : ctGeneral p) (hm : Matches p s) {a b c d : I}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c)
    (h₁ : s a b d = s a b c) (h₂ : s b c d = s a b c) (h₃ : s c a d = s a b c) :
    p d ∈ ctArea p ({a,b,c} : Set I) := by
  rw [ctArea_face_triangle,
    inTriangle_iff_oriented_sides _ _ _ _ (hp.2 a b c hab hbc hca)]
  cases he : s a b c
  · have h := turned_negative hp hm hab hbc hca he
    have nonneg (x : ℝ) (hx : x < 0) :
        0 ≤ x / ctDet (p a) (p b) (p c) :=
      (le_div_iff_of_neg h).mpr (by simpa using hx.le)
    exact ⟨nonneg _ (turned_negative hp hm hbc hdc.symm hdb (h₂.trans he)),
      nonneg _ (turned_negative hp hm hca hda.symm hdc (h₃.trans he)),
      nonneg _ (turned_negative hp hm hab hdb.symm hda (h₁.trans he))⟩
  · have h := (hm a b c hab hbc hca).mp he
    exact ⟨div_nonneg ((hm b c d hbc hdc.symm hdb).mp (h₂.trans he)).le h.le,
      div_nonneg ((hm c a d hca hda.symm hdc).mp (h₃.trans he)).le h.le,
      div_nonneg ((hm a b d hab hdb.symm hda).mp (h₁.trans he)).le h.le⟩

theorem crossing_sound {I : Type} {p : I → CTPoint} {s : Positive I}
    (hp : ctGeneral p) (hm : Matches p s) {a b c d : I}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h₁ : s a c b ≠ s a c d) (h₂ : s b d a ≠ s b d c) :
    (openSegment ℝ (p a) (p c) ∩ openSegment ℝ (p b) (p d)).Nonempty := by
  have product {i j k l : I} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
      (hjl : j ≠ l) (hli : l ≠ i) (h : s i j k ≠ s i j l) :
      ctDet (p i) (p j) (p k) * ctDet (p i) (p j) (p l) < 0 := by
    cases hk : s i j k <;> cases hl : s i j l
    · exact (h (hk.trans hl.symm)).elim
    · exact mul_neg_of_neg_of_pos (turned_negative hp hm hij hjk hki hk)
        ((hm i j l hij hjl hli).mp hl)
    · exact mul_neg_of_pos_of_neg ((hm i j k hij hjk hki).mp hk)
        (turned_negative hp hm hij hjl hli hl)
    · exact (h (hk.trans hl.symm)).elim
  exact (openSegment_crossing_iff_opposite_sides _ _ _ _ (hp.2 a c b hac hbc.symm hab.symm)
    (hp.2 b d a hbd had.symm hab)).mpr
      ⟨product hac hbc.symm hab.symm hcd had.symm h₁,
       product hbd had.symm hab hcd.symm hbc.symm h₂⟩

end FiniteMeshChecks

end CompatibleTriangulations
