/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/FullOrderType
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Full order type for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.CensusSearch

namespace CompatibleTriangulations

private theorem det_swap_first (a b c : CTPoint) :
    ctDet b a c = -ctDet a b c := by
  unfold ctDet
  ring

private theorem det_swap_last (a b c : CTPoint) :
    ctDet a c b = -ctDet a b c := by
  unfold ctDet
  ring

private theorem det_repeat_last (a b : CTPoint) : ctDet a b b = 0 := by
  unfold ctDet
  ring

private theorem signs_of_positive_iff {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : 0 < u ↔ 0 < v) : (0 < u ↔ 0 < v) ∧ (u < 0 ↔ v < 0) := by
  refine ⟨h, ?_⟩
  constructor
  · intro hut
    exact lt_of_le_of_ne (le_of_not_gt (fun hvt => (not_lt_of_ge hut.le) (h.mpr hvt))) hv
  · intro hvt
    exact lt_of_le_of_ne (le_of_not_gt (fun hut => (not_lt_of_ge hvt.le) (h.mp hut))) hu

/-- Increasing triples determine the signs on every ordered triple under general position. -/
theorem ctSameOrderType_of_increasing {n : ℕ} {p q : Fin n → CTPoint}
    (hp : ctGeneral p) (hq : ctGeneral q)
    (hs : ∀ a b c, a < b → b < c →
      (0 < ctDet (p a) (p b) (p c) ↔ 0 < ctDet (q a) (q b) (q c))) :
    ctSameOrderType p q := by
  let good (a b c : Fin n) : Prop :=
    (0 < ctDet (p a) (p b) (p c) ↔ 0 < ctDet (q a) (q b) (q c)) ∧
    (ctDet (p a) (p b) (p c) < 0 ↔ ctDet (q a) (q b) (q c) < 0)
  have increasing {a b c : Fin n} (hab : a < b) (hbc : b < c) : good a b c :=
    signs_of_positive_iff (hp.2 _ _ _ hab.ne hbc.ne (hab.trans hbc).ne.symm)
      (hq.2 _ _ _ hab.ne hbc.ne (hab.trans hbc).ne.symm) (hs a b c hab hbc)
  have swapFirst {a b c : Fin n} (h : good a b c) : good b a c := by
    unfold good at h ⊢
    rw [det_swap_first (p a), det_swap_first (q a)]
    simpa only [neg_pos, neg_lt_zero] using And.intro h.2 h.1
  have swapLast {a b c : Fin n} (h : good a b c) : good a c b := by
    unfold good at h ⊢
    rw [det_swap_last (p a) (p b), det_swap_last (q a) (q b)]
    simpa only [neg_pos, neg_lt_zero] using And.intro h.2 h.1
  intro a b c
  change good a b c
  rcases lt_trichotomy a b with hab | rfl | hba
  · rcases lt_trichotomy b c with hbc | rfl | hcb
    · exact increasing hab hbc
    · exact ⟨by rw [det_repeat_last, det_repeat_last], by rw [det_repeat_last, det_repeat_last]⟩
    · rcases lt_trichotomy a c with hac | rfl | hca
      · exact swapLast (increasing hac hcb)
      · simp [good, ctDet]
      · exact swapLast (swapFirst (increasing hca hab))
  · simp [good, ctDet]
  · rcases lt_trichotomy a c with hac | rfl | hca
    · exact swapFirst (increasing hba hac)
    · simp [good, ctDet]
    · rcases lt_trichotomy b c with hbc | rfl | hcb
      · exact swapFirst (swapLast (increasing hbc hca))
      · exact ⟨by rw [det_repeat_last, det_repeat_last], by rw [det_repeat_last, det_repeat_last]⟩
      · exact swapFirst (swapLast (swapFirst (increasing hcb hba)))

theorem ctSameOrderType_of_same_enumerated_leaf {n : ℕ} {p q : Fin n → CTPoint}
    (hp : ctGeneral p) (hq : ctGeneral q) (leaf : FiniteAssignments.PartialTable (SignKey n))
    (hpl : ∀ a b c, a < b → b < c → leaf (a,b,c) = some (coordinatesSignTable p a b c))
    (hql : ∀ a b c, a < b → b < c → leaf (a,b,c) = some (coordinatesSignTable q a b c)) :
    ctSameOrderType p q := by
  apply ctSameOrderType_of_increasing hp hq
  intro a b c hab hbc
  have h := Option.some.inj ((hpl a b c hab hbc).symm.trans (hql a b c hab hbc))
  unfold coordinatesSignTable at h
  exact decide_eq_decide.mp h

end CompatibleTriangulations
