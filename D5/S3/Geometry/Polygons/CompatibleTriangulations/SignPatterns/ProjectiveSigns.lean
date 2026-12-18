/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/ProjectiveSigns
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Projective signs for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.SignTable

namespace CompatibleTriangulations

open Set

namespace PackedSignSearch

private def displacement (o z : CTPoint) : ℝ := z.1-o.1

private noncomputable def slopeFrom (o z : CTPoint) : ℝ := (z.2-o.2) / displacement o z

private noncomputable def projected (o z : CTPoint) : CTPoint :=
  (slopeFrom o z, 1 / displacement o z)

private theorem slope_det (o a b : CTPoint)
    (ha : displacement o a ≠ 0) (hb : displacement o b ≠ 0) :
    displacement o a * displacement o b * (slopeFrom o b - slopeFrom o a) =
      ctDet o a b := by
  unfold slopeFrom
  field_simp [ha,hb]
  unfold displacement ctDet
  ring

private theorem projected_det (o a b c : CTPoint)
    (ha : displacement o a ≠ 0) (hb : displacement o b ≠ 0)
    (hc : displacement o c ≠ 0) :
    displacement o a * displacement o b * displacement o c *
      ctDet (projected o a) (projected o b) (projected o c) = ctDet a b c := by
  unfold projected ctDet slopeFrom
  dsimp only
  field_simp [ha,hb,hc]
  unfold displacement
  ring

theorem has_normalized_signotope {n : Nat} {p : Fin (n+1) → CTPoint}
    (hp : ctGeneral p) (hx : StrictMono (fun i => (p i).1)) :
    ∃ e : Equiv.Perm (Fin (n+1)),
      validSignTable (coordinatesSignTable (p ∘ e)) ∧
      ∀ b c, 0 < b → b < c → coordinatesSignTable (p ∘ e) 0 b c = true := by
  let o := p 0
  let weight (i : Fin n) := displacement o (p i.succ)
  let angle (i : Fin n) := slopeFrom o (p i.succ)
  have weight_pos (i : Fin n) : 0 < weight i := sub_pos.mpr (hx (Fin.succ_pos _))
  have angle_inj : Function.Injective angle := by
    intro i j he
    by_contra hn
    have hh := slope_det o (p i.succ) (p j.succ)
      (weight_pos i).ne' (weight_pos j).ne'
    change weight i * weight j * (angle j-angle i) = _ at hh
    rw [he,sub_self,mul_zero] at hh
    exact hp.2 0 i.succ j.succ (Fin.succ_ne_zero _).symm
      (fun h => hn (Fin.succ_injective _ h)) (Fin.succ_ne_zero _) hh.symm
  let s := Tuple.sort angle
  have sorted : StrictMono (angle ∘ s) :=
    (Tuple.monotone_sort angle).strictMono_of_injective (angle_inj.comp s.injective)
  let order : Fin (n+1) → Fin (n+1) := Fin.cons 0 (Fin.succ ∘ s)
  have order_inj : Function.Injective order := by
    intro i j he
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · exact (Fin.succ_ne_zero _ he.symm).elim
    · exact (Fin.succ_ne_zero _ he).elim
    · exact congrArg Fin.succ (s.injective (Fin.succ_injective _ he))
  let e := Equiv.ofBijective order ⟨order_inj,Finite.surjective_of_injective order_inj⟩
  have same_zero : e 0 = 0 := rfl
  have same_succ (i : Fin n) : e i.succ = (s i).succ := rfl
  have pivot (i j : Fin n) (hij : i < j) :
      0 < ctDet (p (e 0)) (p (e i.succ)) (p (e j.succ)) := by
    rw [same_zero,same_succ,same_succ]
    have hdet := slope_det o (p (s i).succ) (p (s j).succ)
      (weight_pos (s i)).ne' (weight_pos (s j)).ne'
    rw [← hdet]
    exact mul_pos (mul_pos (weight_pos _) (weight_pos _)) (sub_pos.mpr (sorted hij))
  have on_pivot (b c : Fin (n+1)) (hb : 0 < b) (hbc : b < c) :
      coordinatesSignTable (p ∘ e) 0 b c = true := by
    cases b using Fin.cases
    · exact (lt_irrefl _ hb).elim
    case succ i =>
      cases c using Fin.cases
      · exact (Fin.not_lt_zero _ hbc).elim
      case succ j =>
        exact decide_eq_true (pivot i j (Fin.succ_lt_succ_iff.mp hbc))
  refine ⟨e, ?_, on_pivot⟩
  intro a b c d hab hbc hcd
  cases a using Fin.cases
  · rw [on_pivot b c hab hbc, on_pivot b d hab (hbc.trans hcd),
      on_pivot c d (hab.trans hbc) hcd]
    cases coordinatesSignTable (p ∘ e) b c d <;> decide
  case succ i =>
    have hUnder (a b c : Fin n) :
        (0 < ctDet (p (e a.succ)) (p (e b.succ)) (p (e c.succ))) ↔
        (0 < ctDet (projected o (p (s a).succ)) (projected o (p (s b).succ))
          (projected o (p (s c).succ))) := by
      rw [same_succ,same_succ,same_succ]
      rw [← projected_det o (p (s a).succ) (p (s b).succ) (p (s c).succ)
        (weight_pos (s a)).ne' (weight_pos (s b)).ne' (weight_pos (s c)).ne']
      exact mul_pos_iff_of_pos_left (mul_pos (mul_pos (weight_pos _) (weight_pos _)) (weight_pos _))
    have projectedGeneral : ctGeneral (fun i : Fin n => projected o (p (s i).succ)) := by
      refine ⟨fun i j h => sorted.injective (congrArg Prod.fst h), ?_⟩
      intro a b c hab hbc hca hz
      have nozero := hp.2 (s a).succ (s b).succ (s c).succ
        (fun h => hab (s.injective (Fin.succ_injective _ h)))
        (fun h => hbc (s.injective (Fin.succ_injective _ h)))
        (fun h => hca (s.injective (Fin.succ_injective _ h)))
      apply nozero
      rw [← projected_det o _ _ _ (weight_pos (s a)).ne' (weight_pos (s b)).ne'
        (weight_pos (s c)).ne', hz, mul_zero]
    have code (a b c : Fin n) :
        coordinatesSignTable (p ∘ e) a.succ b.succ c.succ =
          coordinatesSignTable (fun i : Fin n => projected o (p (s i).succ)) a b c :=
      decide_eq_decide.mpr (hUnder a b c)
    cases b using Fin.cases
    · exact (Fin.not_lt_zero _ hab).elim
    case succ j =>
      cases c using Fin.cases
      · exact (Fin.not_lt_zero _ hbc).elim
      case succ k =>
        cases d using Fin.cases
        · exact (Fin.not_lt_zero _ hcd).elim
        case succ l =>
          simp only [code]
          exact coordinatesSignTable_valid projectedGeneral sorted i j k l
            (Fin.succ_lt_succ_iff.mp hab) (Fin.succ_lt_succ_iff.mp hbc) (Fin.succ_lt_succ_iff.mp hcd)

end PackedSignSearch

end CompatibleTriangulations
