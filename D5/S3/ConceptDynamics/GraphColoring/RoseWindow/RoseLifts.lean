/- GID: D5/S3/ConceptDynamics/GraphColoring/RoseWindow/RoseLifts
   generality: G
   mirror-B: none(waiver:explained-by-rozman-self-reverse-blueprint)
   mirror-E: none(waiver:unbounded-constructive-proof)
   anchors: []
   utility: none
   digest: Supporting results for the self-reverse distance magic obstruction for Rose window graphs. -/

import D5.S3.ConceptDynamics.GraphColoring.RoseWindow.RoseQuotient
import D5.S3.ConceptDynamics.GraphColoring.RoseWindow.RoseNormalForm
import Mathlib.GroupTheory.Coset.Card

namespace Rozman

section
variable {t : ℕ} {ε : ℤ} (hc : ε * (t : ℤ) ≡ 1 [ZMOD 4])

def liftToFibre {a s : ZMod (N t)} (g : Aut (rose a s)) (h : Aut Q)
    (he : ∀ x, project (g.val x) = h.val (project x)) :
    FibreAut (rose a s) (project (t := t)) :=
  ⟨g, fun x y => by rw [he, he, h.val.injective.eq_iff]⟩

theorem liftToFibre_descends [NeZero t] {a s : ZMod (N t)}
    (ha : index24 t a = 16) (hs : index24 t s = 19)
    (g : Aut (rose a s)) (h : Aut Q) (he : ∀ x, project (g.val x) = h.val (project x)) :
    roseDescent ha hs (liftToFibre g h he) = h := by
  apply Subtype.ext
  apply Equiv.ext
  intro v
  obtain ⟨x, rfl⟩ := project_surjective t v
  exact (descend_apply (project_isCover ha hs) _ x).trans (he x)

private theorem project_rotation (r : ZMod (N t)) (x : Vertex (N t)) :
    project ((rotation (a := a t ε) (s := s t ε) r).val x) =
      (rotation (a := (16 : ZMod 24)) (s := 19) (index24 t r)).val (project x) := by
  change (x.1, index24 t (x.2 + r)) = (x.1, index24 t x.2 + index24 t r)
  rw [map_add]

include hc in
private theorem project_reflection (x : Vertex (N t)) :
    project ((reflection (a t ε) (s t ε)).val x) = (reflection 16 19).val (project x) := by
  rcases x with ⟨d, i⟩
  change project (reflectionMap (a t ε) (d, i)) = reflectionMap 16 (project (d, i))
  cases d <;> simp [project, reflectionMap, a_mod24 hc]

private theorem project_exchange (x : Vertex (N t)) :
    project ((exchange (a t ε) (s t ε) (s_square hc) (s_mul_a hc)).val x) =
      qExchange.val (project x) := by
  change project (exchangeMap (s t ε) x) = exchangeMap 19 (project x)
  simp [project, exchangeMap, s_mod24 hc]

private theorem dvd_N_three (t : ℕ) : 3 ∣ N t :=
  dvd_trans (by decide : 3 ∣ 24) (dvd_mul_right 24 t)

private theorem project_index3 (x : ZMod (N t)) :
    index3 (by decide : 3 ∣ 24) (index24 t x) = index3 (dvd_N_three t) x := by
  exact DFunLike.congr_fun (ZMod.castHom_comp (by decide : 3 ∣ 24) (dvd_mul_right 24 t)) x

private theorem q_mod3 : index3 (dvd_N_three t) (q t ε) = 0 := by
  unfold q
  rw [map_intCast]
  push_cast
  rw [show (6 : ZMod 3) = 0 by decide, zero_mul, zero_mul]

include hc in
private theorem project_sigma (x : Vertex (N t)) :
    project ((sigma (dvd_N_three t) (q t ε) q_mod3 (q_four t ε)).val x) =
      qSigma.val (project x) := by
  rcases x with ⟨d, i⟩
  have h := project_index3 i
  change project (sigmaMap (dvd_N_three t) (q t ε) (d, i)) =
    sigmaMap (by decide : 3 ∣ 24) 6 (project (d, i))
  cases d <;> simp only [sigmaMap, project, h,
    Bool.false_eq_true, ite_false, ite_true]
  all_goals
    split
    · simp
    · split <;> simp [q_mod24 hc, map_sub, map_add, map_mul, map_ofNat]

def generatorLift : Generator → FibreAut (rose (a t ε) (s t ε)) (project (t := t))
  | .rotate => liftToFibre (rotation 1) (qGenerator .rotate) fun x => by
      simpa only [map_one, qGenerator] using project_rotation (ε := ε) 1 x
  | .reflect => liftToFibre _ _ (project_reflection hc)
  | .sigma => liftToFibre _ _ (project_sigma hc)
  | .exchange => liftToFibre _ _ (project_exchange hc)

theorem generatorLift_descends [NeZero t] (j : Generator) :
    roseDescent (a_mod24 hc) (s_mod24 hc) (generatorLift hc j) = qGenerator j := by
  cases j
  · apply liftToFibre_descends
    intro x
    simpa only [map_one, qGenerator] using project_rotation (ε := ε) 1 x
  · exact liftToFibre_descends _ _ _ _ (project_reflection hc)
  · exact liftToFibre_descends _ _ _ _ (project_sigma hc)
  · exact liftToFibre_descends _ _ _ _ (project_exchange hc)

private def moveLift (v : QV) : FibreAut (rose (a t ε) (s t ε)) (project (t := t)) :=
  fibreRotation (v.2.val : ℕ) * (if v.1 then generatorLift hc .exchange else 1)

private theorem moveLift_descends [NeZero t] (v : QV) :
    roseDescent (a_mod24 hc) (s_mod24 hc) (moveLift hc v) = qMove v := by
  have h : index24 t ((v.2.val : ℕ) : ZMod (N t)) = v.2 := by
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hr : roseDescent (a_mod24 hc) (s_mod24 hc)
      (fibreRotation (v.2.val : ℕ)) = rotation v.2 := by
    apply Subtype.ext
    apply Equiv.ext
    intro y
    obtain ⟨x, rfl⟩ := project_surjective t y
    rw [roseDescent, descend_apply]
    change project ((rotation (a := a t ε) (s := s t ε) (v.2.val : ℕ)).val x) =
      (rotation (a := (16 : ZMod 24)) (s := 19) v.2).val (project x)
    simpa only [h] using project_rotation (ε := ε) (v.2.val : ℕ) x
  rcases v with ⟨d, j⟩
  cases d <;>
    simp only [moveLift, qMove, Bool.false_eq_true, ite_false, ite_true, map_mul, map_one,
      hr, generatorLift_descends hc, qGenerator]

private theorem wordLift_descends [NeZero t] (xs : List Generator) :
    roseDescent (a_mod24 hc) (s_mod24 hc) (evalWord (generatorLift hc) xs) =
      evalWord qGenerator xs := by
  induction xs with
  | nil => exact map_one _
  | cons x xs ih => simp only [evalWord, map_mul, generatorLift_descends, ih]

theorem normalized_descent_surjective [NeZero t] :
    Function.Surjective (roseDescent (a_mod24 hc) (s_mod24 hc)) := by
  intro g
  obtain ⟨v, j, rfl⟩ := quotient_exhaustion g
  refine ⟨moveLift hc v * evalWord (generatorLift hc) (rootWord j), ?_⟩
  simp only [quotientEntry, stabilizerEntry, map_mul, moveLift_descends, wordLift_descends]

end
end Rozman
