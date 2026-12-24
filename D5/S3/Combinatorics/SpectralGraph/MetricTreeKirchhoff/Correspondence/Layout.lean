/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Correspondence/Layout
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Layout. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Extrema.Realization
import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.VertexConditions

noncomputable section
open Set
namespace Pineda42339

/-- The distinct component identities carried by each ordered attachment.
Equal lengths retain their independent labels. -/
inductive LayoutLabels (C : Type*) (len : C → ℝ) : List Attachment → Type _
  | nil : LayoutLabels C len []
  | cons (g : ℝ) (cs : List C) {xs : List Attachment} (tail : LayoutLabels C len xs) :
      LayoutLabels C len ((g, cs.map len) :: xs)

namespace LayoutLabels
variable {C : Type*} {len coord : C → ℝ} {last : ℝ} {xs : List Attachment}

def components : {xs : List Attachment} → LayoutLabels C len xs → List C
  | _, .nil => []
  | _, .cons _ cs tail => cs ++ tail.components

/-- Absolute attachment coordinates in the original spine. -/
def located (coord : C → ℝ) : {xs : List Attachment} → LayoutLabels C len xs → ℝ → Prop
  | _, .nil, _ => True
  | _, .cons g cs tail, start =>
    (∀ c ∈ cs, coord c = start + g) ∧ tail.located coord (start + g)

def tag : {xs : List Attachment} → LayoutLabels C len xs → ModePoint last xs → Option C
  | _, _, .spine _ => none
  | _, .cons _ cs _, .pendant _ i _ _ => some (cs[i.val]'(by simpa using i.isLt))
  | _, .cons _ _ tail, .later p => tail.tag p

theorem tag_none_iff (A : LayoutLabels C len xs) (p : ModePoint last xs) :
    A.tag p = none ↔ p.pendantIndex = none := by
  induction p with
  | spine p => simp [tag, ModePoint.pendantIndex]
  | pendant hg i t ht => cases A; simp [tag, ModePoint.pendantIndex]
  | later p ih =>
    cases A with
    | cons g cs tail =>
      simp only [tag, ModePoint.pendantIndex, Option.map_eq_none_iff]
      exact ih tail

theorem tag_mem (A : LayoutLabels C len xs) (p : ModePoint last xs) {c : C}
    (h : A.tag p = some c) : c ∈ A.components := by
  induction p with
  | spine p => simp [tag] at h
  | pendant hg i t ht =>
    cases A with
    | cons g cs tail =>
      have he := Option.some.inj h
      rw [← he]
      exact List.mem_append_left _ (List.getElem_mem _)
  | later p ih =>
    cases A with
    | cons g cs tail => exact List.mem_append_right _ (ih tail h)

theorem tag_geometry {start : ℝ} (A : LayoutLabels C len xs) (hA : A.located coord start)
    (p : ModePoint last xs) {c : C} (h : A.tag p = some c) :
    coord c = start + p.position ∧ p.depth ∈ Icc 0 (len c) := by
  induction p generalizing start with
  | spine p => simp [tag] at h
  | pendant hg i t ht =>
    cases A with
    | cons g cs tail =>
      have he : cs[i.val]'(by simpa using i.isLt) = c := Option.some.inj h
      subst c
      refine ⟨hA.1 _ (List.getElem_mem _), ?_⟩
      simpa [ModePoint.depth, ModePoint.pendantData, List.getElem_map] using ht
  | later p ih =>
    cases A with
    | cons g cs tail =>
      have he := ih tail hA.2 h
      exact ⟨by change coord c = start + (_ + p.position); linarith [he.1], he.2⟩

theorem tag_none_depth (A : LayoutLabels C len xs) (p : ModePoint last xs)
    (h : A.tag p = none) : p.depth = 0 := by
  induction p with
  | spine p => rfl
  | pendant hg i t ht => cases A; simp [tag] at h
  | later p ih => cases A; exact ih _ h

theorem index_eq_iff_tag_eq (A : LayoutLabels C len xs) (hn : A.components.Nodup)
    (p q : ModePoint last xs) : p.pendantIndex = q.pendantIndex ↔ A.tag p = A.tag q := by
  induction A with
  | nil =>
    cases p with
    | spine p => cases q; simp [tag, ModePoint.pendantIndex]
  | @cons g cs xs tail ih =>
    have hn' := List.nodup_append.mp hn
    cases p with
    | spine p =>
      cases q with
      | spine q => simp [tag, ModePoint.pendantIndex]
      | pendant hg i t ht => simp [tag, ModePoint.pendantIndex]
      | later q => simpa [tag, ModePoint.pendantIndex, eq_comm] using tail.tag_none_iff q |>.symm
    | pendant hg i t ht =>
      cases q with
      | spine q => simp [tag, ModePoint.pendantIndex]
      | pendant hg' j u hu =>
        simp only [tag, ModePoint.pendantIndex, Option.some.injEq, Prod.mk.injEq, true_and]
        constructor
        · intro e
          exact hn'.1.getElem_inj_iff.mpr e
        · intro e
          exact hn'.1.getElem_inj_iff.mp e
      | later q =>
        constructor
        · intro h
          cases hq : q.pendantIndex <;> simp [ModePoint.pendantIndex, hq] at h
        · intro h
          cases hq : tail.tag q with
          | none => simp [tag, hq] at h
          | some c =>
            have he : cs[i.val]'(by simpa using i.isLt) = c := Option.some.inj (by simpa [tag, hq] using h)
            exact (hn'.2.2 _ (List.getElem_mem _) c (tail.tag_mem q hq) he).elim
    | later p =>
      cases q with
      | spine q => simpa [tag, ModePoint.pendantIndex] using tail.tag_none_iff p |>.symm
      | pendant hg j u hu =>
        constructor
        · intro h
          cases hp : p.pendantIndex <;> simp [ModePoint.pendantIndex, hp] at h
        · intro h
          cases hp : tail.tag p with
          | none => simp [tag, hp] at h
          | some c =>
            have he : cs[j.val]'(by simpa using j.isLt) = c := Option.some.inj (by simpa [tag, hp] using h.symm)
            exact (hn'.2.2 _ (List.getElem_mem _) c (tail.tag_mem p hp) he).elim
      | later q =>
        simp only [tag, ModePoint.pendantIndex]
        rw [← ih hn'.2.1]
        constructor
        · intro h
          cases hp : p.pendantIndex <;> cases hq : q.pendantIndex <;> simp_all [Prod.ext_iff]
        · intro h
          rw [h]

end LayoutLabels
end Pineda42339
