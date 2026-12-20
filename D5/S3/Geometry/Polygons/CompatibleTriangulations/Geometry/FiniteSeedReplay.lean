/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/FiniteSeedReplay
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/ThroughEight.compatible_through_eight; instance=D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Meshes/Family8All.allRows8_check
   digest: Finite seed replay for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.FiniteMeshChecks

namespace CompatibleTriangulations

open Set

namespace FiniteMeshChecks

inductive SeedMove (I : Type) where
  | ear (a b d : I)
  | split (a b c d : I)

abbrev SeedState (I : Type) := Finset I × Faces I

theorem set_triangle {I : Type} [DecidableEq I] (a b c : I) :
    (↑({a,b,c} : Finset I) : Set I) = {a,b,c} := by
  simp only [Finset.coe_insert, Finset.coe_singleton]

def seedStep {I : Type} [DecidableEq I]
    (s : Positive I) (state : SeedState I) (step : SeedMove I) : Option (SeedState I) :=
  let (V,T) := state
  match step with
  | .ear a b d =>
    if tripleDistinct a b d && decide (a ∈ V ∧ b ∈ V ∧ d ∉ V) && !(s a b d) &&
        decide (∀ i ∈ V, onLeft s a b i && onRight s d a i && onRight s b d i) then
      some (insert d V, insert {a,b,d} T)
    else none
  | .split a b c d =>
    if tripleDistinct a b c && decide ({a,b,c} ∈ T ∧ d ∉ V) &&
        (s a b d == s a b c) && (s b c d == s a b c) && (s c a d == s a b c) then
      some (insert d V, insert {a,b,d} (insert {b,c,d} (insert {c,a,d} (T.erase {a,b,c}))))
    else none

theorem seedStep_sound {I : Type} [DecidableEq I] {p : I → CTPoint} {s : Positive I}
    (hp : ctGeneral p) (hm : Matches p s) (old next : SeedState I)
    (step : SeedMove I)
    (hold : SeedConstruction p ↑old.1 (labels old.2))
    (hstep : seedStep s old step = some next) :
    SeedConstruction p ↑next.1 (labels next.2) := by
  obtain ⟨V,T⟩ := old
  cases step with
  | ear a b d =>
      simp only [seedStep] at hstep
      split at hstep
      next checks =>
        obtain ⟨⟨⟨hDistinct,hLabels⟩,hNegative⟩, hSide⟩ :=
          (by simpa only [Bool.and_eq_true] using checks :
            ((tripleDistinct a b d = true ∧ decide (a ∈ V ∧ b ∈ V ∧ d ∉ V) = true) ∧
                (!(s a b d)) = true) ∧
              decide (∀ i ∈ V, onLeft s a b i && onRight s d a i && onRight s b d i) = true)
        obtain ⟨hab,hbd,hda⟩ := of_decide_eq_true hDistinct
        obtain ⟨ha,hb,_⟩ := of_decide_eq_true hLabels
        have hneg : s a b d = false := by simpa using hNegative
        cases hstep
        rw [Finset.coe_insert, labels_insert, set_triangle]
        have sides (i : I) (hi : i ∈ V) :
            (onLeft s a b i = true ∧ onRight s d a i = true) ∧ onRight s b d i = true := by
          have h : ∀ i ∈ V, onLeft s a b i && onRight s d a i && onRight s b d i :=
            of_decide_eq_true hSide
          simpa only [Bool.and_eq_true] using h i hi
        exact .extend a b d hab ha hb (turned_negative hp hm hab hbd hda hneg)
          (fun i hi => onLeft_sound hm hab (sides i hi).1.1)
          (fun i hi => onRight_sound hm hda (sides i hi).1.2)
          (fun i hi => onRight_sound hm hbd (sides i hi).2) hold
      next => contradiction
  | split a b c d =>
      simp only [seedStep] at hstep
      split at hstep
      next checks =>
        obtain ⟨⟨⟨⟨hDistinct,hLabels⟩,h₁⟩,h₂⟩,h₃⟩ :=
          (by simpa only [Bool.and_eq_true] using checks :
            (((tripleDistinct a b c = true ∧
              decide ({a,b,c} ∈ T ∧ d ∉ V) = true) ∧ (s a b d == s a b c) = true) ∧
              (s b c d == s a b c) = true) ∧ (s c a d == s a b c) = true)
        obtain ⟨hab,hbc,hca⟩ := of_decide_eq_true hDistinct
        obtain ⟨hT,hd⟩ := of_decide_eq_true hLabels
        have inV (i : I) (hi : i ∈ ({a,b,c} : Finset I)) : i ∈ V :=
          ((hold.partialMesh hp).2.1 i).mpr ⟨_, ⟨_,hT,rfl⟩,hi⟩
        have distinct (i : I) (hi : i ∈ ({a,b,c} : Finset I)) : d ≠ i :=
          fun e => hd (e.symm ▸ inV i hi)
        have hda := distinct a (by simp)
        have hdb := distinct b (by simp)
        have hdc := distinct c (by simp)
        have restored : insert ({a,b,c} : Finset I) (T.erase {a,b,c}) = T :=
          Finset.insert_erase hT
        have hrestore := congrArg labels restored
        rw [labels_insert, set_triangle] at hrestore
        cases hstep
        rw [Finset.coe_insert, labels_insert, labels_insert, labels_insert,
          set_triangle, set_triangle, set_triangle]
        apply SeedConstruction.split a b c d hab hbc hca hd _ ?_ (hrestore.symm ▸ hold)
        · have absent := labels_absent (T := T.erase {a,b,c}) (Finset.notMem_erase {a,b,c} T)
          rwa [set_triangle] at absent
        · exact inside_sound hp hm hab hbc hca hda hdb hdc
            (of_decide_eq_true h₁) (of_decide_eq_true h₂) (of_decide_eq_true h₃)
      next => contradiction

def replaySeed {I : Type} [DecidableEq I]
    (s : Positive I) (state : SeedState I) : List (SeedMove I) → Option (SeedState I)
  | [] => some state
  | move :: rest => (seedStep s state move).bind (fun step => replaySeed s step rest)

theorem replaySeed_sound {I : Type} [DecidableEq I] {p : I → CTPoint} {s : Positive I}
    (hp : ctGeneral p) (hm : Matches p s) (moves : List (SeedMove I))
    (old next : SeedState I)
    (hold : SeedConstruction p ↑old.1 (labels old.2))
    (h : replaySeed s old moves = some next) : SeedConstruction p ↑next.1 (labels next.2) := by
  induction moves generalizing old with
  | nil =>
      cases h
      exact hold
  | cons move rest ih =>
      cases hstep : seedStep s old move with
      | none => simp [replaySeed,hstep] at h
      | some step =>
          exact ih step (seedStep_sound hp hm old step move hold hstep)
            (by simpa only [replaySeed,hstep,Option.bind_some] using h)

theorem replayFromTriangle_sound {I : Type} [Fintype I] [DecidableEq I]
    {p : I → CTPoint} {s : Positive I} (hp : ctGeneral p) (hm : Matches p s)
    {a b c : I} (h : tripleDistinct a b c = true) (moves : List (SeedMove I))
    {T : Faces I} (hr : replaySeed s ({a,b,c},{{a,b,c}}) moves = some (Finset.univ,T)) :
    MeshCertificate p (labels T) := by
  obtain ⟨hab,hbc,hca⟩ := of_decide_eq_true h
  have start : SeedConstruction p (↑({a,b,c} : Finset I)) (labels {{a,b,c}}) := by
    rw [labels_single,set_triangle]
    exact .triangle a b c (hp.2 a b c hab hbc hca)
  have result := replaySeed_sound hp hm moves _ _ start hr
  exact .seed (by simpa only [Finset.coe_univ] using result)

end FiniteMeshChecks

end CompatibleTriangulations
