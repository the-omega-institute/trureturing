/- GID: D5/S3/Topology/StableCategory/AmbientGraphMetricCarrier
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/AmbientGraphMetricCarrier
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A short graph-factor route must end in the carrier of its first homologous leg. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Topology.StableCategory.AmbientGraphCarrierObstruction

/-! Use a closed mod-two cochain to trap the endpoint of a short route
in the first carrier of a homologous route. -/

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.AmbientGraphMetricCarrier

open BarycentricGraphDistance (Vertex oneSkeleton)
open AmbientGraphCarrierObstruction (integral SameClosedIntegrals)
open SimpleGraph (Walk)
open private integral_congr_on_walk integral_potential integral_zero restrict
  restrict_symm restrict_diag closed_pulled_back from
  D5.S3.Topology.StableCategory.AmbientGraphCarrierObstruction

variable {V W : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V}

private theorem integral_concat (w : Vertex K → Vertex K → ZMod 2)
    {a b c : Vertex K} (walk : (oneSkeleton K).Walk a b)
    (adj : (oneSkeleton K).Adj b c) :
    integral w (walk.concat adj) = integral w walk + w b c := by
  induction walk with
  | nil => simp [Walk.concat_nil, integral]
  | cons h walk ih => simp [Walk.concat_cons, integral, ih, add_assoc]

private theorem level_le_of_mem_walk (level : Vertex K → ℕ)
    (step : ∀ x y, (oneSkeleton K).Adj x y → level y ≤ level x + 1)
    {a b : Vertex K} (walk : (oneSkeleton K).Walk a b)
    {x : Vertex K} (hx : x ∈ walk.support) :
    level x ≤ level a + walk.length := by
  induction walk with
  | nil =>
    obtain rfl := Walk.mem_support_nil_iff.mp hx
    simp
  | @cons a b c h walk ih =>
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.le_add_right _ _
    · calc
        level x ≤ level b + walk.length := ih hx
        _ ≤ (level a + 1) + walk.length := Nat.add_le_add_right (step a b h) _
        _ = level a + (Walk.cons h walk).length := by
          simp only [Walk.length_cons]
          ac_rfl

/-- If a walk has at most `D` edges and its level changes by at most
one upwards on each edge, all vertices before the endpoint have level
below `D`, provided the initial level is zero. -/
theorem walk_prefix_below_threshold (level : Vertex K → ℕ)
    (step : ∀ x y, (oneSkeleton K).Adj x y → level y ≤ level x + 1)
    {a b : Vertex K} (walk : (oneSkeleton K).Walk a b) {D : ℕ}
    (start : level a = 0) (length : walk.length ≤ D) :
    ∀ x ∈ walk.support.dropLast, level x < D := by
  induction walk using Walk.concatRec with
  | Hnil => simp
  | Hconcat walk adj _ =>
    intro x hx
    have hx' : x ∈ walk.support := by
      simpa only [Walk.support_concat, List.dropLast_concat] using hx
    have low := level_le_of_mem_walk level step walk hx'
    rw [start, zero_add] at low
    exact low.trans_lt (Nat.lt_of_succ_le (by simpa only [Walk.length_concat] using length))

/-- If a short route reaches the exterior of a ball only at its endpoint,
a homologous route with first leg in `S` and second leg outside the
ball forces the endpoint to lie in `S`. A map taking each triangle to
at most two vertices pulls the separating edge weight back to a closed
cochain. -/
theorem endpoint_mem_carrier_of_homologous_short_route
    {a b c : Vertex K}
    (first : (oneSkeleton K).Walk a b) (second : (oneSkeleton K).Walk a c)
    (short : (oneSkeleton K).Walk b c)
    (same : SameClosedIntegrals first second .nil short)
    (u : Vertex K → W)
    (graph : ∀ x y z, ({x.val, y.val, z.val} : Finset V) ∈ K →
      u x = u y ∨ u y = u z ∨ u z = u x)
    (S : Set W) (low : W → Prop)
    (first_in : ∀ x ∈ first.support, u x ∈ S)
    (second_out : ∀ x ∈ second.support, ¬ low (u x))
    (start_in : low (u b))
    (prefix_in : ∀ x ∈ short.support.dropLast, low (u x)) :
    u c ∈ S := by
  classical
  by_contra hc
  let g (x : W) : ZMod 2 := if low x then 1 else 0
  let w := restrict S (fun x y => g x + g y)
  let w' (x y : Vertex K) := w (u x) (u y)
  have symm : ∀ x y, w x y = w y x := restrict_symm _ (fun x y => add_comm _ _)
  have diag : ∀ x, w x x = 0 := restrict_diag _ (fun x => ZModModule.add_self _)
  have first_one : integral w' first = 1 := by
    rw [integral_congr_on_walk first (w := w') (w' := fun x y => g (u x) + g (u y))
      (fun x hx y hy => by simp [w', w, restrict, first_in x hx, first_in y hy]),
      integral_potential (fun x => g (u x)) first]
    simp [g, start_in, second_out a second.start_mem_support]
  have second_zero : integral w' second = 0 :=
    integral_zero second (by
      intro x hx y hy
      simp [w', w, restrict, g, second_out x hx, second_out y hy])
  have short_zero : integral w' short = 0 := by
    refine Walk.concatRec (motive := fun _ y p =>
      u y ∉ S → (∀ x ∈ p.support.dropLast, low (u x)) → integral w' p = 0)
      ?_ ?_ short hc prefix_in
    · intros
      rfl
    · intro start middle finish path adj _ finish_out path_in
      rw [integral_concat]
      have middle_in : ∀ x ∈ path.support, low (u x) := fun x hx =>
        path_in x (by simpa only [Walk.support_concat, List.dropLast_concat] using hx)
      rw [integral_zero path (fun x hx y hy => by
        simp [w', w, restrict, g, middle_in x hx, middle_in y hy,
          ZModModule.add_self (1 : ZMod 2)])]
      simp [w', w, restrict, finish_out]
  have equality := same w' (fun x y => symm (u x) (u y)) (fun x => diag (u x))
    (closed_pulled_back graph symm diag)
  simp [integral, first_one, second_zero, short_zero] at equality

/-- A level that increases by at most one on each edge of the short route
gives the metric form of the carrier obstruction. The other leg must lie
at or above the distance threshold and the comparison route can have
length at most that threshold. -/
theorem endpoint_mem_carrier_of_bounded_route
    {a b c : Vertex K}
    (first : (oneSkeleton K).Walk a b) (second : (oneSkeleton K).Walk a c)
    (short : (oneSkeleton K).Walk b c)
    (same : SameClosedIntegrals first second .nil short)
    (u : Vertex K → W)
    (graph : ∀ x y z, ({x.val, y.val, z.val} : Finset V) ∈ K →
      u x = u y ∨ u y = u z ∨ u z = u x)
    (S : Set W) (level : W → ℕ) {D : ℕ} (positive : 0 < D)
    (step : ∀ x y, (oneSkeleton K).Adj x y → level (u y) ≤ level (u x) + 1)
    (start : level (u b) = 0) (length : short.length ≤ D)
    (first_in : ∀ x ∈ first.support, u x ∈ S)
    (second_out : ∀ x ∈ second.support, D ≤ level (u x)) :
    u c ∈ S :=
  endpoint_mem_carrier_of_homologous_short_route first second short same u graph
    S (fun x => level x < D) first_in
    (fun x hx => Nat.not_lt_of_ge (second_out x hx)) (start ▸ positive)
    (walk_prefix_below_threshold (level ∘ u) step short start length)

end D5.S3.Topology.StableCategory.AmbientGraphMetricCarrier
