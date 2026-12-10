/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Correspondence/Bundle
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Bundle. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Restrict

set_option autoImplicit false
noncomputable section
open Set SimpleGraph PinedaMetric PinedaGeometry
open scoped Sym2 BigOperators
namespace Pineda42339

namespace Pendants
variable {C : Type*} [DecidableEq C] {k : ℝ} {len : C → ℝ}

def extend (fallback : ∀ c, CauchyEdge k (len c)) :
    (cs : List C) → Pendants k (cs.map len) → ∀ c, CauchyEdge k (len c)
  | [], _, c => fallback c
  | x::xs, .cons ed tail, c => if h : x = c then congrArg len h ▸ ed else
      extend fallback xs tail c

theorem extend_outside (fallback : ∀ c, CauchyEdge k (len c)) (cs : List C)
    (p : Pendants k (cs.map len)) {c : C} (h : c ∉ cs) :
    p.extend fallback cs c = fallback c := by
  induction cs with
  | nil => cases p; rfl
  | cons x xs ih =>
    cases p with
    | cons edge tail =>
      have h' : x ≠ c := fun he => h (he ▸ List.mem_cons_self)
      rw [extend,dite_eq_right h']
      exact ih tail (fun hc => h (List.mem_cons_of_mem _ hc))

theorem extend_at (fallback : ∀ c, CauchyEdge k (len c)) (cs : List C)
    (p : Pendants k (cs.map len)) (hn : cs.Nodup)
    (j : Fin (cs.map len).length) (t : ℝ) :
    (p.extend fallback cs (cs[j.val]'(by simpa only [List.length_map] using j.isLt))).state t =
      (p.atIndex j).state t := by
  induction cs with
  | nil => exact Fin.elim0 j
  | cons x xs ih =>
    cases p with
    | cons edge tail =>
      refine Fin.cases ?_ (fun j => ?_) j
      · change ((if h : x = x then congrArg len h ▸ edge else tail.extend fallback xs x)).state t = edge.state t
        rw [dite_eq_left rfl]
      · change ((if h : x = (xs[j.val]'(by simpa only [List.length_map] using j.isLt)) then
          congrArg len h ▸ edge else tail.extend fallback xs _)).state t = (tail.atIndex j).state t
        have hne : x ≠ (xs[j.val]'(by simpa only [List.length_map] using j.isLt)) :=
          fun he => (List.nodup_cons.mp hn).1 (he.symm ▸ List.getElem_mem _)
        rw [dite_eq_right hne]
        exact ih tail (List.nodup_cons.mp hn).2 j

end Pendants

variable {V : Type*} {G : SimpleGraph V} {a b : V} {s : G.Walk a b}
variable [Fintype V]
variable (ps : ∀ C : OffComponent s, ComponentPath s C)

@[instance_reducible] def rootedFintype (v : V) : Fintype {C : OffComponent s // (ps C).root = v} :=
  Fintype.ofFinite _

def RootSum {k : ℝ} {w : Sym2 V → ℝ}
    (E : ∀ C : OffComponent s, CauchyEdge k (componentLength w ps C)) (v : V) : ℝ :=
  @Finset.sum _ _ _ (rootedFintype ps v).elems (fun C => (E C.val).velocity 0)

theorem rootSum_congr {k : ℝ} {w : Sym2 V → ℝ}
    {E F : ∀ C : OffComponent s, CauchyEdge k (componentLength w ps C)} {v : V}
    (h : ∀ C, (ps C).root = v → (E C).velocity 0 = (F C).velocity 0) :
    RootSum ps E v = RootSum ps F v := by
  apply Finset.sum_congr rfl
  intro C _
  exact h C.val C.property

theorem rootSum_empty {k : ℝ} {w : Sym2 V → ℝ}
    (E : ∀ C : OffComponent s, CauchyEdge k (componentLength w ps C)) {v : V}
    (h : ∀ C, (ps C).root ≠ v) : RootSum ps E v = 0 := by
  unfold RootSum
  apply Finset.sum_eq_zero
  intro C _
  exact (h C.val C.property).elim

theorem rootSum_group {k : ℝ} {w : Sym2 V → ℝ}
    (E : ∀ C : OffComponent s, CauchyEdge k (componentLength w ps C)) {v : V}
    (cs : List (OffComponent s)) (hn : cs.Nodup)
    (hc : ∀ C, C ∈ cs ↔ (ps C).root = v)
    (P : Pendants k (cs.map (componentLength w ps))) :
    RootSum ps (@Pendants.extend _ (Classical.decEq _) _ _ E cs P) v = P.velocitySum := by
  classical
  let := rootedFintype ps v
  let g : Fin (cs.map (componentLength w ps)).length → {C : OffComponent s // (ps C).root = v} :=
    fun j => ⟨cs[j.val]'(by simpa only [List.length_map] using j.isLt),
      (hc _).1 (List.getElem_mem _)⟩
  have hgb : Function.Bijective g := by
    refine ⟨?_,?_⟩
    · intro m n hmn
      exact Fin.ext (hn.getElem_inj_iff.mp (congrArg Subtype.val hmn))
    · intro C
      obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp ((hc _).2 C.property)
      exact ⟨⟨j, by simpa only [List.length_map] using hj⟩,Subtype.ext he⟩
  change (∑ C : {C : OffComponent s // (ps C).root = v}, (P.extend E cs C.val).velocity 0) = _
  rw [P.velocitySum_eq_sum]
  symm
  apply Fintype.sum_equiv (Equiv.ofBijective g hgb)
  intro j
  exact (congrArg Prod.snd (P.extend_at E cs hn j 0)).symm

end Pineda42339
