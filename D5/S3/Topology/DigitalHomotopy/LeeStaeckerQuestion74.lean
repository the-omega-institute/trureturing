/- GID: D5/S3/Topology/DigitalHomotopy/LeeStaeckerQuestion74
   generality: G
   mirror-B: D5/B/S3/Topology/DigitalHomotopy/LeeStaeckerQuestion74
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite planar 1-reducibility yields single-point deletion with one-step homotopies. -/

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Find
import Mathlib.Order.RelIso.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-! Single-point deletion for 1-homotopy, as asked in Lee–Staecker,
*Homotopy equivalence of digital pictures in ℤ²*, arXiv:2509.03023v2, Question 7.4. -/

set_option autoImplicit false

namespace D5.S3.Topology.DigitalHomotopy.LeeStaeckerQuestion74

open Function

variable {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}

/-- Each map is continuous, and each point moves along the target relation. -/
def OneStep (f g : R →r S) : Prop :=
  ∀ x, S (f x) (g x)

/-- A homotopy with `n` steps has `n + 1` continuous time slices. -/
def HomotopyIn (n : ℕ) (f g : R →r S) : Prop :=
  ∃ h : Fin (n + 1) → (R →r S),
    h 0 = f ∧ h (Fin.last n) = g ∧
      ∀ i : Fin n, OneStep (h i.castSucc) (h i.succ)

/-- Two relation homomorphisms joined by a finite homotopy. -/
def Homotopic (f g : R →r S) : Prop :=
  ∃ n, HomotopyIn n f g

/-- Maps in both directions whose composites are homotopic to the identities. -/
def HomotopyEquiv (R : α → α → Prop) (S : β → β → Prop) : Prop :=
  ∃ (u : R →r S) (v : S →r R),
    Homotopic (RelHom.id R) (v.comp u) ∧ Homotopic (RelHom.id S) (u.comp v)

private theorem homotopyIn_one_iff {f g : R →r S} : HomotopyIn 1 f g ↔ OneStep f g := by
  constructor
  · rintro ⟨h, h₀, h₁, hstep⟩
    have hs : OneStep (h 0) (h (Fin.last 1)) := hstep 0
    rwa [h₀, h₁] at hs
  · intro hstep
    let h : Fin 2 → (R →r S) := Fin.cases f (fun _ => g)
    refine ⟨h, rfl, rfl, ?_⟩
    intro i
    rw [Fin.fin_one_eq_zero i]
    exact hstep

/-- Restrict the relation to the given subset. -/
private def induced (R : α → α → Prop) (X : Set α) : X → X → Prop :=
  fun x y => R x.val y.val

/-- The ordinary subtype inclusion between induced subsets. -/
private def inclusion (R : α → α → Prop) {X Y : Set α} (hYX : Y ⊆ X) :
    induced R Y →r induced R X :=
  ⟨fun y => ⟨y.val, hYX y.property⟩, fun h => h⟩

/-- Corestrict a one-step compression to any induced subset containing its image. -/
private theorem oneStepEquivalence_of_image_subset {X Y : Set α} (hYX : Y ⊆ X)
    (f : induced R X →r induced R X)
    (hstep : OneStep (RelHom.id (induced R X)) f)
    (himage : ∀ x, (f x).val ∈ Y) :
    ∃ g : induced R X →r induced R Y,
      (inclusion R hYX).comp g = f ∧
      OneStep (RelHom.id (induced R X)) ((inclusion R hYX).comp g) ∧
      OneStep (RelHom.id (induced R Y)) (g.comp (inclusion R hYX)) := by
  let g : induced R X →r induced R Y :=
    ⟨fun x => ⟨(f x).val, himage x⟩, fun h => f.map_rel h⟩
  have hg : (inclusion R hYX).comp g = f :=
    RelHom.ext fun _ => Subtype.ext rfl
  refine ⟨g, hg, hg.symm ▸ hstep, ?_⟩
  exact fun y => hstep (inclusion R hYX y)

/-- A bijective endomorphism of a finite relation has a relation-preserving inverse. -/
private noncomputable def relIsoOfBijective [Finite α] (f : R →r R)
    (hf : Bijective f) : R ≃r R where
  toEquiv := Equiv.ofBijective f hf
  map_rel_iff' := by
    intro x y
    refine ⟨?_, f.map_rel⟩
    intro hxy
    -- The injection induced by `f` on ordered related pairs is a finite endomap.
    let Edge := {e : α × α // R e.1 e.2}
    let mapEdge : Edge → Edge := fun e =>
      ⟨(f e.val.1, f e.val.2), f.map_rel e.property⟩
    have hinj : Injective mapEdge := by
      intro e₁ e₂ he
      apply Subtype.ext
      exact Prod.ext (hf.1 (congrArg (fun e : Edge => e.val.1) he))
        (hf.1 (congrArg (fun e : Edge => e.val.2) he))
    obtain ⟨e, he⟩ := Finite.surjective_of_injective hinj ⟨(f x, f y), hxy⟩
    have hx : e.val.1 = x := hf.1 (congrArg (fun e : Edge => e.val.1) he)
    have hy : e.val.2 = y := hf.1 (congrArg (fun e : Edge => e.val.2) he)
    simpa only [← hx, ← hy] using e.property

/-- Normalize the first non-surjective slice by the inverse of the preceding slice. -/
private theorem exists_nonsurjective_oneStep [Finite α] {g : R →r R}
    (h : Homotopic (RelHom.id R) g) (hg : ¬ Surjective g) :
    ∃ f : R →r R, ¬ Surjective f ∧ OneStep (RelHom.id R) f := by
  classical
  obtain ⟨n, stages, hzero, hlast, hstep⟩ := h
  let Bad (j : ℕ) := ∃ hj : j < n + 1, ¬ Surjective (stages ⟨j, hj⟩)
  have hbad : ∃ j, Bad j := ⟨n, Nat.lt_succ_self n, by rwa [← hlast] at hg⟩
  obtain ⟨k, ⟨hk, hkNotSurj⟩, hbefore⟩ := Nat.findX hbad
  cases k with
  | zero =>
    exact False.elim (hkNotSurj (hzero.symm ▸ fun x => ⟨x, rfl⟩))
  | succ j =>
    let i : Fin n := ⟨j, Nat.lt_of_succ_lt_succ hk⟩
    have hprev : Surjective (stages i.castSucc) := by
      by_contra hn
      exact hbefore j (Nat.lt_succ_self j) ⟨i.castSucc.isLt, hn⟩
    let e := relIsoOfBijective (stages i.castSucc)
      ⟨Finite.injective_iff_surjective.mpr hprev, hprev⟩
    let inv : R →r R := e.symm.toRelEmbedding.toRelHom
    have hcancel (x : α) : stages i.castSucc (inv x) = x := e.toEquiv.apply_symm_apply x
    refine ⟨(stages i.succ).comp inv, ?_, ?_⟩
    · intro hf
      exact hkNotSurj fun x =>
        let ⟨z, hz⟩ := hf x
        ⟨inv z, hz⟩
    · intro x
      have hx := hstep i (inv x)
      rw [hcancel x] at hx
      exact hx

/-- A homotopy equivalence with a smaller finite space gives a one-point deletion
whose literal inclusion has an inverse up to one step on both sides. -/
private theorem delete_point_of_homotopyEquiv_smaller {X : Set α} [Finite X] [Finite β]
    (hcard : Nat.card β < Nat.card X) (hequiv : HomotopyEquiv (induced R X) S) :
    ∃ p : X, ∃ r : induced R X →r induced R (X \ {p.val}),
      let i := inclusion R (X := X) (Y := X \ {p.val}) (fun _ h => h.1)
      HomotopyIn 1 (RelHom.id (induced R X)) (i.comp r) ∧
        HomotopyIn 1 (RelHom.id (induced R (X \ {p.val}))) (r.comp i) := by
  obtain ⟨u, v, h, _⟩ := hequiv
  have hn : ¬ Surjective (v.comp u) := by
    intro hs
    exact (Nat.not_le_of_lt hcard) (Nat.card_le_card_of_surjective v fun x =>
      let ⟨z, hz⟩ := hs x
      ⟨u z, hz⟩)
  obtain ⟨f, hnotSurj, hstep⟩ := exists_nonsurjective_oneStep h hn
  obtain ⟨p, hp⟩ : ∃ p : X, ∀ x, f x ≠ p := by
    simpa only [Surjective, not_forall, not_exists] using hnotSurj
  have himage (x : X) : (f x).val ∈ X \ {p.val} :=
    ⟨(f x).property, fun he => hp x (Subtype.ext he)⟩
  obtain ⟨r, _, hX, hY⟩ :=
    oneStepEquivalence_of_image_subset (Y := X \ {p.val}) (fun _ h => h.1) f hstep himage
  exact ⟨p, r, homotopyIn_one_iff.mpr hX, homotopyIn_one_iff.mpr hY⟩

/-- The integer lattice with `d` coordinates. -/
abbrev Lattice (d : ℕ) := Fin d → ℤ

/-- Reflexive coordinate `c_u` adjacency. Each coordinate changes by at most one,
and at most `u` coordinates change. In the plane `u = 1` gives 4-adjacency and
`u = 2` gives 8-adjacency, with equality admitted in both. -/
def coordinateAdjacent {d : ℕ} (u : ℕ) (x y : Lattice d) : Prop :=
  (∀ j, Int.natAbs (x j - y j) ≤ 1) ∧
    (Finset.univ.filter fun j => x j ≠ y j).card ≤ u

/-- Adjacency inherited from the lattice. Relation homomorphisms are digital
continuous maps for this adjacency. -/
abbrev adjacent {d : ℕ} (u : ℕ) (X : Set (Lattice d)) : X → X → Prop :=
  induced (coordinateAdjacent u) X

/-- A smaller finite digital image of the same 1-homotopy type witnesses 1-reducibility. -/
def OneReducible {d : ℕ} (u : ℕ) (X : Set (Lattice d)) : Prop :=
  ∃ (e v : ℕ) (Z : Set (Lattice e)) (_ : Finite Z),
    Nat.card Z < Nat.card X ∧ HomotopyEquiv (adjacent u X) (adjacent v Z)

/-- Lee–Staecker Question 7.4, with a one-step homotopy for each composite.
The inclusion sends each point of the literal set difference to the same lattice point. -/
theorem question74 {u : ℕ} {X : Set (Lattice 2)} [Finite X] (h : OneReducible u X) :
    ∃ p : X,
      let Y := X \ {p.val}
      ∃ r : adjacent u X →r adjacent u Y,
        let i : adjacent u Y →r adjacent u X :=
          ⟨fun y => ⟨y.val, y.property.1⟩, fun h => h⟩
        HomotopyIn 1 (RelHom.id (adjacent u X)) (i.comp r) ∧
          HomotopyIn 1 (RelHom.id (adjacent u Y)) (r.comp i) := by
  obtain ⟨_, _, _, hfinite, hcard, hequiv⟩ := h
  let _ := hfinite
  exact delete_point_of_homotopyEquiv_smaller hcard hequiv

end D5.S3.Topology.DigitalHomotopy.LeeStaeckerQuestion74
