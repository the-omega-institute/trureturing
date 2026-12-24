/- GID: D5/S3/ObserverMemory/Algorithms/ControlledTableFibers
   generality: G
   mirror-B: D5/B/S3/ObserverMemory/Algorithms/ControlledTableFibers
   mirror-E: none(waiver:parameterized-controlled-update-fibers)
   anchors: []
   utility: none
   digest: Classify and count update tables compatible with bounded observations from every labeled starting state. -/

import D5.S3.ObserverMemory.Algorithms.ControlledFiniteStability
import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.NatCard

/-! Fibers of bounded controlled observations on labeled starting states. -/

set_option autoImplicit false

namespace D5.S3.ObserverMemory.Algorithms.ControlledTableFibers

open D5.S3.ObserverMemory.Algorithms.ControlledSignatureStabilization
open D5.S3.ObserverMemory.Algorithms.ControlledFiniteStability (controlledDepthSetoid)
open D5.S3.ObserverMemory.Prediction.ControlledBehaviorUniversality
open scoped BigOperators

universe v u

variable {Y : Type v} {U O : Type u}

/-- Agreement on all words of length at most the horizon, from every labeled
starting state, with a common readout. -/
def Compatible (T V : U → Y → Y) (r : Y → O) (horizon : ℕ) : Prop :=
  ∀ y (word : List U), word.length ≤ horizon →
    r (runWord V word y) = r (runWord T word y)

/-- Bounded agreement through depth d+1 is exactly membership of every
candidate successor in the true depth-d signature class of its true successor. -/
theorem compatible_iff_signature (T V : U → Y → Y) (r : Y → O) (d : ℕ) :
    Compatible T V r (d+1) ↔ ∀ a y,
      controlledSignature T r d (V a y) = controlledSignature T r d (T a y) := by
  constructor
  · intro h a y
    apply (signature_correct_at_depth T r d _ _).mpr
    intro w hw
    have h1 := h y (a :: w) (by simpa using Nat.succ_le_succ hw)
    have h2 := h (V a y) w (by omega)
    exact h2.symm.trans h1
  · intro h y w hw
    induction w generalizing y with
    | nil => rfl
    | cons a tail ih =>
      have htail : tail.length ≤ d := by
        simpa using Nat.le_of_succ_le_succ hw
      have h1 := ih (V a y) (by omega)
      have h2 := (signature_correct_at_depth T r d _ _).mp (h a y) tail htail
      exact h1.trans h2

/-- The states in one class of the existing depth-signature quotient. -/
abbrev ClassFiber (T : U → Y → Y) (r : Y → O) (d : ℕ) (c : SignatureCompletion T r d) :=
  {y : Y // signatureProjection T r d y = c}

private theorem projection_eq_iff (T : U → Y → Y) (r : Y → O) (d : ℕ) (y z : Y) :
    signatureProjection T r d y = signatureProjection T r d z ↔
      controlledSignature T r d y = controlledSignature T r d z :=
  Quotient.eq

private theorem compatible_iff_classes (T V : U → Y → Y) (r : Y → O) (d : ℕ) :
    Compatible T V r (d+1) ↔ ∀ a y,
      signatureProjection T r d (V a y) = signatureProjection T r d (T a y) := by
  rw [compatible_iff_signature]
  exact forall_congr' fun a => forall_congr' fun y => (projection_eq_iff T r d _ _).symm

/-- The subtype of all compatible deterministic transition tables. -/
abbrev Tables (T : U → Y → Y) (r : Y → O) (d : ℕ) :=
  {V : U → Y → Y // Compatible T V r (d+1)}

/-- A compatible table is exactly an independent choice in each permitted
successor fiber. -/
def tableEquiv (T : U → Y → Y) (r : Y → O) (d : ℕ) :
    Tables T r d ≃ (∀ a y, ClassFiber T r d (signatureProjection T r d (T a y))) := by
  refine (Equiv.subtypeEquivRight fun V => compatible_iff_classes T V r d).trans ?_
  refine (Equiv.subtypePiEquivPi (p := fun (a : U) (f : Y → Y) => ∀ y,
    signatureProjection T r d (f y) = signatureProjection T r d (T a y))).trans ?_
  exact Equiv.piCongrRight fun a => Equiv.subtypePiEquivPi (p := fun y z =>
    signatureProjection T r d z = signatureProjection T r d (T a y))

/-- Finite compatible tables have the product of the allowed successor counts. -/
theorem card_tables [Fintype U] [Fintype Y] (T : U → Y → Y) (r : Y → O) (d : ℕ) :
    Nat.card (Tables T r d) =
      ∏ a, ∏ y, Nat.card (ClassFiber T r d (signatureProjection T r d (T a y))) := by
  classical
  let F a y := ClassFiber T r d (signatureProjection T r d (T a y))
  let _ (a : U) (y : Y) : Fintype (F a y) := Fintype.ofFinite _
  rw [Nat.card_congr (tableEquiv T r d)]
  change Nat.card (∀ a : U, ∀ y : Y, F a y) = ∏ a, ∏ y, Nat.card (F a y)
  simp only [Nat.card_eq_fintype_card,Fintype.card_pi]

/-- Unrestricted compatible tables are unique precisely when all successor
classes used by the true table have only one representative. -/
theorem unique_tables_iff (T : U → Y → Y) (r : Y → O) (d : ℕ) :
    Subsingleton (Tables T r d) ↔
      ∀ a y, Subsingleton (ClassFiber T r d (signatureProjection T r d (T a y))) := by
  classical
  constructor
  · intro h a y
    let base : ∀ u z, ClassFiber T r d (signatureProjection T r d (T u z)) :=
      fun u z => ⟨T u z,rfl⟩
    let e := tableEquiv T r d
    have H := e.subsingleton_congr.mp h
    refine ⟨fun x z => ?_⟩
    let f := Function.update base a (Function.update (base a) y x)
    let g := Function.update base a (Function.update (base a) y z)
    have hf : f a y = x := by simp [f]
    have hg : g a y = z := by simp [g]
    exact hf.symm.trans ((congrFun (congrFun (H.elim f g) a) y).trans hg)
  · intro h
    let _ (a : U) (y : Y) := h a y
    exact (tableEquiv T r d).subsingleton_congr.mpr inferInstance

/-- A family of permutation updates, using the actual underlying deterministic
transitions. -/
abbrev permUpdate (P : U → Equiv.Perm Y) : U → Y → Y := fun a y => P a y

/-- Compatible permutation-valued transition tables. -/
abbrev PermTables (P : U → Equiv.Perm Y) (r : Y → O) (d : ℕ) :=
  {Q : U → Equiv.Perm Y // Compatible (permUpdate P) (permUpdate Q) r (d+1)}

/-- A permutation of the state carrier preserving every true signature class. -/
abbrev ClassPerm (T : U → Y → Y) (r : Y → O) (d : ℕ) :=
  {σ : Equiv.Perm Y // ∀ y, signatureProjection T r d (σ y) = signatureProjection T r d y}

/-- Each candidate permutation transition is a true transition followed by
a permutation that preserves the original signature classes. -/
def postCompositionEquiv (P : U → Equiv.Perm Y) (r : Y → O) (d : ℕ) :
    PermTables P r d ≃ (U → ClassPerm (permUpdate P) r d) where
  toFun Q a := ⟨(P a).symm.trans (Q.val a), fun y => by
    have h := (compatible_iff_classes (permUpdate P) (permUpdate Q.val) r d).mp Q.prop
      a ((P a).symm y)
    simpa using h⟩
  invFun σ := ⟨fun a => (P a).trans (σ a).val, by
    apply (compatible_iff_classes _ _ r d).mpr
    intro a y
    exact (σ a).prop (P a y)⟩
  left_inv Q := by
    apply Subtype.ext
    funext a
    apply Equiv.ext
    intro y
    simp
  right_inv σ := by
    funext a
    apply Subtype.ext
    apply Equiv.ext
    intro y
    simp

private def classFiberPermEquiv (T : U → Y → Y) (r : Y → O) (d : ℕ) :
    ClassPerm T r d ≃ (∀ c : SignatureCompletion T r d, Equiv.Perm (ClassFiber T r d c)) := by
  let e := Equiv.sigmaFiberEquiv (signatureProjection T r d)
  let join (p : ∀ c : SignatureCompletion T r d, Equiv.Perm (ClassFiber T r d c)) : Equiv.Perm Y :=
    e.permCongr (Equiv.Perm.sigmaCongrRight p)
  have join_apply (p : ∀ c : SignatureCompletion T r d, Equiv.Perm (ClassFiber T r d c))
      (c : SignatureCompletion T r d) (y : ClassFiber T r d c) :
      join p y.val = (p c y).val := by
    have h : e ⟨c,y⟩ = y.val := rfl
    rw [← h]
    simp [join, Equiv.permCongr_def]
    rfl
  have preserves (p : ∀ c : SignatureCompletion T r d, Equiv.Perm (ClassFiber T r d c)) (y : Y) :
      signatureProjection T r d (join p y) = signatureProjection T r d y := by
    let x : ClassFiber T r d (signatureProjection T r d y) := ⟨y,rfl⟩
    change signatureProjection T r d (join p x.val) = signatureProjection T r d y
    rw [join_apply]
    exact (p _ x).prop
  refine {
    toFun := fun σ c => σ.val.subtypePerm (fun x => by rw [σ.prop x])
    invFun := fun p => ⟨join p,preserves p⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro σ
    apply Subtype.ext
    apply Equiv.ext
    intro y
    let x : ClassFiber T r d (signatureProjection T r d y) := ⟨y,rfl⟩
    change join (fun c => σ.val.subtypePerm _) x.val = σ.val y
    rw [join_apply]
    rfl
  · intro p
    funext c
    apply Equiv.ext
    intro y
    apply Subtype.ext
    exact join_apply p c y

/-- The compatible permutation tables are indexed by independent permutations
of the actual signature classes, separately for each action. -/
def permutationTableEquiv (P : U → Equiv.Perm Y) (r : Y → O) (d : ℕ) :
    PermTables P r d ≃ (∀ _a : U, ∀ c : SignatureCompletion (permUpdate P) r d,
      Equiv.Perm (ClassFiber (permUpdate P) r d c)) :=
  (postCompositionEquiv P r d).trans (Equiv.piCongrRight fun _ => classFiberPermEquiv _ r d)

/-- The exact number of compatible permutation-valued tables. -/
theorem card_perm_tables [Fintype U] [Fintype Y] (P : U → Equiv.Perm Y) (r : Y → O) (d : ℕ) :
    Nat.card (PermTables P r d) =
      (∏ c : Quotient (controlledDepthSetoid (permUpdate P) r d),
      (Nat.card (ClassFiber (permUpdate P) r d c)).factorial) ^
        Fintype.card U := by
  classical
  let _ (c : SignatureCompletion (permUpdate P) r d) : Fintype (ClassFiber (permUpdate P) r d c) :=
    Fintype.ofFinite _
  rw [Nat.card_congr (permutationTableEquiv P r d)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_perm, Finset.prod_const,
    Finset.card_univ]

/-- The permutation table is uniquely determined exactly when there is no
action to specify or every true depth-d signature class is a singleton. -/
theorem unique_perm_tables_iff (P : U → Equiv.Perm Y) (r : Y → O) (d : ℕ) :
    Subsingleton (PermTables P r d) ↔
      IsEmpty U ∨ Function.Injective (controlledSignature (permUpdate P) r d) := by
  classical
  constructor
  · intro h
    rcases isEmpty_or_nonempty U with he | hn
    · exact Or.inl he
    · right
      intro y z hyz
      let a := hn.some
      by_contra hne
      have hs : signatureProjection (permUpdate P) r d y =
          signatureProjection (permUpdate P) r d z :=
        (projection_eq_iff _ _ _ _ _).mpr hyz
      have sw : ∀ x, signatureProjection (permUpdate P) r d (Equiv.swap y z x) =
          signatureProjection (permUpdate P) r d x := by
        intro x
        by_cases h1 : x = y
        · subst x; simpa using hs.symm
        · by_cases h2 : x = z
          · subst x; simpa using hs
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      let Q : U → ClassPerm (permUpdate P) r d := fun b =>
        if b = a then ⟨Equiv.swap y z,sw⟩ else ⟨Equiv.refl _,fun _ => rfl⟩
      let I : U → ClassPerm (permUpdate P) r d := fun _ => ⟨Equiv.refl _,fun _ => rfl⟩
      have hsub := (postCompositionEquiv P r d).subsingleton_congr.mp h
      have e := congrArg (fun p : U → ClassPerm (permUpdate P) r d => (p a).val y) (hsub.elim Q I)
      exact (Ne.symm hne) (by simpa [Q,I] using e)
  · rintro (he | h)
    · let _ := he
      infer_instance
    · refine ⟨fun p q => Subtype.ext (funext fun a => Equiv.ext fun y => ?_)⟩
      have hp := (compatible_iff_signature _ _ r d).mp p.prop a y
      have hq := (compatible_iff_signature _ _ r d).mp q.prop a y
      exact h (hp.trans hq.symm)

end D5.S3.ObserverMemory.Algorithms.ControlledTableFibers
