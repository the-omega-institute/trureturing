/- GID: D5/S1/Dynamics/ExitCoalgebra
   generality: G
   mirror-B: D5/B/S1/Dynamics/ExitCoalgebra
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The exit-or-continue coalgebra is final, and a bijective countdown coalgebra is not. -/

import Mathlib.Data.PFunctor.Univariate.M

namespace D5.S1.Dynamics.ExitCoalgebra

universe u

private def exitFunctor (A : Type u) : PFunctor.{u,u} where
  A := Option A
  B
    | none => PUnit
    | some _ => PEmpty

variable {A X Y : Type u}

private def encode : A ⊕ X → exitFunctor A X
  | .inl a => ⟨some a, PEmpty.elim⟩
  | .inr x => ⟨none, fun _ => x⟩

private def decode : exitFunctor A X → A ⊕ X
  | ⟨some a, _⟩ => .inl a
  | ⟨none, f⟩ => .inr (f PUnit.unit)

private theorem decode_encode (s : A ⊕ X) : decode (encode s) = s := by cases s <;> rfl

private theorem encode_decode (s : exitFunctor A X) : encode (decode s) = s := by
  rcases s with ⟨a, f⟩
  cases a with
  | none =>
    change (⟨none, fun _ => f PUnit.unit⟩ : exitFunctor A X) = ⟨none, f⟩
    congr 1
  | some a =>
    change (⟨some a, PEmpty.elim⟩ : exitFunctor A X) = ⟨some a, f⟩
    congr 1
    funext x
    exact PEmpty.elim x

private theorem encode_natural (f : X → Y) (s : A ⊕ X) :
    encode (Sum.map id f s) = (exitFunctor A).map f (encode s) := by
  cases s with
  | inl a =>
    change (⟨some a, PEmpty.elim⟩ : exitFunctor A Y) = ⟨some a, fun p => f (PEmpty.elim p)⟩
    congr 1
    funext x
    exact PEmpty.elim x
  | inr x => rfl

abbrev Final (A : Type u) := PFunctor.M (exitFunctor A)

def out (s : Final A) : A ⊕ Final A := decode (PFunctor.M.dest s)

theorem out_bijective : Function.Bijective (out (A := A)) :=
  ⟨fun a b h => by
      have he := congrArg encode h
      unfold out at he
      rw [encode_decode, encode_decode] at he
      simpa only [PFunctor.M.mk_dest] using congrArg PFunctor.M.mk he,
    fun y => ⟨PFunctor.M.mk (encode y), by simp [out, PFunctor.M.dest_mk, decode_encode]⟩⟩

theorem final_universal (step : X → A ⊕ X) :
    ∃! f : X → Final A, ∀ x, out (f x) = Sum.map id f (step x) := by
  let lifted : X → exitFunctor A X := encode ∘ step
  refine ⟨PFunctor.M.corec lifted, ?_, ?_⟩
  · intro x
    unfold out
    rw [PFunctor.M.dest_corec]
    change decode ((exitFunctor A).map (PFunctor.M.corec lifted) (encode (step x))) = _
    rw [← encode_natural, decode_encode]
  · intro g hg
    apply PFunctor.M.corec_unique lifted
    intro x
    have equal := congrArg encode (hg x)
    unfold out at equal
    rw [encode_decode, encode_natural] at equal
    exact equal

def spine (A : Type u) : Final A :=
  PFunctor.M.corec (fun p : PUnit.{u+1} => encode (Sum.inr p : A ⊕ PUnit.{u+1})) PUnit.unit

theorem out_spine : out (spine A) = Sum.inr (spine A) := by
  unfold spine out
  rw [PFunctor.M.dest_corec, ← encode_natural, decode_encode]
  rfl

def countdown (A : Type u) : (A × Nat) ≃ A ⊕ (A × Nat) where
  toFun
    | (a, 0) => .inl a
    | (a, n + 1) => .inr (a, n)
  invFun
    | .inl a => (a, 0)
    | .inr (a, n) => (a, n + 1)
  left_inv := fun ⟨a,n⟩ => by cases n <;> rfl
  right_inv := fun s => by cases s with
    | inl a => rfl
    | inr p => cases p; rfl

theorem countdown_no_spine :
    ¬ ∃ x : A × Nat, countdown A x = Sum.inr x := by
  rintro ⟨⟨a,n⟩,h⟩
  cases n with
  | zero => change Sum.inl a = Sum.inr (a, 0) at h; cases h
  | succ n =>
    change Sum.inr (a,n) = Sum.inr (a,n+1) at h
    exact Nat.ne_of_lt (Nat.lt_succ_self n) (congrArg Prod.snd (Sum.inr.inj h))

def inspect (step : X → A ⊕ X) : Nat → X → Option A
  | 0, _ => none
  | n + 1, x => match step x with
    | .inl a => some a
    | .inr y => inspect step n y

theorem spine_inspect (n : Nat) : inspect out n (spine A) = none := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [inspect, out_spine, ih]

theorem countdown_inspect (a : A) (steps fuel : Nat) :
    inspect (countdown A) fuel (a, steps) =
      if steps < fuel then some a else none := by
  induction fuel generalizing steps with
  | zero => simp [inspect]
  | succ fuel ih =>
    cases steps with
    | zero =>
      change some a = _
      simp
    | succ steps =>
      change inspect (countdown A) fuel (a, steps) = _
      rw [ih]
      simp


/-- There is exactly one state with a continuation edge to itself in the final carrier. -/
theorem unique_spine : ∃! x : Final A, out x = Sum.inr x := by
  refine ⟨spine A, out_spine, fun x hx => ?_⟩
  let step : PUnit.{u+1} → A ⊕ PUnit.{u+1} := Sum.inr
  obtain ⟨f, _, hUnique⟩ := final_universal step
  have hx' : (fun _ : PUnit.{u+1} => x) = f :=
    hUnique _ (fun _ => hx)
  have hs' : (fun _ : PUnit.{u+1} => spine A) = f :=
    hUnique _ (fun _ => out_spine)
  exact congrFun (hx'.trans hs'.symm) PUnit.unit

/-- The singleton loop coalgebra has no morphism into the bijective countdown. -/
theorem countdown_missing_singleton_morphism :
    ¬ ∃ f : PUnit.{u+1} → A × Nat, ∀ x, countdown A (f x) = Sum.inr (f x) :=
  fun ⟨f, hf⟩ => countdown_no_spine ⟨f PUnit.unit, hf PUnit.unit⟩

end D5.S1.Dynamics.ExitCoalgebra
