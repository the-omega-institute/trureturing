/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/DirectedFlagColorContraction
   generality: G
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/DirectedFlagColorContraction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.GroupTheory.Perm.Cycle.Basic]
   utility: none
   digest: Directed seam channel contraction and exact binary probes on permutation cycles. -/
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

/-! Two directed seam channels retain the orientation information lost by
an unmarked component partition. The record is built on the original flags,
not on a postulated port pairing or orbit-length distribution. -/
set_option autoImplicit false
open scoped BigOperators
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.MarkedDiamondContraction
namespace RibbonBrauerTrace
variable {J I Y : Type*} (X : J → Type*)

structure OrientedWiring (next : J ≃ J) (L R : ∀ j, I → X j)
    (s t : ∀ j, X j → X j) (S T : (Σ j, X j) → Σ j, X j) where
  corner : ∀ j x, S ⟨j,x⟩ = ⟨j,s j x⟩
  localBand : ∀ j x, (¬ ∃ i, L j i = x) → (¬ ∃ i, R j i = x) →
    T ⟨j,x⟩ = ⟨j,t j x⟩
  leftSeam : ∀ j i, T ⟨j,L j i⟩ = ⟨next.symm j, R (next.symm j) i⟩
  rightSeam : ∀ j i, T ⟨j,R j i⟩ = ⟨next j, L (next j) i⟩

/-- Two directed ports per seam. One channel carries the input right to
    the next corner-left; the other input left to the preceding corner-right. -/
def OrientedLocal (L R : ∀ j, I → X j) (s t : ∀ j, X j → X j)
    (j : J) (a b c d : I → Y) (u : X j → Y) : Prop :=
  (∀ x, (¬ ∃ i, L j i = x) → (¬ ∃ i, R j i = x) → u (s j (t j x)) = u x) ∧
  (∀ i, u (L j i) = a i) ∧ (∀ i, u (s j (R j i)) = b i) ∧
  (∀ i, u (R j i) = c i) ∧ (∀ i, u (s j (L j i)) = d i)

def OrientedGlobal (S T : (Σ j, X j) → Σ j, X j)
    (A : ∀ j, (X j → Y) → Prop) :=
  {f : (Σ j, X j) → Y // (∀ x, f (S (T x)) = f x) ∧ ∀ j, A j (fun x => f ⟨j,x⟩)}

def OrientedTensor (next : J ≃ J) (L R : ∀ j, I → X j)
    (s t : ∀ j, X j → X j) (A : ∀ j, (X j → Y) → Prop) :=
  Σ z : (J → I → Y) × (J → I → Y), ∀ j,
    {u : X j → Y // OrientedLocal X L R s t j (z.2 (next.symm j))
      (z.2 j) (z.1 j) (z.1 (next.symm j)) u ∧ A j u}

/-- Local constraints (A) may fix different, specifically marked oriented
    flags to different colors. No equality between the two orientations is
    assumed. The equivalence acts on raw flag colorings. -/
def orientedSewEquiv (next : J ≃ J) (L R : ∀ j, I → X j)
    (s t : ∀ j, X j → X j) (S T : (Σ j, X j) → Σ j, X j)
    (w : OrientedWiring X next L R s t S T) (A : ∀ j, (X j → Y) → Prop) :
    OrientedGlobal X S T A ≃ OrientedTensor X next L R s t A := by
  let forward (f : OrientedGlobal X S T A) : OrientedTensor X next L R s t A := by
    refine ⟨⟨(fun j i => f.val ⟨j,R j i⟩), (fun j i => f.val ⟨j,s j (R j i)⟩)⟩,
      fun j => ⟨(fun x => f.val ⟨j,x⟩), ⟨?_, ?_, ?_, ?_, ?_⟩, f.property.2 j⟩⟩
    · intro x hL hR
      simpa only [w.localBand j x hL hR, w.corner] using f.property.1 ⟨j,x⟩
    · intro i
      symm
      simpa only [w.leftSeam,w.corner] using f.property.1 ⟨j,L j i⟩
    · intro i; rfl
    · intro i; rfl
    · intro i
      have h := f.property.1 ⟨next.symm j, R (next.symm j) i⟩
      rw [w.rightSeam, w.corner, next.apply_symm_apply] at h
      exact h
  let backward (e : OrientedTensor X next L R s t A) : OrientedGlobal X S T A := by
    refine ⟨(fun x => (e.2 x.1).val x.2), ?_, fun j => (e.2 j).property.2⟩
    rintro ⟨j,x⟩
    by_cases hL : ∃ i, L j i = x
    · obtain ⟨i,rfl⟩ := hL
      rw [w.leftSeam,w.corner]
      exact (((e.2 (next.symm j)).property.1.2.2.1 i)).trans
        (((e.2 j).property.1.2.1 i).symm)
    · by_cases hR : ∃ i, R j i = x
      · obtain ⟨i,rfl⟩ := hR
        rw [w.rightSeam,w.corner]
        have h := (e.2 (next j)).property.1.2.2.2.2 i
        exact h.trans ((congrArg (fun k => e.1.1 k i) (next.symm_apply_apply j)).trans
          ((e.2 j).property.1.2.2.2.1 i).symm)
      · rw [w.localBand j x hL hR,w.corner]
        exact (e.2 j).property.1.1 x hL hR
  refine ⟨forward,backward,fun f => Subtype.ext rfl,?_⟩
  intro e
  have h : (forward (backward e)).1 = e.1 := by
    apply Prod.ext <;> funext j i
    · exact (e.2 j).property.1.2.2.2.1 i
    · exact (e.2 j).property.1.2.2.1 i
  apply Sigma.ext h
  apply Function.hfunext rfl
  intro j k hj
  cases eq_of_heq hj
  refine (Subtype.heq_iff_coe_eq ?_).2 rfl
  rw [h]
  intro g; rfl

/-- Product of local entries summed over the two directed seam color
    assignments, including arbitrary site-local markings. -/
theorem oriented_partition [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I] [Fintype Y] [∀ j, Finite (X j)]
    (next : J ≃ J) (L R : ∀ j, I → X j)
    (s t : ∀ j, X j → X j) (S T : (Σ j, X j) → Σ j, X j)
    (w : OrientedWiring X next L R s t S T) (A : ∀ j, (X j → Y) → Prop) :
    Nat.card (OrientedGlobal X S T A) = ∑ z : (J → I → Y) × (J → I → Y),
      ∏ j, Nat.card {u : X j → Y // OrientedLocal X L R s t j (z.2 (next.symm j))
        (z.2 j) (z.1 j) (z.1 (next.symm j)) u ∧ A j u} := by
  classical
  let (z : (J → I → Y) × (J → I → Y)) (j : J) :
      Finite {u : X j → Y // OrientedLocal X L R s t j (z.2 (next.symm j))
        (z.2 j) (z.1 j) (z.1 (next.symm j)) u ∧ A j u} :=
    Finite.of_injective Subtype.val Subtype.val_injective
  rw [Nat.card_congr (orientedSewEquiv X next L R s t S T w A)]
  unfold OrientedTensor
  rw [Nat.card_sigma]
  simp_rw [Nat.card_pi]

open Equiv

/-- Prescribing different binary colors on two actual flags is possible
    precisely when they belong to different oriented cycles. -/
theorem sameCycle_iff_no_binary_probe {V : Type*} [Finite V]
    (p : Perm V) (x y : V) :
    p.SameCycle x y ↔ Nat.card {f : V → Bool //
      (∀ a, f (p a) = f a) ∧ f x = false ∧ f y = true} = 0 := by
  classical
  let q (v : V) : Quotient (Perm.SameCycle.setoid p) := Quotient.mk _ v
  constructor
  · intro h
    let : IsEmpty {f : V → Bool //
        (∀ a, f (p a) = f a) ∧ f x = false ∧ f y = true} := ⟨fun f => by
      obtain ⟨n,hn⟩ := h.exists_nat_pow_eq
      have inductiveConstant (n : ℕ) : f.val ((p ^ n) x) = f.val x := by
        induction n with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ', Perm.mul_apply, f.property.1, ih]
      have hc := inductiveConstant n
      rw [hn,f.property.2.1,f.property.2.2] at hc
      contradiction⟩
    exact Nat.card_of_isEmpty
  · intro h
    by_contra hne
    have hq : q x ≠ q y := fun e => hne (Quotient.exact e)
    let f (a : V) : Bool := if q a = q x then false else true
    have hf : ∀ a, f (p a) = f a := by
      intro a
      have he : q (p a) = q a := Quotient.sound ((Perm.SameCycle.refl p a).apply_left)
      simp only [f,he]
    let b : {f : V → Bool // (∀ a, f (p a) = f a) ∧ f x = false ∧ f y = true} :=
      ⟨f,hf,by simp [f],by simp [f,Ne.symm hq]⟩
    let : Nonempty {f : V → Bool // (∀ a, f (p a) = f a) ∧ f x = false ∧ f y = true} :=
      ⟨b⟩
    have hpos : 0 < Nat.card {f : V → Bool //
        (∀ a, f (p a) = f a) ∧ f x = false ∧ f y = true} := Nat.card_pos
    omega

/-- A two-color marked insertion on one site can be read off directly as the
    vanishing of a contracted partition function. This recovers the actual
    oriented test used for an owned ribbon, not its unmarked cycle length. -/
theorem marked_contraction [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    [∀ j, Finite (X j)] (next : J ≃ J) (L R : ∀ j, I → X j)
    (s t : ∀ j, X j → X j) (S T : Perm (Σ j, X j))
    (w : OrientedWiring X next L R s t S T) (j₀ : J) (a b : X j₀) :
    let A (j : J) (u : X j → Bool) := ∀ h : j₀ = j,
      u (h ▸ a) = false ∧ u (h ▸ b) = true
    (S*T).SameCycle ⟨j₀,a⟩ ⟨j₀,b⟩ ↔
      (∑ z : (J → I → Bool) × (J → I → Bool),
        ∏ j, Nat.card {u : X j → Bool // OrientedLocal X L R s t j
          (z.2 (next.symm j)) (z.2 j) (z.1 j) (z.1 (next.symm j)) u ∧ A j u}) = 0 := by
  classical
  dsimp only
  let A (j : J) (u : X j → Bool) := ∀ h : j₀ = j,
    u (h ▸ a) = false ∧ u (h ▸ b) = true
  rw [← oriented_partition X next L R s t S T w A, sameCycle_iff_no_binary_probe]
  have e : OrientedGlobal X S T A ≃
      {f : (Σ j, X j) → Bool // (∀ v, f ((S*T) v) = f v) ∧
        f ⟨j₀,a⟩ = false ∧ f ⟨j₀,b⟩ = true} :=
    ⟨fun f => ⟨f.val, f.property.1, f.property.2 j₀ rfl⟩,
     fun f => ⟨f.val, f.property.1, fun j h => by cases h; exact f.property.2⟩,
     fun _ => Subtype.ext rfl,fun _ => Subtype.ext rfl⟩
  rw [Nat.card_congr e]

#print axioms marked_contraction
#print axioms sameCycle_iff_no_binary_probe
#print axioms oriented_partition
end RibbonBrauerTrace

end D5.S3.Combinatorics.FacialRandomEmbeddings.MarkedDiamondContraction
