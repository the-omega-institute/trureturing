/- GID: D5/S3/ConceptDynamics/Coding/DecisionTrees/PermutationQueryOrder
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Coding/DecisionTrees/PermutationQueryOrder
   mirror-E: none(waiver:noncomputable-permutation-query-recovery)
   anchors: []
   utility: none
   digest: Exact order and sharp cardinal threshold for two queries of independent permutations. -/

import D5.S3.ConceptDynamics.Restoration.TargetRecoveryCriterion
import Mathlib.Logic.Equiv.Basic

set_option autoImplicit false

namespace D5.S3.ConceptDynamics.Coding.DecisionTrees.PermutationQueryOrder

open D5.S3.ConceptDynamics.Restoration.TargetRecoveryCriterion

abbrev Input (I : Type*) := Equiv.Perm I × Equiv.Perm I
abbrev Key (I : Type*) := Bool × I

def answer {I : Type*} (p : Input I) (k : Key I) : I :=
  if k.1 then p.2 k.2 else p.1 k.2

def transcript {I : Type*} (k : Key I) (next : I → Key I) (p : Input I) : I × I :=
  (answer p k, answer p (next (answer p k)))

def target {I : Type*} (x : I) (p : Input I) : I := p.2 (p.1 x)

variable {I : Type*}

private def chainKey (x : I) (p : Input I) (b : Bool) : Key I :=
  (b, if b then p.1 x else x)

private theorem missed_entry
    (x : I) (k : Key I) (next : I → Key I) (p : Input I) (b : Bool)
    (hs : ∃ v : I, v ≠ (chainKey x p b).2 ∧
      (k.1 = b → v ≠ k.2) ∧ ((next (answer p k)).1 = b → v ≠ (next (answer p k)).2))
    (hk : k ≠ chainKey x p b) (hl : next (answer p k) ≠ chainKey x p b) :
    ∃ q : Input I, transcript k next q = transcript k next p ∧ target x q ≠ target x p := by
  classical
  obtain ⟨v, hv, hk', hl'⟩ := hs
  let j := (chainKey x p b).2
  let q : Input I :=
    if b then (p.1, (Equiv.swap j v).trans p.2) else ((Equiv.swap j v).trans p.1, p.2)
  have keep (m : Key I) (hm : m ≠ chainKey x p b) (hm' : m.1 = b → v ≠ m.2) :
      answer q m = answer p m := by
    by_cases he : m.1 = b
    · have hj : m.2 ≠ j := fun h => hm (Prod.ext he h)
      have hv' := (hm' he).symm
      cases b <;> simp [q, answer, he, Equiv.swap_apply_of_ne_of_ne hj hv']
    · cases b <;> cases ht : m.1 <;> simp_all [q, answer]
  refine ⟨q, ?_, ?_⟩
  · unfold transcript
    rw [keep k hk hk', keep _ hl hl']
  · cases b <;> simp_all [q, target, j, chainKey]

private theorem both_tables_queried
    (room : ∀ u v : I, ∃ w, w ≠ u ∧ w ≠ v)
    (x : I) (k : Key I) (next : I → Key I)
    (sound : ∀ ⦃p q : Input I⦄, transcript k next p = transcript k next q →
      target x p = target x q) (p : Input I) :
    k.1 ≠ (next (answer p k)).1 := by
  intro eq
  let b := !k.1
  have hk : k.1 ≠ b := by cases h : k.1 <;> simp [b, h]
  have hl : (next (answer p k)).1 ≠ b := by rwa [← eq]
  obtain ⟨v, hv, _⟩ := room (chainKey x p b).2 (chainKey x p b).2
  obtain ⟨q, he, hn⟩ :=
    missed_entry x k next p b ⟨v, hv, fun e => False.elim (hk e), fun e => False.elim (hl e)⟩
      (fun e => hk (congrArg Prod.fst e)) (fun e => hl (congrArg Prod.fst e))
  exact hn (sound he)

theorem exact_order_of_three
    (room : ∀ u v : I, ∃ w, w ≠ u ∧ w ≠ v)
    (x : I) (k : Key I) (next : I → Key I) :
    (∃ decode : I × I → I, target x = decode ∘ transcript k next) ↔
      k = (false, x) ∧ ∀ t, next t = (true, t) := by
  classical
  refine (target_recovery_criterion (transcript k next) (target x)).1.trans ?_
  constructor
  · intro sound
    have enforce (p : Input I) (b : Bool) :
        k = chainKey x p b ∨ next (answer p k) = chainKey x p b := by
      by_contra! deny
      have hn := both_tables_queried room x k next sound p
      have hv : ∃ v, v ≠ (chainKey x p b).2 ∧
          (k.1 = b → v ≠ k.2) ∧ ((next (answer p k)).1 = b → v ≠ (next (answer p k)).2) := by
        by_cases he : k.1 = b
        · obtain ⟨v, hv, hk⟩ := room (chainKey x p b).2 k.2
          exact ⟨v, hv, fun _ => hk, fun h => False.elim (hn (he.trans h.symm))⟩
        · obtain ⟨v, hv, hl⟩ := room (chainKey x p b).2 (next (answer p k)).2
          exact ⟨v, hv, fun h => False.elim (he h), fun _ => hl⟩
      obtain ⟨q, he, hh⟩ := missed_entry x k next p b hv deny.1 deny.2
      exact hh (sound he)
    have hk : k = (false,x) := by
      by_contra he
      obtain ⟨v, hv, _⟩ := room k.2 k.2
      let p : Input I := (Equiv.swap x v, 1)
      have hB : k ≠ chainKey x p true := fun h =>
        hv (by simpa [chainKey, p] using (congrArg Prod.snd h).symm)
      have h1 := (enforce p false).resolve_left he
      have h2 := (enforce p true).resolve_left hB
      exact Bool.false_ne_true (congrArg Prod.fst (h1.symm.trans h2))
    refine ⟨hk, fun t => ?_⟩
    have h := enforce (Equiv.swap x t,1) true
    simpa [chainKey, answer, hk] using h
  · rintro ⟨rfl, hn⟩ p q e
    simpa [transcript, target, answer, hn] using congrArg Prod.snd e

theorem two_element_reverse (e : I ≃ Bool) (x b : I) :
    ∃ decode : I × I → I, target x = decode ∘ transcript (true, b) (fun _ => (false, x)) := by
  classical
  let other (v : I) := e.symm (!e v)
  refine ⟨fun t => if t.2 = b then t.1 else other t.1, ?_⟩
  funext p
  change p.2 (p.1 x) = (if p.1 x = b then p.2 b else other (p.2 b))
  split
  · rename_i h
    rw [h]
  · rename_i h
    apply e.injective
    simp only [other, Equiv.apply_symm_apply]
    have hn : e (p.2 (p.1 x)) ≠ e (p.2 b) := fun h' => h (p.2.injective (e.injective h'))
    cases hr : e (p.2 b) <;> cases ht : e (p.2 (p.1 x)) <;> simp_all




end D5.S3.ConceptDynamics.Coding.DecisionTrees.PermutationQueryOrder
