/- GID: D5/S3/Combinatorics/PartizanGame/Port/Mathlib/Small
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ported small-tree and small-set support lemmas for games. -/

/- Ported from vihdzp/combinatorial-games at immutable commit dc11058704f15d954193ec8d778d0bc67b6c839d.
   Modified by trureturing on 2026-12-29 for the D5/S3/Combinatorics/PartizanGame route and the pinned repository toolchain.
   Source custody: preserve upstream declarations and proof terms; only routing, headers, and this custody notice are local adaptations.
   Retirement condition: when this repository's pinned mathlib revision directly provides the equivalent Conway game quotient and the imported declarations used by LiangOctal.heap_even, retire this port and replace its imports with that pinned declaration.
   Copyright (c) 2025 upstream contributors. All rights reserved.
   Released under the Apache License, Version 2.0.
-/

/-
Copyright (c) 2025 Violeta Hernández Palacios. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Violeta Hernández Palacios
-/
module

public import Mathlib.Logic.Small.Defs

import Mathlib.Logic.Small.Set

/-!
# Tree with small sets of branches is small
-/

universe u

public section

open Set

variable {α : Type*} (r : α → α → Prop) [H : ∀ x, Small.{u} {y // r x y}]

private def level (x : α) : ℕ → Set α
  | 0 => {x}
  | n + 1 => ⋃₀ ((fun x ↦ {y | r x y}) '' level x n)

private theorem small_level (x : α) : ∀ n, Small.{u} (level r x n)
  | 0 => small_single _
  | n + 1 => by
    refine @small_sUnion _ _ ?_ ?_
    · have := small_level x n
      exact small_image ..
    · simp_all [coe_ofPred]

private theorem small_sUnion_level (x : α) : Small.{u} (⋃₀ range (level r x)) := by
  refine @small_sUnion _ _ ?_ ?_
  · exact small_range ..
  · simp [small_level]

instance small_transGen (x : α) : Small.{u} {y // Relation.TransGen r x y} := by
  refine @small_subset _ _ _ (fun y hy ↦ ?_) (small_sUnion_level r x)
  simp_rw [mem_sUnion, mem_range, exists_exists_eq_and]
  induction hy with
  | single =>
    use 1
    simpa [level]
  | tail hy hr IH =>
    obtain ⟨n, hn⟩ := IH
    use n + 1
    simpa [level] using ⟨_, hn, hr⟩

instance small_transGen' [∀ x, Small.{u} {y // r y x}] (x : α) :
    Small.{u} {y // Relation.TransGen r y x} := by
  simp_rw [← Relation.transGen_swap (r := r)]
  infer_instance

instance small_reflTransGen (x : α) : Small.{u} {y // Relation.ReflTransGen r x y} := by
  simp_rw [Relation.reflTransGen_iff_eq_or_transGen]
  exact @small_insert _ _ _ (small_transGen ..)

instance small_reflTransGen' [∀ x, Small.{u} {y // r y x}] (x : α) :
    Small.{u} {y // Relation.ReflTransGen r y x} := by
  simp_rw [← Relation.reflTransGen_swap (r := r)]
  infer_instance
