/- GID: D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cat/Space
   generality: G
   mirror-B: D5/B/S3/Combinatorics/AlgebraicComplexity/Nc/Cat/Space
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact algebraic circuit lower bounds, upstream Nc.Cat.Space. -/

-- Ported from https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Nc/Cat/Space.lean
-- Modified for host imports and Lean 4.35. License and NOTICE: docs/reports/licenses/anthropic-vp-vnp/
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import D5.S3.Combinatorics.AlgebraicComplexity.Nc.Cat.Core

set_option autoImplicit false

/-!
# Formal midpoints

A helper for Proposition prop:space (Paper/Curvature.lean): the terms that name the iterated midpoints.
-/

open Filter Topology Finset

namespace Cat

/-- Formal midpoints. -/
inductive Term (V : Type) : Type
  | of : V → Term V
  | mid : Term V → Term V → Term V

namespace Term

variable {V : Type}

/-- The depth of a term. -/
def depth : Term V → ℕ
  | of _ => 0
  | mid s t => max s.depth t.depth + 1

/-- The first letter of a term. -/
def base : Term V → V
  | of v => v
  | mid s _ => s.base

/-- Where the terms of depth at most `n+1` stand when a new point is added for every pair of terms of depth at most `n`. -/
def place (n : ℕ) (s : Term V) : Term V ⊕ (Term V × Term V) :=
  if s.depth ≤ n then Sum.inl s else
    match s with
    | of v => Sum.inl (of v)
    | Term.mid a b => Sum.inr (a, b)

end Term

end Cat
