/- GID: D5/S3/Combinatorics/AlgebraicComplexity/Nc/Grp/PutDef
   generality: G
   mirror-B: D5/B/S3/Combinatorics/AlgebraicComplexity/Nc/Grp/PutDef
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact algebraic circuit lower bounds, upstream Nc.Grp.PutDef. -/

-- Ported from https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Nc/Grp/PutDef.lean
-- Modified for host imports and Lean 4.35. License and NOTICE: docs/reports/licenses/anthropic-vp-vnp/
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import D5.S3.Combinatorics.AlgebraicComplexity.NS1.Lists

set_option autoImplicit false

/-!
# Writing units: definitions
-/

namespace Nc.Grp

open NS1 NS1.Tree

/-- The first `ub` bits, filled with zeros. -/
def padTake (ub : ℕ) (r : List Bool) : List Bool := r.take ub ++ List.replicate (ub - r.length) false

/-- Write the units of a string (with its final 1) at the keys; fail if the number of keys is wrong. -/
def putL (ub : ℕ) : List (List Bool) → List Bool → Tree → List Tree
  | [], r, t => if r = [] then [t] else []
  | k :: ks, r, t => if r = [] then [] else putL ub ks (r.drop ub) (tset k (ofBits (padTake ub r)) t)

/-- Write contents at keys. -/
def putAll : List (List Bool) → (ℕ → List Bool) → Tree → Tree
  | [], _, t => t
  | k :: ks, u, t => putAll ks (fun i => u (i + 1)) (tset k (ofBits (u 0)) t)

/-- Write several strings. -/
def putsL (ub : ℕ) : List (List (List Bool)) → List (List Bool) → Tree → List Tree
  | [], _, t => [t]
  | ks :: kss, strs, t => (putL ub ks (strs.headD []) t).flatMap (putsL ub kss strs.tail)

end Nc.Grp
