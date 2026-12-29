/- GID: D5/S3/Combinatorics/PartizanGame/Port/Tactic/Register
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ported the game comparison simp-attribute registration. -/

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

public meta import Lean.Meta.Tactic.Simp.Simproc
meta import Lean.Meta.Tactic.Simp.Attr
import Lean.Meta.Tactic.Simp.RegisterCommand

/-!
We register a `simp` attribute for the `game_cmp` tactic. This needs to be done in a separate file
to where the tactic is defined.
-/

/-- Simp attribute for lemmas used in `game_cmp`. -/
register_simp_attr game_cmp
