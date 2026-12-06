/- GID: D5/S3/Weil/ZetaCore/InstancePriorities
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   digest: Port the Zeta23 local instance-priority controls. -/

/- Ported from anthropics/zeta-23-lean commit 3635e74826a4c1fcece7d1cd2b6fa75e43a00510.
   Modified by trureturing. -/

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Lie.OfAssociative

/-!
# Module instance priority for zeta estimates

`LieAlgebra.toModule` has priority 10 so instance search can select the
normed-space `Module ℝ ℂ` needed by `IsBoundedSMul ℝ ℂ` and
`ContinuousSMul ℝ ℂ`. The Lie algebra instance remains available.

The priority applies in importers, including the local zero count,
Backlund definitions, and the strong prime number theorem prefix.
-/

attribute [instance 10] LieAlgebra.toModule
