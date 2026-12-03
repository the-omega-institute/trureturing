/- GID: D5/S3/Combinatorics/AlgebraicComplexity/Nc/Price/LawF
   generality: G
   mirror-B: D5/B/S3/Combinatorics/AlgebraicComplexity/Nc/Price/LawF
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact algebraic circuit lower bounds, upstream Nc.Price.LawF. -/

-- Ported from https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Nc/Price/LawF.lean
-- Modified for host imports and Lean 4.35. License and NOTICE: docs/reports/licenses/anthropic-vp-vnp/
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import D5.S3.Combinatorics.AlgebraicComplexity.Nc.Price.Law

set_option autoImplicit false

/-!
# Identities with slots of one bit

The identities `WireId` in the form of `Nc.G.Law` (slots of one bit, all roles see all copies).
-/

namespace Nc.Price

open Ov Finset

/-- An identity that rewrites wires of one bit (slots): the form of `Nc.G.Law.law`. -/
def BitId (R : Type) [CommRing R] {V S N ι : Type} [Fintype V] [Fintype S] [Fintype N]
    [DecidableEq N] [Fintype ι] (a b : S → V) (c d : N → V) (len : ι → N → ℕ)
    (tab : ∀ (p : V) (i : ι), ({e // a e = p ∨ b e = p} → Bool) →
      ((ν : {ν // c ν = p ∨ d ν = p}) → Fin (len i ν) → Bool) → R) : Prop :=
  ∀ X : V → S → Bool, (if ∀ e, X (a e) e = X (b e) e then (1 : R) else 0) =
    ∑ i, ∑ g : ∀ ν, Fin (len i ν) → Bool, ∏ p, tab p i (fun e => X p e) (fun ν => g ν)

/-- Wires of several bits are several wires of one bit. -/
theorem WireId.bitId {R : Type} [CommRing R] {V E N ι : Type} [Fintype V] [Fintype E] [Fintype N]
    [DecidableEq N] [Fintype ι] {a b : E → V} {c d : N → V} {n : E → ℕ} {len : ι → N → ℕ}
    {tab : ∀ (i : ι) (p : V), (∀ e : {e // a e = p ∨ b e = p}, Fin (n e) → Bool) →
      (∀ ν : {ν // c ν = p ∨ d ν = p}, Fin (len i ν) → Bool) → R}
    (h : WireId R a b c d n len tab) :
    BitId R (fun s : Σ e, Fin (n e) => a s.1) (fun s : Σ e, Fin (n e) => b s.1) c d len
      (fun p i x g => tab i p (fun e k => x ⟨⟨e.1, k⟩, e.2⟩) g) := by
  intro X
  have h1 := h fun p e k => X p ⟨e.1, k⟩
  rw [← h1]
  congr 1
  refine propext ⟨fun h e => ?_, fun h s => ?_⟩
  · funext k
    exact h ⟨e, k⟩
  · exact congr_fun (h s.1) s.2

end Nc.Price
