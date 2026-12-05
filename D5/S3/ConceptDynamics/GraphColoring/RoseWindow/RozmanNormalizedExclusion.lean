/- GID: D5/S3/ConceptDynamics/GraphColoring/RoseWindow/RozmanNormalizedExclusion
   generality: G
   mirror-B: none(waiver:explained-by-rozman-self-reverse-blueprint)
   mirror-E: none(waiver:unbounded-constructive-proof)
   anchors: []
   utility: none
   digest: Supporting results for the self-reverse distance magic obstruction for Rose window graphs. -/

import D5.S3.ConceptDynamics.GraphColoring.RoseWindow.RozmanPacketCounts

namespace Rozman

/-- The four reversal maps, indexed by half-turn, reflection, negative slope,
and positive slope. -/
def affineReversal {t : ℕ} (Q : ℤ) (j : Fin 4)
    (v : Bool × ZMod (24 * t)) : Bool × ZMod (24 * t) :=
  (![ (v.1, v.2 + 12 * (t : ZMod (24 * t))),
      packetInvolution Q (3 * (t : ℤ)^2 - 1) .reflection v,
      packetInvolution Q (3 * (t : ℤ)^2 - 1) .negativeSlope v,
      packetInvolution Q (3 * (t : ℤ)^2 - 1) .positiveSlope v ] :
    Fin 4 → Bool × ZMod (24 * t)) j

/-- The label set of the normalized graph on 48t vertices. -/
def NormalizedLabelValue (t : ℕ) :=
  {z : ℤ // Odd z ∧ 1 - 48 * (t : ℤ) ≤ z ∧ z ≤ 48 * (t : ℤ) - 1}

/-- The two literal open-neighborhood equations rule out every labeling
reversed by one of the four normalized affine maps. -/
theorem no_normalized_affine_labeling {t : ℕ} {Q : ℤ}
    (hq : Q = 6 * (t : ℤ) ∨ Q = -(6 * (t : ℤ))) (hq24 : Q % 24 = 6)
    (j : Fin 4) :
    ¬ ∃ l : (Bool × ZMod (24 * t)) ≃ NormalizedLabelValue t,
      KernelEquations (Q : ZMod (24 * t))
        (fun i => (l (false, i)).val) (fun i => (l (true, i)).val) ∧
      ∀ v, (l (affineReversal Q j v)).val = -(l v).val := by
  rintro ⟨l, hz, hr⟩
  have ht : Odd (t : ℤ) := by
    apply Int.odd_iff.mpr
    rcases hq with h | h <;> omega
  let : NeZero t := ⟨by intro h; subst t; simp at ht⟩
  let f : Bool × ZMod (24 * t) → ℤ := fun v => (l v).val
  let x : ZMod (24 * t) → ℤ := fun i => f (false, i)
  let y : ZMod (24 * t) → ℤ := fun i => f (true, i)
  have hf (v : Bool × ZMod (24 * t)) : Odd (f v) := (l v).prop.1
  have hbound (v : Bool × ZMod (24 * t)) : (f v).natAbs < 48 * t := by
    have hlow := (l v).prop.2.1
    have hhigh := (l v).prop.2.2
    change 1 - 48 * (t : ℤ) ≤ f v at hlow
    change f v ≤ 48 * (t : ℤ) - 1 at hhigh
    omega
  have hinj : Function.Injective f := fun _ _ h => l.injective (Subtype.ext h)
  have hpos (k : Fin (24 * t)) : ∃ v, f v = 2 * (k.val : ℤ) + 1 := by
    let z : NormalizedLabelValue t := ⟨2 * (k.val : ℤ) + 1, by
      refine ⟨⟨k.val, by ring⟩, ?_, ?_⟩ <;> have := k.isLt <;> omega⟩
    exact ⟨l.symm z, congrArg Subtype.val (l.apply_symm_apply z)⟩
  have hxy : layerLabel x y = f := by
    funext v
    rcases v with ⟨d, i⟩
    cases d <;> rfl
  have reject (kind : PacketKind)
      (h : ∀ v, f (packetInvolution Q (3 * (t : ℤ)^2-1) kind v) = -f v) : False := by
    apply no_normalized_packet_reversal ht hq hq24 (fun i => hf (false,i))
      (fun i => hf (true,i)) hz kind
    all_goals rw [hxy]
    · exact h
    · exact hinj
    · exact hbound
    · exact hpos
  fin_cases j
  · apply cyclic_no_halfTurn_reversal ht hq hq24 (fun i => hf (false,i))
      (fun i => hf (true,i)) hz
    intro i
    exact hr (false, i)
  · exact reject .reflection hr
  · exact reject .negativeSlope hr
  · exact reject .positiveSlope hr

end Rozman
