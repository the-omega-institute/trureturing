/- GID: D5/S3/ConceptDynamics/GraphColoring/RoseWindow/RozmanPacketCounts
   generality: G
   mirror-B: none(waiver:explained-by-rozman-self-reverse-blueprint)
   mirror-E: none(waiver:unbounded-constructive-proof)
   anchors: []
   utility: none
   digest: Normalized reversal packets have incompatible counts of signed odd residue classes. -/

import D5.S3.ConceptDynamics.GraphColoring.RoseWindow.RozmanPackets
import D5.S3.ConceptDynamics.GraphColoring.RoseWindow.RozmanMod32Counts

namespace Rozman

/-- Constructor correspondence with the independently checked residue certificate. -/
def PacketKind.certificateKind : PacketKind → Rozman38798.PacketKind
  | .reflection => .reflection
  | .negativeSlope => .negativeSlope
  | .positiveSlope => .positiveSlope

private theorem offsets_agree (kind : PacketKind) (seed : Seed) :
    Rozman38798.offsetTable kind.certificateKind seed = packetOffsets kind seed := by
  cases kind <;> rfl

private theorem signedClass_of_sameMagnitude {m : ℕ} (hm : 0 < m)
    {a b : ℤ} (h : a.natAbs = b.natAbs) :
    Rozman38798.signedResidueClass m a = Rozman38798.signedResidueClass m b := by
  rcases Int.natAbs_eq_natAbs_iff.mp h with rfl | rfl
  · rfl
  · exact Rozman38798.signedResidueClass_neg hm _

/-- Transfer the finite histogram along the actual packet-to-magnitude equivalence. -/
theorem classCounts_of_packetMagnitudes {t m : ℕ} (hm : m = 8 ∨ m = 16 ∨ m = 32)
    (kind : PacketKind) (seed : Seed) (centers : Centers t)
    (e : PacketPosition t ≃ Fin (24 * t))
    (he : ∀ z : PacketPosition t,
      (pairEntry (centers z.1 z.2.1) (packetOffsets kind seed z.1 z.2.2.1) z.2.2.2).natAbs =
        2 * (e z).val + 1) :
    Rozman38798.HasClassCounts m t kind.certificateKind seed centers := by
  intro j hj
  let f (z : ℤ) : ℕ := if Rozman38798.signedResidueClass m z = j then 1 else 0
  have hm' : 0 < m := by rcases hm with rfl | rfl | rfl <;> decide
  have hs := Fintype.sum_equiv e
    (fun z => f (pairEntry (centers z.1 z.2.1) (packetOffsets kind seed z.1 z.2.2.1) z.2.2.2))
    (fun i => f (2 * (i.val : ℤ) + 1)) (fun z => by
      have h := he z
      have hn : (2 * ((e z).val : ℤ) + 1).natAbs = 2 * (e z).val + 1 := by
        have hc : 2 * ((e z).val : ℤ) + 1 = (↑(2 * (e z).val + 1 : ℕ) : ℤ) := by push_cast; rfl
        rw [hc, Int.natAbs_natCast]
      unfold f
      rw [signedClass_of_sameMagnitude hm' (h.trans hn.symm)])
  have hs' := hs.trans (Rozman38798.positiveOddClassCount hm hj t)
  simpa only [Rozman38798.signedResidueCount, offsets_agree, Fintype.sum_prod_type,
    Fintype.sum_bool, pairEntry, Bool.false_eq_true, ite_false, ite_true, f, add_comm] using hs'

/-- The integer packet inputs of a normalized labeling satisfy every premise of the residue
certificate. -/
theorem no_normalized_packet_reversal {t : ℕ} [NeZero t] {q : ℤ} {x y : ZMod (24 * t) → ℤ}
    (ht : Odd (t : ℤ)) (hq : q = 6 * (t : ℤ) ∨ q = -(6 * (t : ℤ))) (hq24 : q % 24 = 6)
    (hx : ∀ i, Odd (x i)) (hy : ∀ i, Odd (y i)) (he : KernelEquations (q : ZMod (24 * t)) x y)
    (kind : PacketKind)
    (hreversal : ∀ v, layerLabel x y (packetInvolution q (3 * (t : ℤ) ^ 2 - 1) kind v) =
      -layerLabel x y v)
    (hinj : Function.Injective (layerLabel x y))
    (hbound : ∀ v, (layerLabel x y v).natAbs < 48 * t)
    (hpos : ∀ j : Fin (24 * t), ∃ v, layerLabel x y v = 2 * (j.val : ℤ) + 1) : False := by
  let d := cyclicIntegerDecomposition ht hq hq24 hx hy he
  have hodd (v : Bool × ZMod (24 * t)) : Odd (layerLabel x y v) := by
    rcases v with ⟨layer, i⟩
    cases layer
    · exact hx i
    · exact hy i
  obtain ⟨hb24, hb⟩ := positiveSlope_offset ht
  obtain ⟨hr, hf⟩ := packetConstraints d ht hq hq24 hb24 hb kind hreversal
  obtain ⟨e, hp⟩ := packetMagnitudes d ht hq24 kind hr hf hreversal hinj hodd hbound hpos
  let seed := packetSeed kind d.G
  let centers := packetCenters d kind
  have good : Rozman38798.PacketsOdd t kind.certificateKind seed centers := by
    intro k j l
    rw [offsets_agree]
    apply Int.odd_iff.mp
    apply Int.natAbs_odd.mp
    have h := hp (k, j, l, false)
    change (centers k j + packetOffsets kind seed k l).natAbs = _ at h
    rw [h]
    exact ⟨(e (k, j, l, false)).val, by omega⟩
  have ht' : t % 2 = 1 := by have h := Int.odd_iff.mp ht; omega
  exact Rozman38798.no_permissible_packets ht' _ seed centers good
    (classCounts_of_packetMagnitudes (by decide : 8 = 8 ∨ 8 = 16 ∨ 8 = 32) kind seed centers e hp)
    (classCounts_of_packetMagnitudes (by decide : 16 = 8 ∨ 16 = 16 ∨ 16 = 32) kind seed centers e hp)
    (classCounts_of_packetMagnitudes (by decide : 32 = 8 ∨ 32 = 16 ∨ 32 = 32) kind seed centers e hp)

end Rozman
