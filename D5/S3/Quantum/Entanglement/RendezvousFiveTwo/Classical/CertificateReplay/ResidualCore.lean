/- GID: D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ResidualCore
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ResidualCore
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Result.fiberBound; instance=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Result.fiberBound
   digest: Reduction of each residual win bound to the sound best-response replay. -/
import Batteries.Tactic.OpenPrivate
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalCertificate

namespace D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualCore
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalFiber
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalSearch
open private Mask OrbitCover Certificate dense rows representatives swapMask normal key selected eligible countBetween countBetween_swap from D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalCertificate
open private indices meeting_eq remainderWins atMeeting remainder_le remainder_swap from D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalCertificate
open Finset
open scoped BigOperators
def admissibleChoice (b : Mask) (y : V) : List V :=
  if (selected b).contains y then [0] else indices.filter (fun z => z != 0 && legal y z)

theorem admissibleChoice_cover (b : Mask) (g : V → V)
    (hg : ∀ x, legal x (g x) = true) (hb : ∀ x, x ∈ selected b ↔ g x = 0) (y : V) :
    g y ∈ admissibleChoice b y := by
  by_cases hy : g y = 0
  · simp [admissibleChoice, (hb y).mpr hy, hy]
  · have hm : y ∉ selected b := fun h => hy ((hb y).mp h)
    simp [admissibleChoice, hm, indices, hy, hg y]

def hintedCheck (a b : Mask) (reverse : Bool) (hint : Hint V) : Bool :=
  let e := countBetween a b
  decide (e ≤ 36) &&
    if reverse then replay (36 - e) (admissibleChoice a) 16 (rows b a) hint
    else replay (36 - e) (admissibleChoice b) 16 (rows a b) hint

theorem hintedCheck_sound (a b : Mask) (f g : V → V)
    (hf : ∀ x, legal x (f x) = true) (hg : ∀ x, legal x (g x) = true)
    (ha : ∀ x, x ∈ selected a ↔ f x = 0) (hb : ∀ x, x ∈ selected b ↔ g x = 0)
    (reverse : Bool) (hint : Hint V)
    (hc : hintedCheck a b reverse hint = true) : (winPairs f g).card ≤ 36 := by
  have he := meeting_eq a b f g ha hb
  have hsum : (atMeeting f g 0).card + (remainderWins f g).card = (winPairs f g).card :=
    Finset.card_filter_add_card_filter_not _
  unfold hintedCheck at hc
  simp only [Bool.and_eq_true] at hc
  have ht := hc
  have he36 : countBetween a b ≤ 36 := of_decide_eq_true ht.1
  have hres : (remainderWins f g).card ≤ 36 - countBetween a b := by
    cases reverse
    · exact (remainder_le a b f g hf hg ha hb).trans
        (replay_sound _ _ g (admissibleChoice_cover b g hg hb) _ _ _ ht.2)
    · rw [remainder_swap]
      exact (remainder_le b a g f hg hf hb ha).trans
        (replay_sound _ _ f (admissibleChoice_cover a f hf ha) _ _ _ ht.2)
  omega



end D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualCore
