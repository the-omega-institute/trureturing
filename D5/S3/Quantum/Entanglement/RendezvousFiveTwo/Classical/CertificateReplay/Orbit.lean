/- GID: D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Orbit
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Orbit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Result.fiberBound; premises=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Orbit.orbit_cover
   digest: Complete descent coverage of all ten-bit selection masks. -/
import Batteries.Tactic.OpenPrivate
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalCertificate
namespace D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.Orbit
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalFiber
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalCertificate
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalSearch
open private Mask OrbitCover Certificate dense rows representatives swapMask normal key selected eligible countBetween countBetween_swap from D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalCertificate

def checkStep (a : Mask) (hint : Nat) : Bool :=
  if h : hint < 10 then decide ((swapMask ⟨hint,h⟩ a).val < a.val)
  else representatives.contains a

theorem stepSound (a : Mask) (hint : Nat) (h : checkStep a hint = true) :
    a ∈ representatives ∨ ∃ k : Fin 10, (swapMask k a).val < a.val := by
  unfold checkStep at h
  split at h
  · exact Or.inr ⟨_, of_decide_eq_true h⟩
  · exact Or.inl (by simpa using h)

def chunk (q : Nat) (hints : List Nat) : Bool :=
  (List.finRange 64).all fun r => checkStep (Fin.ofNat 1024 (64*q+r.val)) (hints[r.val]?.getD 10)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem orbit_0 : chunk 0 [10, 10, 0, 10, 3, 3, 0, 10, 1, 4, 0, 10, 10, 10, 0, 10, 3, 3, 3, 3, 3, 3, 3, 3, 1, 4, 1, 4, 3, 3, 10, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 3, 3, 0, 3, 1, 1, 0, 1, 1, 3, 0, 10] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem orbit_1 : chunk 1 [2, 5, 0, 7, 7, 7, 0, 7, 1, 4, 0, 10, 10, 10, 0, 10, 4, 4, 4, 4, 10, 10, 10, 10, 1, 4, 1, 4, 4, 4, 10, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 10, 10, 0, 10, 1, 1, 0, 1, 1, 4, 0, 10] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem orbit_2 : chunk 2 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem orbit_3 : chunk 3 [2, 5, 2, 5, 3, 3, 7, 7, 2, 4, 2, 5, 5, 5, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 3, 3, 10, 10, 2, 10, 2, 10, 3, 3, 10, 10, 2, 4, 2, 10, 10, 10, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 3, 3, 10, 10] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem orbit_4 : chunk 4 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem orbit_5 : chunk 5 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem orbit_6 : chunk 6 [2, 2, 0, 2, 3, 3, 0, 3, 2, 2, 0, 2, 3, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 3, 3, 3, 0, 3, 3, 3, 0, 3, 3, 3, 0, 3] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem orbit_7 : chunk 7 [2, 2, 0, 2, 2, 3, 0, 7, 2, 2, 0, 2, 2, 5, 0, 7, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 3, 3, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 3, 3, 3, 0, 3, 10, 10, 0, 10, 3, 3, 0, 10] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem orbit_8 : chunk 8 [1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem orbit_9 : chunk 9 [1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem orbit_10 : chunk 10 [2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 1, 3, 1, 3, 3, 3, 3, 3, 1, 1, 1, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 3, 3, 3, 3, 1, 1, 1, 1, 1, 3, 1, 3] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem orbit_11 : chunk 11 [2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 1, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 1, 4, 1, 4, 3, 3, 4, 4, 1, 1, 1, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 3, 3, 3, 3, 1, 1, 1, 1, 1, 3, 1, 4] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem orbit_12 : chunk 12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem orbit_13 : chunk 13 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem orbit_14 : chunk 14 [2, 2, 0, 2, 2, 2, 0, 2, 1, 2, 0, 2, 2, 2, 0, 2, 2, 2, 2, 2, 3, 3, 3, 3, 1, 2, 1, 2, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 3, 3, 0, 3, 1, 1, 0, 1, 1, 3, 0, 3] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem orbit_15 : chunk 15 [2, 2, 0, 2, 2, 2, 0, 2, 1, 2, 0, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 3, 2, 3, 1, 2, 1, 2, 2, 3, 2, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 2, 3, 0, 3, 1, 1, 0, 1, 1, 3, 0, 10] = true := by decide +kernel

private theorem allChunks (q : Fin 16) : ∃ hints, chunk q.val hints = true := by
  fin_cases q
  · exact ⟨_, orbit_0⟩
  · exact ⟨_, orbit_1⟩
  · exact ⟨_, orbit_2⟩
  · exact ⟨_, orbit_3⟩
  · exact ⟨_, orbit_4⟩
  · exact ⟨_, orbit_5⟩
  · exact ⟨_, orbit_6⟩
  · exact ⟨_, orbit_7⟩
  · exact ⟨_, orbit_8⟩
  · exact ⟨_, orbit_9⟩
  · exact ⟨_, orbit_10⟩
  · exact ⟨_, orbit_11⟩
  · exact ⟨_, orbit_12⟩
  · exact ⟨_, orbit_13⟩
  · exact ⟨_, orbit_14⟩
  · exact ⟨_, orbit_15⟩

theorem orbit_cover : OrbitCover := by
  intro a
  let q : Fin 16 := ⟨a.val / 64, by omega⟩
  let r : Fin 64 := ⟨a.val % 64, by omega⟩
  obtain ⟨hints,hq⟩ := allChunks q
  have hr := List.all_eq_true.mp hq r (List.mem_finRange r)
  have he : Fin.ofNat 1024 (64 * q.val + r.val) = a := by
    apply Fin.ext
    change (64 * (a.val / 64) + a.val % 64) % 1024 = a.val
    rw [Nat.div_add_mod, Nat.mod_eq_of_lt a.isLt]
  rw [he] at hr
  exact stepSound _ _ hr

end D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.Orbit
