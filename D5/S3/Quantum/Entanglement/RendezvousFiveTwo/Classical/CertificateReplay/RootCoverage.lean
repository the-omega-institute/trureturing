/- GID: D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/RootCoverage
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/RootCoverage
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Result.fiberBound; premises=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/RootCoverage.root_covered
   digest: Complete coverage of dense normal ordered mask pairs. -/
import Batteries.Tactic.OpenPrivate
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.CoverCore
namespace D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.RootCoverage
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalFiber
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalCertificate
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalSearch
open private Mask OrbitCover Certificate dense rows representatives swapMask normal key selected eligible countBetween countBetween_swap from D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalCertificate
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.CoverCore

def caseList (a : Mask) : List Mask :=
  match a.val with
  | 63 => [960, 961, 963, 972]
  | 79 => [956]
  | 95 => [884, 980, 996, 1012, 1014, 1022]
  | 119 => [1008]
  | 127 => [981, 982, 983, 990, 991, 1012, 1013, 1015, 1023]
  | 222 => [1022]
  | 223 => [510, 830, 878, 886, 894, 895, 1022, 1023]
  | 231 => [760]
  | 239 => [764, 765, 766, 767, 956, 957, 958, 959, 1004, 1005, 1006, 1007, 1013, 1014, 1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022, 1023]
  | 254 => [510, 511, 990, 991, 1006, 1007, 1022, 1023]
  | 255 => [494, 495, 506, 507, 510, 511, 878, 879, 886, 887, 894, 895, 974, 975, 990, 991, 998, 999, 1003, 1004, 1005, 1006, 1007, 1022, 1023]
  | 504 => [511]
  | 505 => [507, 510, 511, 895, 1019, 1022, 1023]
  | 507 => [507, 509, 511, 759, 766, 767, 955, 959, 1016, 1017, 1019, 1020, 1021, 1023]
  | 511 => [511, 767, 1016, 1017, 1019, 1023]
  | 1023 => [1023]
  | _ => []

/-- A witness eliminating a candidate pair by a strict improvement, or recording
its inclusion in the list of normal cases. -/
def reject (a b : Mask) (hint : Nat) : Bool :=
  if hint = 20 then decide (key b a < key a b)
  else if h : hint < 10 then
    decide (key (swapMask ⟨hint,h⟩ a) (swapMask ⟨hint,h⟩ b) < key a b)
  else if h : hint - 10 < 10 then
    decide (key (swapMask ⟨hint-10,h⟩ b) (swapMask ⟨hint-10,h⟩ a) < key a b)
  else (caseList a).contains b

theorem reject_sound (a b : Mask) (hint : Nat) (ha : normal a b)
    (hc : reject a b hint = true) : b ∈ caseList a := by
  unfold reject at hc
  split at hc
  · exact False.elim ((Nat.not_lt_of_ge ha.1) (of_decide_eq_true hc))
  · split at hc
    · exact False.elim ((Nat.not_lt_of_ge (ha.2 _).1) (of_decide_eq_true hc))
    · split at hc
      · exact False.elim ((Nat.not_lt_of_ge (ha.2 _).2) (of_decide_eq_true hc))
      · exact by simpa using hc

def checkCandidates (a : Mask) (xs : List (Nat × Nat)) : Bool :=
  (xs.map Prod.fst == candidates (weights a) (threshold a)) &&
    xs.all (fun p => decide (p.1 < 1024) && reject a (Fin.ofNat 1024 p.1) p.2)

theorem checkCandidates_sound (a b : Mask) (xs : List (Nat × Nat))
    (hc : checkCandidates a xs = true) (hd : dense a b = true) (hn : normal a b) :
    b ∈ caseList a := by
  unfold checkCandidates at hc
  simp only [Bool.and_eq_true] at hc
  have h := hc
  have he : xs.map Prod.fst = candidates (weights a) (threshold a) := beq_iff_eq.mp h.1
  have hb := dense_candidates a b hd
  rw [← he] at hb
  obtain ⟨⟨v,k⟩,hv,hvb⟩ := List.mem_map.mp hb
  have hpair := List.all_eq_true.mp h.2 (v,k) hv
  simp only [Bool.and_eq_true] at hpair
  have hh := hpair.2
  have hfin : Fin.ofNat 1024 v = b := by
    apply Fin.ext
    change v % 1024 = b.val
    change v = b.val at hvb
    rw [hvb, Nat.mod_eq_of_lt b.isLt]
  rw [hfin] at hh
  exact reject_sound a b k hn hh

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_1 : checkCandidates 1 [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_3 : checkCandidates 3 [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_7 : checkCandidates 7 [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_11 : checkCandidates 11 [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_12 : checkCandidates 12 [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_13 : checkCandidates 13 [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_15 : checkCandidates 15 [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_30 : checkCandidates 30 [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_31 : checkCandidates 31 [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_63 : checkCandidates 63 [(960, 21), (992, 0), (976, 3), (1008, 1), (968, 1), (1000, 0), (984, 1), (964, 3), (996, 0), (980, 3), (972, 21), (962, 0), (994, 0), (978, 3), (970, 0), (966, 0), (961, 21), (993, 0), (977, 3), (969, 4), (965, 3), (963, 21)] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_75 : checkCandidates 75 [(948, 19)] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_76 : checkCandidates 76 [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_77 : checkCandidates 77 [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_79 : checkCandidates 79 [(948, 19), (1012, 7), (956, 21)] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_84 : checkCandidates 84 [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_85 : checkCandidates 85 [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_86 : checkCandidates 86 [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_87 : checkCandidates 87 [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_94 : checkCandidates 94 [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_95 : checkCandidates 95 [(1008, 4), (996, 21), (980, 21), (948, 19), (884, 21), (1012, 21), (1020, 4), (1014, 21), (1022, 21)] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_116 : checkCandidates 116 [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_117 : checkCandidates 117 [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_119 : checkCandidates 119 [(1008, 21)] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_127 : checkCandidates 127 [(992, 0), (976, 4), (1008, 1), (1016, 1), (964, 19), (996, 0), (980, 19), (1012, 21), (1004, 0), (988, 4), (1020, 1), (1010, 0), (1018, 0), (998, 0), (982, 21), (1014, 0), (1006, 0), (990, 21), (1022, 0), (1009, 1), (1017, 1), (997, 0), (981, 21), (1013, 21), (1005, 0), (989, 4), (1021, 4), (1011, 1), (1019, 1), (999, 0), (983, 21), (1015, 21), (1007, 0), (991, 21), (1023, 21)] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_222 : checkCandidates 222 [(1022, 21)] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_223 : checkCandidates 223 [(1016, 4), (1012, 3), (1004, 5), (956, 3), (892, 4), (1020, 3), (1010, 3), (1002, 5), (954, 3), (890, 4), (1018, 4), (998, 7), (950, 3), (886, 21), (1014, 3), (942, 3), (878, 21), (1006, 7), (990, 5), (830, 21), (958, 3), (894, 21), (766, 4), (510, 21), (1022, 21), (1021, 3), (1019, 4), (1015, 3), (1007, 7), (959, 3), (895, 21), (1023, 21)] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_225 : checkCandidates 225 [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_227 : checkCandidates 227 [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_230 : checkCandidates 230 [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_231 : checkCandidates 231 [(760, 21)] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_235 : checkCandidates 235 [(948, 19)] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_236 : checkCandidates 236 [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_237 : checkCandidates 237 [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_238 : checkCandidates 238 [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_239 : checkCandidates 239 [(1016, 21), (1012, 19), (1004, 21), (956, 21), (764, 21), (1020, 21), (1018, 21), (1014, 21), (1006, 21), (958, 21), (766, 21), (1022, 21), (1017, 21), (1013, 21), (1005, 21), (957, 21), (765, 21), (1021, 21), (1019, 21), (1015, 21), (1007, 21), (959, 21), (767, 21), (1023, 21)] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_254 : checkCandidates 254 [(1020, 3), (1018, 4), (1014, 3), (1006, 21), (990, 21), (766, 4), (510, 21), (1022, 21), (1021, 3), (1019, 4), (1015, 3), (1007, 21), (991, 21), (767, 4), (511, 21), (1023, 21)] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_255 : checkCandidates 255 [(1008, 3), (1000, 4), (1016, 4), (996, 3), (1012, 3), (1004, 21), (988, 3), (956, 3), (892, 4), (764, 3), (508, 3), (1020, 3), (994, 12), (1010, 3), (1002, 12), (986, 4), (954, 3), (890, 4), (762, 4), (506, 21), (1018, 4), (998, 21), (982, 3), (950, 3), (886, 21), (758, 3), (502, 3), (1014, 3), (974, 21), (942, 3), (878, 21), (750, 4), (494, 21), (1006, 21), (990, 21), (958, 3), (894, 21), (766, 4), (510, 21), (1022, 21), (1009, 3), (1001, 4), (1017, 4), (997, 3), (1013, 3), (1005, 21), (989, 3), (957, 3), (893, 4), (765, 3), (509, 3), (1021, 3), (995, 12), (1011, 3), (1003, 21), (987, 4), (955, 3), (891, 4), (763, 4), (507, 21), (1019, 4), (999, 21), (983, 3), (951, 3), (887, 21), (759, 3), (503, 3), (1015, 3), (975, 21), (943, 3), (879, 21), (751, 4), (495, 21), (1007, 21), (991, 21), (959, 3), (895, 21), (767, 4), (511, 21), (1023, 21)] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_504 : checkCandidates 504 [(511, 21)] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_505 : checkCandidates 505 [(510, 21), (1022, 21), (509, 3), (1021, 3), (507, 21), (1019, 21), (503, 20), (1015, 3), (495, 20), (1007, 7), (447, 20), (959, 3), (383, 20), (895, 21), (511, 21), (1023, 21)] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_507 : checkCandidates 507 [(1016, 21), (1012, 7), (956, 18), (508, 13), (1020, 21), (1010, 0), (954, 0), (506, 20), (1018, 0), (950, 0), (502, 20), (1014, 0), (1006, 0), (990, 7), (446, 20), (958, 0), (894, 0), (766, 21), (510, 0), (1022, 0), (1009, 7), (953, 18), (505, 20), (1017, 21), (949, 18), (501, 20), (1013, 7), (1005, 0), (989, 7), (445, 20), (957, 18), (893, 0), (765, 14), (509, 21), (1021, 21), (947, 18), (499, 20), (1011, 7), (1003, 0), (987, 7), (443, 20), (955, 21), (891, 0), (763, 14), (507, 21), (1019, 21), (999, 0), (983, 7), (439, 20), (951, 18), (887, 0), (759, 21), (503, 20), (1015, 7), (943, 0), (495, 20), (1007, 0), (927, 7), (479, 20), (991, 7), (831, 0), (703, 14), (447, 20), (959, 21), (383, 20), (895, 0), (255, 20), (767, 21), (511, 21), (1023, 21)] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_511 : checkCandidates 511 [(1008, 3), (1000, 0), (984, 7), (952, 3), (888, 0), (760, 14), (504, 20), (1016, 21), (1012, 3), (1004, 0), (988, 3), (956, 3), (892, 0), (764, 3), (508, 20), (1020, 3), (1010, 0), (1002, 0), (986, 7), (954, 0), (890, 0), (762, 14), (506, 20), (1018, 0), (998, 0), (982, 3), (950, 0), (886, 0), (758, 3), (502, 20), (1014, 0), (974, 0), (942, 0), (878, 0), (750, 12), (494, 20), (1006, 0), (926, 3), (862, 0), (734, 14), (478, 20), (990, 7), (830, 0), (702, 3), (446, 20), (958, 0), (638, 0), (382, 20), (894, 0), (254, 20), (766, 14), (510, 20), (1022, 0), (1009, 3), (1001, 0), (985, 7), (953, 3), (889, 0), (761, 14), (505, 20), (1017, 21), (997, 0), (981, 3), (949, 3), (885, 0), (757, 3), (501, 20), (1013, 3), (973, 7), (941, 0), (877, 0), (749, 12), (493, 20), (1005, 0), (925, 3), (861, 0), (733, 3), (477, 20), (989, 3), (829, 0), (701, 3), (445, 20), (957, 3), (637, 11), (381, 20), (893, 0), (253, 20), (765, 3), (509, 20), (1021, 3), (995, 0), (979, 3), (947, 3), (883, 0), (755, 3), (499, 20), (1011, 3), (971, 7), (939, 0), (875, 0), (747, 12), (491, 20), (1003, 0), (923, 3), (859, 0), (731, 14), (475, 20), (987, 7), (827, 0), (699, 3), (443, 20), (955, 3), (635, 11), (379, 20), (891, 0), (251, 20), (763, 14), (507, 20), (1019, 21), (999, 0), (983, 3), (951, 3), (887, 0), (759, 3), (503, 20), (1015, 3), (975, 7), (943, 0), (879, 0), (751, 12), (495, 20), (1007, 0), (927, 3), (863, 0), (735, 14), (479, 20), (991, 7), (831, 0), (703, 3), (447, 20), (959, 3), (639, 11), (383, 20), (895, 0), (255, 20), (767, 21), (511, 21), (1023, 21)] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem root_1023 : checkCandidates 1023 [(1016, 20), (1012, 20), (1004, 20), (988, 20), (956, 20), (892, 20), (764, 20), (508, 20), (1020, 20), (1010, 20), (1002, 20), (986, 20), (954, 20), (890, 20), (762, 20), (506, 20), (1018, 20), (998, 20), (982, 20), (950, 20), (886, 20), (758, 20), (502, 20), (1014, 20), (974, 20), (942, 20), (878, 20), (750, 20), (494, 20), (1006, 20), (926, 20), (862, 20), (734, 20), (478, 20), (990, 20), (830, 20), (702, 20), (446, 20), (958, 20), (638, 20), (382, 20), (894, 20), (254, 20), (766, 20), (510, 20), (1022, 20), (1009, 20), (1001, 20), (985, 20), (953, 20), (889, 20), (761, 20), (505, 20), (1017, 20), (997, 20), (981, 20), (949, 20), (885, 20), (757, 20), (501, 20), (1013, 20), (973, 20), (941, 20), (877, 20), (749, 20), (493, 20), (1005, 20), (925, 20), (861, 20), (733, 20), (477, 20), (989, 20), (829, 20), (701, 20), (445, 20), (957, 20), (637, 20), (381, 20), (893, 20), (253, 20), (765, 20), (509, 20), (1021, 20), (995, 20), (979, 20), (947, 20), (883, 20), (755, 20), (499, 20), (1011, 20), (971, 20), (939, 20), (875, 20), (747, 20), (491, 20), (1003, 20), (923, 20), (859, 20), (731, 20), (475, 20), (987, 20), (827, 20), (699, 20), (443, 20), (955, 20), (635, 20), (379, 20), (891, 20), (251, 20), (763, 20), (507, 20), (1019, 20), (967, 20), (935, 20), (871, 20), (743, 20), (487, 20), (999, 20), (919, 20), (855, 20), (727, 20), (471, 20), (983, 20), (823, 20), (695, 20), (439, 20), (951, 20), (631, 20), (375, 20), (887, 20), (247, 20), (759, 20), (503, 20), (1015, 20), (911, 20), (847, 20), (719, 20), (463, 20), (975, 20), (815, 20), (687, 20), (431, 20), (943, 20), (623, 20), (367, 20), (879, 20), (239, 20), (751, 20), (495, 20), (1007, 20), (799, 20), (671, 20), (415, 20), (927, 20), (607, 20), (351, 20), (863, 20), (223, 20), (735, 20), (479, 20), (991, 20), (575, 20), (319, 20), (831, 20), (191, 20), (703, 20), (447, 20), (959, 20), (127, 20), (639, 20), (383, 20), (895, 20), (255, 20), (767, 20), (511, 20), (1023, 21)] = true := by decide +kernel

theorem root_covered (a : Mask) (ha : a ∈ representatives) (b : Mask)
    (hd : dense a b = true) (hn : normal a b) : b ∈ caseList a := by
  simp only [representatives, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hscore := dense_candidates 0 b hd
    have hz : candidates (weights 0) (threshold 0) = [0] := by decide +kernel
    rw [hz] at hscore
    have hb : b = 0 := Fin.ext (by simpa using hscore)
    subst b
    exact False.elim ((by decide : dense 0 0 ≠ true) hd)
  · exact checkCandidates_sound _ _ _ root_1 hd hn
  · exact checkCandidates_sound _ _ _ root_3 hd hn
  · exact checkCandidates_sound _ _ _ root_7 hd hn
  · exact checkCandidates_sound _ _ _ root_11 hd hn
  · exact checkCandidates_sound _ _ _ root_12 hd hn
  · exact checkCandidates_sound _ _ _ root_13 hd hn
  · exact checkCandidates_sound _ _ _ root_15 hd hn
  · exact checkCandidates_sound _ _ _ root_30 hd hn
  · exact checkCandidates_sound _ _ _ root_31 hd hn
  · exact checkCandidates_sound _ _ _ root_63 hd hn
  · exact checkCandidates_sound _ _ _ root_75 hd hn
  · exact checkCandidates_sound _ _ _ root_76 hd hn
  · exact checkCandidates_sound _ _ _ root_77 hd hn
  · exact checkCandidates_sound _ _ _ root_79 hd hn
  · exact checkCandidates_sound _ _ _ root_84 hd hn
  · exact checkCandidates_sound _ _ _ root_85 hd hn
  · exact checkCandidates_sound _ _ _ root_86 hd hn
  · exact checkCandidates_sound _ _ _ root_87 hd hn
  · exact checkCandidates_sound _ _ _ root_94 hd hn
  · exact checkCandidates_sound _ _ _ root_95 hd hn
  · exact checkCandidates_sound _ _ _ root_116 hd hn
  · exact checkCandidates_sound _ _ _ root_117 hd hn
  · exact checkCandidates_sound _ _ _ root_119 hd hn
  · exact checkCandidates_sound _ _ _ root_127 hd hn
  · exact checkCandidates_sound _ _ _ root_222 hd hn
  · exact checkCandidates_sound _ _ _ root_223 hd hn
  · exact checkCandidates_sound _ _ _ root_225 hd hn
  · exact checkCandidates_sound _ _ _ root_227 hd hn
  · exact checkCandidates_sound _ _ _ root_230 hd hn
  · exact checkCandidates_sound _ _ _ root_231 hd hn
  · exact checkCandidates_sound _ _ _ root_235 hd hn
  · exact checkCandidates_sound _ _ _ root_236 hd hn
  · exact checkCandidates_sound _ _ _ root_237 hd hn
  · exact checkCandidates_sound _ _ _ root_238 hd hn
  · exact checkCandidates_sound _ _ _ root_239 hd hn
  · exact checkCandidates_sound _ _ _ root_254 hd hn
  · exact checkCandidates_sound _ _ _ root_255 hd hn
  · exact checkCandidates_sound _ _ _ root_504 hd hn
  · exact checkCandidates_sound _ _ _ root_505 hd hn
  · exact checkCandidates_sound _ _ _ root_507 hd hn
  · exact checkCandidates_sound _ _ _ root_511 hd hn
  · exact checkCandidates_sound _ _ _ root_1023 hd hn

end D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.RootCoverage
