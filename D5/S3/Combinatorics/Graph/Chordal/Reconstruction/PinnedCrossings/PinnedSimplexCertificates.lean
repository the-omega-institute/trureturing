/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/PinnedCrossings/PinnedSimplexCertificates
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Orthogonal-simplex coefficient certificates. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.PinnedCrossings.PinnedSimplexTrees
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.NormNum

/-! Omega original.

# Rational certificates for simplex trees

Every square root in the flow mass has an explicit rational upper bound.
The certificate checks the coefficient caps, support, squared mass bounds,
old-divergence energy and strict corrected pairing inequality.
-/

open scoped BigOperators

namespace SimpleGraph.PinnedSimplex.Rational

abbrev QRow (h : ℕ) := Fin h → ℚ

structure Data (h : ℕ) where
  sizes : Fin h → ℕ
  a : Fin h → QRow h
  g : Fin h → Fin h → QRow h
  z : Fin h → QRow h
  f : Fin h → Fin h → QRow h
  spokeCap : Fin h → ℚ
  freshCap : Fin h → Fin h → ℚ
  length : ℕ
  correction : ℚ
  threshold : ℚ

variable {h : ℕ}

def Data.weight (C : Data h) (r : Fin h) : ℚ := 1 - 1 / (C.sizes r : ℚ)
def Data.sq (C : Data h) (a : QRow h) : ℚ := ∑ r, C.weight r * a r ^ 2
def Data.pair (C : Data h) (a b : QRow h) : ℚ := ∑ r, C.weight r * a r * b r
def tailSq (s : Fin h) (a : QRow h) : ℚ := ∑ r, if s ≤ r then a r ^ 2 else 0

def Data.spokes (C : Data h) (s : Fin h) : QRow h := fun r =>
  if r < s then (∑ t, if s < t then C.f s t r else 0) -
    ∑ u, if u < s then C.f u s r else 0 else C.z s r

def Data.numerator (C : Data h) : ℚ :=
  (∑ s, C.pair (C.spokes s) (C.a s)) +
    ∑ s, ∑ t, if s < t then C.pair (C.f s t) (C.g s t) else 0

def Data.massCap (C : Data h) : ℚ :=
  (∑ s, C.spokeCap s) + ∑ s, ∑ t, if s < t then C.freshCap s t else 0

def Data.energy (C : Data h) : ℚ := C.sq (fun r => ∑ s, C.spokes s r)

/-- Finite coefficient inequalities; no norm or square root is approximated below. -/
structure Certificate (C : Data h) : Prop where
  sizes : ∀ r, 2 ≤ C.sizes r
  old : ∀ t, tailSq t (C.a t) ≤ 2
  twoOld : ∀ s t, s ≤ t →
    2 * tailSq t (fun r => C.a s r - C.a t r / 2) ≤ 1
  oneOld : ∀ s t, s < t → C.sq (fun r => C.a s r - C.a t r + C.g s t r) ≤ 1
  fresh : ∀ s t u, s < t → t < u →
    C.sq (fun r => C.g s t r + C.g t u r - C.g s u r) ≤ 1
  gainSupport : ∀ s t r, t ≤ r → C.g s t r = 0
  flowSupport : ∀ s t r, t ≤ r → C.f s t r = 0
  spokeMass : ∀ s, 0 ≤ C.spokeCap s ∧ C.sq (C.spokes s) ≤ C.spokeCap s ^ 2
  freshMass : ∀ s t, 0 ≤ C.freshCap s t ∧ C.sq (C.f s t) ≤ C.freshCap s t ^ 2
  length_pos : 1 ≤ C.length
  correction_pos : 0 < C.correction
  mass_pos : 0 < C.massCap
  energy_bound : C.energy ≤ C.length * C.correction ^ 2
  strict_gap : C.threshold * (C.massCap + C.correction) < C.numerator - C.correction

private theorem cast_tailSq (s : Fin h) (a : QRow h) :
    (tailSq s a : ℝ) = PinnedSimplex.tailSq s (fun r => (a r : ℝ)) := by
  simp only [tailSq, PinnedSimplex.tailSq, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro r _
  split_ifs <;> simp

private theorem cast_sq (C : Data h) (a : QRow h) :
    (C.sq a : ℝ) = PinnedSimplex.weightedSq (PinnedSimplex.weight C.sizes)
      (fun r => (a r : ℝ)) := by
  simp only [Data.sq, Data.weight, PinnedSimplex.weightedSq, PinnedSimplex.weight,
    Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_sub, Rat.cast_div,
    Rat.cast_one, Rat.cast_natCast]

/-- Conversion of the certified rational coefficient caps to real coefficients. -/
theorem Certificate.feasible {C : Data h} (H : Certificate C) :
    PinnedSimplex.Feasible C.sizes
      (fun s r => (C.a s r : ℝ)) (fun s t r => (C.g s t r : ℝ)) := by
  constructor
  · intro t
    have hh : (tailSq t (C.a t) : ℝ) ≤ 2 := by exact_mod_cast H.old t
    simpa only [cast_tailSq] using hh
  · intro s t hst
    have hh : (2 : ℝ) * (tailSq t (fun r => C.a s r - C.a t r / 2) : ℝ) ≤ 1 := by
      exact_mod_cast H.twoOld s t hst
    simp only [cast_tailSq, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat] at hh
    change 2 * PinnedSimplex.tailSq t
      (fun r => (C.a s r : ℝ) - (1 / 2 : ℝ) * (C.a t r : ℝ)) ≤ 1
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hh
  · intro s t hst
    have hh : (C.sq (fun r => C.a s r - C.a t r + C.g s t r) : ℝ) ≤ 1 := by
      exact_mod_cast H.oneOld s t hst
    change PinnedSimplex.weightedSq (PinnedSimplex.weight C.sizes)
      (fun r => (C.a s r : ℝ) - (C.a t r : ℝ) + (C.g s t r : ℝ)) ≤ 1
    simpa only [cast_sq, Rat.cast_add, Rat.cast_sub] using hh
  · intro s t u hst htu
    have hh : (C.sq (fun r => C.g s t r + C.g t u r - C.g s u r) : ℝ) ≤ 1 := by
      exact_mod_cast H.fresh s t u hst htu
    change PinnedSimplex.weightedSq (PinnedSimplex.weight C.sizes)
      (fun r => (C.g s t r : ℝ) + (C.g t u r : ℝ) - (C.g s u r : ℝ)) ≤ 1
    simpa only [cast_sq, Rat.cast_add, Rat.cast_sub] using hh
  · intro s t r htr
    exact_mod_cast H.gainSupport s t r htr

/-- The free-tail construction satisfies every prefix balance equation. -/
theorem spokes_balance (C : Data h) (s r : Fin h) (hrs : r < s) :
    C.spokes s r = (∑ t, if s < t then C.f s t r else 0) -
      ∑ u, if u < s then C.f u s r else 0 := by simp [Data.spokes, hrs]

/-- A certified rational mass bound is also a bound on each Euclidean flow vector. -/
theorem Certificate.spoke_norm_le {C : Data h} (H : Certificate C)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : PinnedSimplex.Frame C.sizes E) (s : Fin h) (x : PinnedSimplex.Label C.sizes) :
    ‖F.site (fun r => (C.spokes s r : ℝ)) x‖ ≤ (C.spokeCap s : ℝ) := by
  apply F.site_norm_le x
  · exact_mod_cast (H.spokeMass s).1
  · have hh : (C.sq (C.spokes s) : ℝ) ≤ (C.spokeCap s : ℝ) ^ 2 := by
      exact_mod_cast (H.spokeMass s).2
    simpa only [cast_sq] using hh

theorem Certificate.fresh_norm_le {C : Data h} (H : Certificate C)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : PinnedSimplex.Frame C.sizes E) (s t : Fin h) (x : PinnedSimplex.Label C.sizes) :
    ‖F.site (fun r => (C.f s t r : ℝ)) x‖ ≤ (C.freshCap s t : ℝ) := by
  apply F.site_norm_le x
  · exact_mod_cast (H.freshMass s t).1
  · have hh : (C.sq (C.f s t) : ℝ) ≤ (C.freshCap s t : ℝ) ^ 2 := by
      exact_mod_cast (H.freshMass s t).2
    simpa only [cast_sq] using hh

/-- The corrected coefficient ratio strictly exceeds the stated threshold. -/
theorem Certificate.corrected_ratio {C : Data h} (H : Certificate C) :
    (C.threshold : ℝ) < ((C.numerator : ℝ) - C.correction) /
      ((C.massCap : ℝ) + C.correction) := by
  have hm : (0 : ℝ) < C.massCap := by exact_mod_cast H.mass_pos
  have hb : (0 : ℝ) < C.correction := by exact_mod_cast H.correction_pos
  apply (lt_div_iff₀ (add_pos hm hb)).mpr
  exact_mod_cast H.strict_gap

/-- Coefficient data for the height-3 simplex tree. -/
def heightThree : Data 3 where
  sizes := ![37, 47, 72]
  a := fun s r => (49999 / 50000000000) *
    (![
      ![-1001776, 558468, 827381],
      ![-1721872, 1147290, 826876],
      ![-1721873, 957558, 1414214]] s r)
  g := fun s t r => (49999 / 50000000000) *
    (match s.val, t.val with
      | 1, 2 => ![-5, -1010811, 0] r
      | _, _ => 0)
  z := fun s r => (![
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 658442]] s r) / 1000000
  f := fun s t r => (match s.val, t.val with
    | 0, 2 => ![133916, -47259, 0] r
    | 1, 2 => ![0, -162904, 0] r
    | _, _ => 0) / 1000000
  spokeCap := ![0, 0, (873393109 / 1250000000)]
  freshCap := fun s t => match s.val, t.val with
    | 0, 2 => (700619363 / 5000000000)
    | 1, 2 => (402904153 / 2500000000)
    | _, _ => 0
  length := 1000000000000
  correction := (1 / 100000)
  threshold := (7503 / 5000)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Kernel reduction checks all finite rational inequalities exactly.
theorem height_three_certificate : Certificate heightThree := by
  constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Kernel reduction checks all finite rational inequalities exactly.
theorem height_three_totals :
    heightThree.numerator = (2348733466698372805621 / 1565100000000000000000) ∧
    heightThree.massCap = (1000000021 / 1000000000) ∧
    heightThree.energy = (15281696954344849 / 31302000000000000) := by decide +kernel

/-- Coefficient data for the height-14 simplex tree. -/
def heightFourteen : Data 14 where
  sizes := ![131072, 131072, 131072, 131072, 131072, 131072, 131072, 131072, 131072, 131072, 131072, 131072, 131072, 131072]
  a := fun s r => (999999 / 1000000000000) *
    (![
      ![-553036, 142621, -183114, -92402, -322937, -317990, -189698, 270217, 296149, 352227, 425022, 665423, -29894, 693715],
      ![-786536, 516405, -186026, -101394, -349342, -331919, -197032, 362296, 332636, 518477, 361994, 487177, -21870, 733365],
      ![-785529, 207036, -542219, -98360, -370680, -353678, -205007, 378334, 482516, 294888, 365999, 493109, -22102, 742488],
      ![-777593, 205222, -262895, -432821, -539042, -433549, -397231, 255314, 245110, 299411, 371823, 506592, -22702, 752349],
      ![-777592, 205222, -262895, -134337, -716099, -207067, -176869, 319534, 314695, 373761, 571148, 480145, -21358, 717638],
      ![-777592, 205222, -262895, -134337, -497714, -697367, -180448, 401236, 331997, 393603, 580173, 469473, -20866, 705366],
      ![-777592, 205222, -262895, -246152, -554230, -515669, -711270, 378720, 270826, 330914, 410238, 552076, -24744, 833139],
      ![-1097922, 277518, -357024, -178151, -623755, -612744, -346720, 796601, 342242, 399868, 465632, 679427, -30549, 639558],
      ![-785528, 207036, -301524, -133268, -468130, -460656, -287173, 420470, 846857, 331657, 411066, 553084, -24809, 835072],
      ![-786535, 211794, -253754, -129887, -452866, -446606, -280918, 404427, 460732, 906269, 412289, 554479, -24975, 837032],
      ![-777592, 205222, -262895, -134336, -479708, -475771, -274665, 410192, 455410, 548130, 983766, 565778, -24930, 843492],
      ![-1086549, 274703, -353394, -176361, -617476, -606591, -343443, 489556, 509385, 596527, 697607, 1130571, -50864, 848069],
      ![-779335, 205862, -263833, -135184, -470695, -464738, -291489, 416223, 478162, 576242, 713300, 1085772, -53229, 1413210],
      ![-777592, 205222, -262895, -134336, -468550, -462586, -291659, 415168, 478154, 576635, 714731, 1086285, -48737, 1414214]] s r)
  g := fun s t r => (999999 / 1000000000000) *
    (match s.val, t.val with
      | 1, 2 => ![1007, -494705, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] r
      | 1, 3 => ![8943, -495971, -7327, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] r
      | 1, 4 => ![8944, -495969, -7327, 6565, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] r
      | 1, 5 => ![8944, -495969, -7328, 6565, -14930, 0, 0, 0, 0, 0, 0, 0, 0, 0] r
      | 1, 6 => ![8944, -495970, -7327, -2265, 6258, -5345, 0, 0, 0, 0, 0, 0, 0, 0] r
      | 1, 7 => ![-360518, -411509, -117138, -44981, -166500, -177522, -71949, 0, 0, 0, 0, 0, 0, 0] r
      | 1, 8 => ![1008, -494705, -26792, 3625, 4815, -9727, -6116, -82941, 0, 0, 0, 0, 0, 0] r
      | 1, 9 => ![1, -858154, 126825, 74932, 254578, 222984, 92424, -305764, -159081, 0, 0, 0, 0, 0] r
      | 1, 10 => ![8944, -495969, -7328, 6565, -14931, -39841, -6909, -69839, -3961, -197796, 0, 0, 0, 0] r
      | 1, 11 => ![-360518, -411508, -117138, -44981, -166500, -177522, -71949, -9507, 57419, -143292, 55785, 0, 0, 0] r
      | 1, 12 => ![8164, -496879, -7325, 6572, 15813, -763, -2554, -101189, -15820, -228982, 15628, 145018, 0, 0] r
      | 1, 13 => ![8944, -495969, -7328, 6565, 15830, -788, -2730, -101573, -16049, -230359, 16127, 145857, -6573, 0] r
      | 2, 3 => ![7936, -1814, 462792, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] r
      | 2, 4 => ![7936, -1814, 462791, 63, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] r
      | 2, 5 => ![7937, -1814, 462791, 63, -8222, 0, 0, 0, 0, 0, 0, 0, 0, 0] r
      | 2, 6 => ![7937, -1814, 462791, -16222, 14516, 6023, 0, 0, 0, 0, 0, 0, 0, 0] r
      | 2, 7 => ![-361525, 82646, 352980, -51483, -147760, -157748, -66479, 0, 0, 0, 0, 0, 0, 0] r
      | 2, 8 => ![1, 0, 840335, 69089, 300329, 269904, 109853, -337565, 0, 0, 0, 0, 0, 0] r
      | 2, 9 => ![-1007, 65970, 450418, -6920, 10659, -2370, -5982, -85791, -250985, 0, 0, 0, 0, 0] r
      | 2, 10 => ![7937, -1815, 462791, 63, -8223, -32301, -3315, -76129, -231956, 28200, 0, 0, 0, 0] r
      | 2, 11 => ![-361525, 82646, 352980, -51483, -147760, -157748, -66479, -17091, -171784, 82792, 57456, 0, 0, 0] r
      | 2, 12 => ![6943, -1529, 463633, 103, 34689, 19150, 3120, -113193, -262929, 14732, 16702, 145268, 0, 0] r
      | 2, 13 => ![7937, -1815, 462791, 63, 34570, 18987, 2740, -113516, -265328, 14963, 17286, 146189, -6612, 0] r
      | 3, 4 => ![-355, 342, -487, 425621, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] r
      | 3, 5 => ![1, 0, 0, 431819, 165097, 0, 0, 0, 0, 0, 0, 0, 0, 0] r
      | 3, 6 => ![1, 0, 0, 679756, 605446, 413965, 0, 0, 0, 0, 0, 0, 0, 0] r
      | 3, 7 => ![-369461, 84460, -109810, 380273, 55986, -63735, 242433, 0, 0, 0, 0, 0, 0, 0] r
      | 3, 8 => ![-7935, 1814, -95168, 423091, 201242, 79405, 298049, 29212, 0, 0, 0, 0, 0, 0] r
      | 3, 9 => ![-8943, 67784, -12373, 424839, 214409, 91647, 302909, 15840, 32603, 0, 0, 0, 0, 0] r
      | 3, 10 => ![1, 0, 0, 431819, 165096, 52684, 291663, 26884, 36498, 33520, 0, 0, 0, 0] r
      | 3, 11 => ![-369461, 84460, -109810, 380273, 55986, -63735, 242433, -26475, 69670, 62808, 41363, 0, 0, 0] r
      | 3, 12 => ![-1264, 553, -875, 432086, 238418, 113044, 308773, -11328, 17785, 14426, 17494, 128294, 0, 0] r
      | 3, 13 => ![1, 0, 0, 431819, 238316, 113000, 311652, -11886, 18269, 14760, 18153, 129177, -5846, 0] r
      | 4, 5 => ![0, 0, 0, 0, 966682, 0, 0, 0, 0, 0, 0, 0, 0, 0] r
      | 4, 6 => ![0, 0, 0, -149621, 438780, -236739, 0, 0, 0, 0, 0, 0, 0, 0] r
      | 4, 7 => ![-369461, 84460, -109811, -51546, 334047, -340835, -94687, 0, 0, 0, 0, 0, 0, 0] r
      | 4, 8 => ![-7936, 1814, -95169, -8737, 505043, -188946, -34988, -29139, 0, 0, 0, 0, 0, 0] r
      | 4, 9 => ![-8943, 67784, -12374, -6988, 498587, -183376, -33248, -35946, 8218, 0, 0, 0, 0, 0] r
      | 4, 10 => ![0, 0, 0, 0, 966675, -80327, 46905, -182330, -109624, -107821, 0, 0, 0, 0] r
      | 4, 11 => ![-369461, 84460, -109811, -51546, 334047, -340835, -94687, -10849, 61032, 54707, -134273, 0, 0, 0] r
      | 4, 12 => ![-646, 45, -111, -395, 516224, -164257, -24405, -61497, -4940, -7058, -191225, 140417, 0, 0] r
      | 4, 13 => ![0, 0, 0, 0, 516376, -164100, -25468, -61626, -4583, -7353, -191591, 141125, -6529, 0] r
      | 5, 6 => ![0, 0, 0, -149621, -87090, 455000, 0, 0, 0, 0, 0, 0, 0, 0] r
      | 5, 7 => ![-369461, 84460, -109811, -51546, -138360, 313494, -102001, 0, 0, 0, 0, 0, 0, 0] r
      | 5, 8 => ![-7936, 1814, -95169, -8738, 6884, 456624, -46402, -105744, 0, 0, 0, 0, 0, 0] r
      | 5, 9 => ![-8943, 67784, -12374, -6988, 20054, 468869, -41538, -119117, 5970, 0, 0, 0, 0, 0] r
      | 5, 10 => ![0, 0, 0, 0, 1, 899714, 66258, -364421, -159403, -167074, 0, 0, 0, 0] r
      | 5, 11 => ![-369461, 84460, -109811, -51546, -138359, 313494, -102002, -15237, 71420, 64713, -153392, 0, 0, 0] r
      | 5, 12 => ![-596, 30, -60, -353, 42945, 490137, -29733, -146590, -9423, -11291, -209177, 147769, 0, 0] r
      | 5, 13 => ![0, 0, 0, 0, 43970, 490229, -32782, -146847, -8365, -11425, -210006, 148618, -6885, 0] r
      | 6, 7 => ![-362466, 83116, -108077, 82491, -64883, -97447, 772922, 0, 0, 0, 0, 0, 0, 0] r
      | 6, 8 => ![-7936, 1814, -95168, 140868, 96160, 57498, 920835, -193226, 0, 0, 0, 0, 0, 0] r
      | 6, 9 => ![-8943, 67784, -12373, 142618, 109334, 69747, 925659, -206597, 32799, 0, 0, 0, 0, 0] r
      | 6, 10 => ![0, 0, 0, 149621, 69723, 4321, 897669, -181686, 39511, 36764, 0, 0, 0, 0] r
      | 6, 11 => ![-369461, 84460, -109811, 98075, -49065, -85617, 865258, -56408, 107231, 99992, 73236, 0, 0, 0] r
      | 6, 12 => ![-3615, 3116, -4428, 149558, 130928, 88801, 934376, -234825, 17845, 14696, 17792, 148922, 0, 0] r
      | 6, 13 => ![0, 0, 0, 149621, 133265, 91118, 934479, -234338, 18481, 14969, 18476, 149780, -6763, 0] r
      | 7, 8 => ![330924, -75070, 4875, 37993, 128350, 126576, 46782, -632948, 0, 0, 0, 0, 0, 0] r
      | 7, 9 => ![329917, -9100, 87670, 39742, 141520, 138821, 51645, -646321, 13930, 0, 0, 0, 0, 0] r
      | 7, 10 => ![338861, -76884, 100044, 46730, 92216, 65879, 49456, -619581, 25684, 23104, 0, 0, 0, 0] r
      | 7, 11 => ![0, 0, 0, 0, 0, 0, 0, -979340, -115189, -120199, -114793, 0, 0, 0] r
      | 7, 12 => ![337875, -76428, 99376, 45891, 164573, 159616, 57506, -673253, -7677, -5886, 2080, -40940, 0, 0] r
      | 7, 13 => ![338861, -76884, 100044, 46730, 165436, 160181, 60401, -674052, -405, -3704, 2771, -41926, 1942, 0] r
      | 8, 9 => ![-1007, 65008, 82948, 1905, 13697, 12736, 5072, -13840, -965357, 0, 0, 0, 0, 0] r
      | 8, 10 => ![7936, -1814, 95169, 8738, -24550, -56756, 4518, 9491, -935746, 38293, 0, 0, 0, 0] r
      | 8, 11 => ![-358775, 82017, -14531, -42483, -144139, -142040, -55177, 135785, -885976, 99229, 72831, 0, 0, 0] r
      | 8, 12 => ![5917, 109, 96763, 7342, 35820, 32742, 7571, -38251, -981511, 13283, 17900, 148852, 0, 0] r
      | 8, 13 => ![7936, -1814, 95169, 8738, 37086, 33606, 13620, -41104, -981518, 14967, 18629, 149752, -6727, 0] r
      | 9, 10 => ![8943, -67784, 12374, 6988, -30838, -66661, 749, 20561, 7129, -927868, 0, 0, 0, 0] r
      | 9, 11 => ![-353847, 16367, -95634, -43734, -155483, -152500, -59345, 147420, 73038, -883353, 71639, 0, 0, 0] r
      | 9, 12 => ![8798, -70786, 11425, 5537, 23763, 21305, 2457, -25534, -10044, -984978, 15581, 148730, 0, 0] r
      | 9, 13 => ![8943, -67784, 12374, 6988, 23916, 21360, 8756, -27731, -14335, -985031, 18230, 149612, -6539, 0] r
      | 10, 11 => ![-361356, 81847, -106329, -49464, -115973, -92523, -57967, 114367, 61535, 57544, -794014, 0, 0, 0] r
      | 10, 12 => ![2149, -2230, 3324, 2208, 72970, 94784, 8052, -53426, -23987, -26620, -981381, 134356, 0, 0] r
      | 10, 13 => ![0, 0, 0, 0, 73220, 94302, 10946, -54471, -26089, -26808, -981008, 137237, -6953, 0] r
      | 11, 12 => ![368884, -83315, 108487, 50009, 183076, 178178, 61440, -177169, -85507, -84931, -59789, -850919, 0, 0] r
      | 11, 13 => ![369462, -84460, 109811, 51546, 182330, 176735, 69220, -177930, -88750, -85023, -54760, -849202, 38348, 0] r
      | 12, 13 => ![2375, -2316, 2645, 3339, 5795, 3577, 6370, -5738, 526, 2579, 4560, 491, 308, 0] r
      | _, _ => 0)
  z := fun s r => (![
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 572472]] s r) / 1000000
  f := fun s t r => (match s.val, t.val with
    | 0, 11 => ![7845, -1891, 2444, 1203, 4176, 4079, 1997, -2390, -2572, -2829, -2949, 0, 0, 0] r
    | 1, 9 => ![0, -5350, 1829, 977, 3347, 3143, 1533, -3162, -2449, 0, 0, 0, 0, 0] r
    | 2, 8 => ![0, 0, 4415, 747, 2833, 2675, 1280, -2637, 0, 0, 0, 0, 0, 0] r
    | 3, 6 => ![0, 0, 0, 2329, 2833, 2241, 0, 0, 0, 0, 0, 0, 0, 0] r
    | 4, 10 => ![0, 0, 0, 0, 7325, 1361, 1234, -2432, -2103, -2299, 0, 0, 0, 0] r
    | 5, 10 => ![0, 0, 0, 0, 0, 7938, 1563, -4014, -2773, -3062, 0, 0, 0, 0] r
    | 6, 13 => ![0, 0, 0, 2329, 2833, 2241, 22286, -10807, -6144, -7093, -7967, -9725, 436, 0] r
    | 7, 11 => ![0, 0, 0, 0, 0, 0, 0, -11290, -3929, -4266, -4354, 0, 0, 0] r
    | 8, 13 => ![0, 0, 4415, 747, 2833, 2675, 1280, -2637, -37505, -10438, -11721, -14312, 643, 0] r
    | 9, 12 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0] r
    | 9, 13 => ![0, -5350, 1829, 977, 3347, 3143, 1533, -3162, -2449, -48923, -14754, -18005, 815, 0] r
    | 10, 12 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0] r
    | 10, 13 => ![0, 0, 0, 0, 7325, 9299, 2797, -6446, -4876, -5360, -73345, -26781, 1162, 0] r
    | 11, 12 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0] r
    | 11, 13 => ![7844, -1891, 2444, 1203, 4176, 4079, 1997, -13680, -6500, -7095, -7303, -106730, 4808, 0] r
    | _, _ => 0) / 1000000
  spokeCap := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1 / 1000000), (14143 / 10000000000), (72111 / 10000000000), (6202562541 / 10000000000)]
  freshCap := fun s t => match s.val, t.val with
    | 0, 11 => (11816579 / 1000000000)
    | 1, 9 => (10632241 / 1250000000)
    | 2, 8 => (66199383 / 10000000000)
    | 3, 6 => (42979147 / 10000000000)
    | 4, 10 => (42618301 / 5000000000)
    | 5, 10 => (99313459 / 10000000000)
    | 6, 13 => (37043487 / 1250000000)
    | 7, 11 => (16773111 / 1250000000)
    | 8, 13 => (436120959 / 10000000000)
    | 9, 12 => (1 / 1000000)
    | 9, 13 => (548480703 / 10000000000)
    | 10, 12 => (1 / 1000000)
    | 10, 13 => (398121181 / 5000000000)
    | 11, 12 => (1 / 1000000)
    | 11, 13 => (34029477 / 312500000)
    | _, _ => 0
  length := 100000000000000
  correction := (1 / 1000000)
  threshold := (6129 / 4000)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Kernel reduction checks all finite rational inequalities exactly.
theorem height_fourteen_certificate : Certificate heightFourteen := by
  constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Kernel reduction checks all finite rational inequalities exactly.
theorem height_fourteen_totals :
    heightFourteen.numerator = (200834769709789306240149 / 131072000000000000000000) ∧
    heightFourteen.massCap = (1249995147 / 1250000000) ∧
    heightFourteen.energy = (6303364920911173 / 16384000000000000) := by decide +kernel

end SimpleGraph.PinnedSimplex.Rational
