/- GID: D5/S3/Arith/Digits/HarshadBaseTwentyFour
   generality: I
   mirror-B: D5/B/S3/Arith/Digits/HarshadBaseTwentyFour
   mirror-E: none(waiver:kernel-checked-frontiers)
   anchors: [mathlib/module/Mathlib.Data.Nat.Digits.Lemmas]
   utility: kind=checker; basis=terminal=gid:D5/S3/Arith/Digits/HarshadBaseTwentyFour.result; instance=D5/S3/Arith/Digits/HarshadBaseTwentyFour.result; result=D5/S3/Arith/Digits/HarshadBaseTwentyFour.result
   digest: From 1, the longest base-24 Harshad path has 27 edges (28 terms), and no infinite legal sequence exists. -/

import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Nat.Digits.Lemmas
import Lean.Elab.Tactic.Decide
import Lean.Elab.Tactic.Omega

/-! Base 24 from root 1 in Peet et al., arXiv:2612.12178v1, Conjecture 7.1.
The successor relation uses the exact quotient from §2 and the multiplier
form of Lemma 3.3. The exhaustive successor proof and exact frontiers
certify the sharp bound for this base. -/

set_option autoImplicit false

namespace D5.S3.Arith.Digits.HarshadBaseTwentyFour

/-- The sum of the base-24 digits of a natural number. -/
def digitSum (n : Nat) : Nat := (Nat.digits 24 n).sum

/-- A distinct child whose digit sum divides it with exact quotient equal to the parent. -/
def QuotientStep (a n : Nat) : Prop :=
  digitSum n ∣ n ∧ n / digitSum n = a ∧ n ≠ a

private def Step (a n : Nat) : Prop :=
  ∃ m : Nat, 2 ≤ m ∧ a * m = n ∧ digitSum (a * m) = m

private theorem step_iff_quotient {a n : Nat} (ha : 0 < a) :
    Step a n ↔ QuotientStep a n := by
  constructor
  · rintro ⟨m, hm, rfl, hsum⟩
    have hlt : a < a * m := by
      simpa only [Nat.mul_one] using
        Nat.mul_lt_mul_of_pos_left (show 1 < m by omega) ha
    unfold QuotientStep
    rw [hsum]
    exact ⟨Nat.dvd_mul_left m a, Nat.mul_div_cancel a (by omega), Nat.ne_of_gt hlt⟩
  · rintro ⟨hdvd, hquot, hne⟩
    have hprod : a * digitSum n = n := by
      rw [← hquot]
      exact Nat.div_mul_cancel hdvd
    have hm : 2 ≤ digitSum n := by
      by_contra h
      have hsmall : digitSum n = 0 ∨ digitSum n = 1 := by omega
      rcases hsmall with hzero | hone
      · have hzeroA : 0 = a := by simpa only [hzero, Nat.div_zero] using hquot
        omega
      · exact hne (by simpa only [hone, Nat.mul_one] using hprod.symm)
    exact ⟨digitSum n, hm, hprod, congrArg digitSum hprod⟩

private theorem base_gt_one : 1 < (24 : Nat) := by decide

private theorem mul_lt_base_pow {a m d k : Nat}
    (ha : a < 24 ^ d) (hm : m < 24 ^ k) : a * m < 24 ^ (d + k) := by
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt ha hm

private theorem digitSum_le (n : Nat) : digitSum n ≤ 23 * (Nat.digits 24 n).length := by
  have hdigit (x : Nat) (hx : x ∈ Nat.digits 24 n) : x ≤ 23 := by
    have h := Nat.digits_lt_base base_gt_one hx
    omega
  unfold digitSum
  rw [Nat.mul_comm]
  simpa only [Nat.nsmul_eq_mul] using List.sum_le_length_nsmul (Nat.digits 24 n) 23 hdigit

-- For a multiplier of length 4 + j, the exponential lower bound
-- exceeds the linear upper bound even at the largest parent width.
private theorem power_gap (j : Nat) : 23 * (46 + j) < (24 : Nat) ^ (3 + j) := by
  induction j with
  | zero => decide
  | succ j ih =>
    change 23 * (46 + (j + 1)) < (24 : Nat) ^ (3 + j + 1)
    rw [pow_succ]
    omega

/-- Parent width alone bounds every digit-sum fixed-point multiplier. -/
private theorem multiplier_bound {a m d : Nat} (hd : d ≤ 42) (ha : a < 24 ^ d)
    (hs : digitSum (a * m) = m) : m ≤ 23 * (d + 3) := by
  let k := (Nat.digits 24 m).length
  have hm : m < 24 ^ k := Nat.lt_base_pow_length_digits base_gt_one
  have hlen : (Nat.digits 24 (a * m)).length ≤ d + k :=
    (Nat.digits_length_le_iff base_gt_one (a * m)).mpr (mul_lt_base_pow ha hm)
  have hsum : m ≤ 23 * (d + k) := by
    have h := digitSum_le (a * m)
    rw [hs] at h
    omega
  have hk : k ≤ 3 := by
    by_contra h
    have hlt : 3 + (k - 4) < k := by omega
    have hlow : (24 : Nat) ^ (3 + (k - 4)) ≤ m :=
      (Nat.lt_digits_length_iff base_gt_one m).mp hlt
    have hgap := power_gap (k - 4)
    omega
  omega

private def digitSumFuel : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
    if n = 0 then 0 else n % 24 + digitSumFuel fuel (n / 24)

private theorem digitSumFuel_eq (fuel n : Nat) (h : n < 24 ^ fuel) :
    digitSumFuel fuel n = digitSum n := by
  induction fuel generalizing n with
  | zero =>
    have hlt : n < 1 := by simpa only [pow_zero] using h
    have hn : n = 0 := by omega
    simp only [hn, digitSumFuel, digitSum, Nat.digits_zero, List.sum_nil]
  | succ fuel ih =>
    by_cases hn : n = 0
    · simp [hn, digitSumFuel, digitSum, Nat.digits_zero]
    · have hdiv : n / 24 < (24 : Nat) ^ fuel :=
        (Nat.div_lt_iff_lt_mul (by decide : 0 < (24 : Nat))).mpr
          (by simpa only [pow_succ] using h)
      change (if n = 0 then 0 else n % 24 + digitSumFuel fuel (n / 24)) = digitSum n
      rw [ite_eq_right hn, digitSum, Nat.digits_eq_cons_digits_div base_gt_one hn, List.sum_cons]
      exact congrArg (fun s : Nat => n % 24 + s) (ih (n / 24) hdiv)

private def candidates (d : Nat) : List Nat :=
  List.range' 2 (23 * (d + 3) - 1)

private theorem mem_candidates {d m : Nat} :
    m ∈ candidates d ↔ 2 ≤ m ∧ m ≤ 23 * (d + 3) := by
  rw [candidates, List.mem_range'_1]
  omega

private theorem residue_of_fixed_point {a m : Nat} (hs : digitSum (a * m) = m) :
    ((a % 23) * (m % 23)) % 23 = m % 23 := by
  have h := Nat.modEq_digits_sum 23 24 (by decide) (a * m)
  change (a * m) % 23 = digitSum (a * m) % 23 at h
  rw [Nat.mul_mod a m 23, hs] at h
  exact h

private theorem candidate_product_lt {a d m : Nat} (hd : d ≤ 42) (ha : a < 24 ^ d)
    (hm : m ≤ 23 * (d + 3)) : a * m < 24 ^ 45 := by
  have hm3 : m < (24 : Nat) ^ 3 := by
    have hpow : (24 : Nat) ^ 3 = 13824 := by decide
    omega
  exact lt_of_lt_of_le (mul_lt_base_pow ha hm3)
    (Nat.pow_le_pow_right (by decide : 0 < (24 : Nat)) (by omega : d + 3 ≤ 45))

/-- Enumerate child values in ascending multiplier order. Apply the residue test
before computing the product's digit sum. -/
private def successors (a d : Nat) : List Nat :=
  ((candidates d).filter fun m =>
    decide (((a % 23) * (m % 23)) % 23 = m % 23) &&
    decide (digitSumFuel 45 (a * m) = m)).map (fun m => a * m)

private theorem mem_successors_iff_step {a d n : Nat} (hd : d ≤ 42) (ha : a < 24 ^ d) :
    n ∈ successors a d ↔ Step a n := by
  simp only [successors, List.mem_map, List.mem_filter, Bool.and_eq_true_iff,
    decide_eq_true_eq, mem_candidates]
  constructor
  · rintro ⟨m, ⟨⟨hm, hbound⟩, _, hsum⟩, hchild⟩
    rw [digitSumFuel_eq 45 (a * m) (candidate_product_lt hd ha hbound)] at hsum
    exact ⟨m, hm, hchild, hsum⟩
  · rintro ⟨m, hm, hchild, hsum⟩
    have hbound := multiplier_bound hd ha hsum
    have hfuel := digitSumFuel_eq 45 (a * m) (candidate_product_lt hd ha hbound)
    exact ⟨m, ⟨⟨hm, hbound⟩, residue_of_fixed_point hsum, hfuel.trans hsum⟩, hchild⟩

private theorem mem_successors_iff_quotient {a d n : Nat} (hpos : 0 < a)
    (hd : d ≤ 42) (ha : a < 24 ^ d) :
    n ∈ successors a d ↔ QuotientStep a n :=
  (mem_successors_iff_step hd ha).trans (step_iff_quotient hpos)

/-- Reachable from 1 by exactly the indicated number of edges. -/
def ReachableIn : Nat → Nat → Prop
  | 0, n => n = 1
  | k + 1, n => ∃ a, ReachableIn k a ∧ QuotientStep a n

/-- There exists a legal path from 1 with exactly the indicated number of edges. -/
def ReachableDepth (k : Nat) : Prop := ∃ n, ReachableIn k n

-- Frontier entries pair each parent with its base-24 width.
private def validWidth (entry : Nat × Nat) : Bool :=
  decide (0 < entry.1 ∧ entry.2 ≤ 42 ∧ entry.1 < 24 ^ entry.2)

private def nextFrontier (parents : List (Nat × Nat)) : List Nat :=
  parents.flatMap fun (a, d) => successors a d

private theorem mem_nextFrontier {parents : List (Nat × Nat)} {n : Nat}
    (hvalid : parents.all validWidth = true) :
    n ∈ nextFrontier parents ↔ ∃ a, a ∈ parents.map Prod.fst ∧ QuotientStep a n := by
  have hwidth (entry : Nat × Nat) (hmem : entry ∈ parents) :
      0 < entry.1 ∧ entry.2 ≤ 42 ∧ entry.1 < 24 ^ entry.2 :=
    of_decide_eq_true (List.all_eq_true.mp hvalid entry hmem)
  rw [nextFrontier, List.mem_flatMap]
  constructor
  · rintro ⟨⟨a, d⟩, hmem, hchild⟩
    obtain ⟨hpos, hd, ha⟩ := hwidth (a, d) hmem
    exact ⟨a, List.mem_map_of_mem hmem, (mem_successors_iff_quotient hpos hd ha).mp hchild⟩
  · rintro ⟨a, hmem, hstep⟩
    obtain ⟨⟨parent, d⟩, hparent, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨hpos, hd, ha⟩ := hwidth (parent, d) hparent
    exact ⟨(parent, d), hparent, (mem_successors_iff_quotient hpos hd ha).mpr hstep⟩

private def IsFrontier (k : Nat) (entries : List (Nat × Nat)) : Prop :=
  ∀ n, n ∈ entries.map Prod.fst ↔ ReachableIn k n

private theorem advance {k : Nat} {parents children : List (Nat × Nat)}
    (hparents : IsFrontier k parents)
    (hcheck : parents.all validWidth = true ∧ nextFrontier parents = children.map Prod.fst) :
    IsFrontier (k + 1) children := by
  intro n
  rw [← hcheck.2, mem_nextFrontier hcheck.1]
  change (∃ a, a ∈ parents.map Prod.fst ∧ QuotientStep a n) ↔
    ∃ a, ReachableIn k a ∧ QuotientStep a n
  constructor
  · rintro ⟨a, ha, hs⟩
    exact ⟨a, (hparents a).mp ha, hs⟩
  · rintro ⟨a, ha, hs⟩
    exact ⟨a, (hparents a).mpr ha, hs⟩

private def frontier0 : List (Nat × Nat) :=
  [(1, 1)]

private def frontier1 : List (Nat × Nat) :=
  [(2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (10, 1), (11, 1), (12, 1),
    (13, 1), (14, 1), (15, 1), (16, 1), (17, 1), (18, 1), (19, 1), (20, 1), (21, 1), (22, 1),
    (23, 1)]

private def frontier2 : List (Nat × Nat) :=
  [(46, 2), (69, 2), (92, 2), (115, 2), (138, 2), (161, 2), (184, 2), (207, 2), (230, 2),
    (253, 2), (276, 2), (299, 2), (322, 2), (345, 2), (368, 2), (391, 2), (414, 2), (437, 2),
    (460, 2), (483, 2), (506, 2), (529, 2)]

private def frontier3 : List (Nat × Nat) :=
  [(1058, 3), (1587, 3), (2116, 3), (2645, 3), (3174, 3), (3703, 3), (7406, 3), (4232, 3),
    (8464, 3), (4761, 3), (9522, 3), (5290, 3), (10580, 3), (5819, 3), (11638, 3), (6348, 3),
    (13754, 3), (20102, 4), (21160, 4), (22218, 4), (23276, 4), (24334, 4)]

private def frontier4 : List (Nat × Nat) :=
  [(48668, 4), (73002, 4), (97336, 4), (121670, 4), (146004, 4), (170338, 4), (340676, 5),
    (194672, 4), (389344, 5), (219006, 4), (328509, 4), (438012, 5), (657018, 5), (243340, 4),
    (486680, 5), (267674, 4), (535348, 5), (292008, 4), (949026, 5), (1022028, 5),
    (1533042, 5), (1070696, 5), (1119364, 5)]

private def frontier5 : List (Nat × Nat) :=
  [(1679046, 5), (3358092, 5), (6716184, 5), (23506644, 6), (10074276, 6), (15111414, 6),
    (22667121, 6), (20148552, 6), (30222828, 6), (45334242, 6), (44774560, 6), (24626008, 6),
    (13432368, 6), (65482794, 6), (70519932, 6), (98504032, 6), (77236116, 6)]

private def frontier6 : List (Nat × Nat) :=
  [(115854174, 6), (463416696, 7), (1621958436, 7), (695125044, 7), (1564031349, 7),
    (1390250088, 7), (3089444640, 7), (4119259520, 7), (1699194552, 7), (2265592736, 7),
    (2831990920, 7), (926833392, 7), (6487833744, 8), (9062370944, 8), (5329292004, 8)]

private def frontier7 : List (Nat × Nat) :=
  [(111915132084, 9), (149220176112, 9), (63951504048, 8), (79939380060, 8), (107918163081, 8),
    (159878760120, 9), (284228906880, 9), (378971875840, 9), (117244424088, 9),
    (260543164640, 9), (42634336032, 8), (447660528336, 9), (625303595136, 9)]

private def frontier8 : List (Nat × Nat) :=
  [(12870240189660, 10), (13728256202304, 10), (17160320252880, 10), (5883538372416, 10),
    (3677211482760, 10), (5515817224140, 10), (19611794574720, 10), (10786487016096, 10),
    (23969971146880, 10), (41947449507040, 10), (3922358914944, 10), (41184768606912, 10),
    (51480960758640, 10), (43145948064384, 10)]

private def frontier9 : List (Nat × Nat) :=
  [(1184062097448720, 11), (1262999570611968, 11), (1578749463264960, 12),
    (405964147696704, 11), (338303456413920, 11), (422879320517400, 11), (507455184620880, 11),
    (1240446006851040, 11), (3859165354647680, 12), (360857020174848, 11),
    (3788998711835904, 12)]

private def frontier10 : List (Nat × Nat) :=
  [(163400569447923360, 13), (116195960496301056, 13), (145244950620376320, 13),
    (181556188275470400, 13), (37348701588096768, 13), (46685876985120960, 13),
    (68083570603301400, 13), (114121032630295680, 13), (199711807103017440, 13),
    (41498557320107520, 13), (348587881488903168, 13), (435734851861128960, 13),
    (522881822233354752, 13)]

private def frontier11 : List (Nat × Nat) :=
  [(13362535457074621440, 14), (16703169321343276800, 14), (20043803185611932160, 14),
    (23384437049880587520, 15), (3436080546104902656, 14), (5154120819157353984, 14),
    (5368875853288910400, 14), (6442651023946692480, 14), (27560229380216406720, 15),
    (4772334091812364800, 14), (5726800910174837760, 14), (6681267728537310720, 14),
    (50109507964029830400, 15), (60131409556835796480, 15), (72157691468202955776, 15)]

private def frontier12 : List (Nat × Nat) :=
  [(1536691577563581465600, 16), (1844029893076297758720, 16), (2689210260736267564800, 16),
    (3457556049518058297600, 16), (3227052312883521077760, 16), (3764894365030774590720, 16),
    (474179115362476566528, 15), (829813451884333991424, 16), (864389012379514574400, 16),
    (987873157005159513600, 16), (1037266814855417489280, 16), (1481809735507739270400, 16),
    (3169426378724886772800, 16), (4437196930214841481920, 16), (658582104670106342400, 16),
    (922014946538148879360, 16), (1383022419807223319040, 16), (4610074732690744396800, 16)]

private def frontier13 : List (Nat × Nat) :=
  [(212063437703774242252800, 17), (247407343987736615961600, 17),
    (296888812785283939153920, 18), (371111015981604923942400, 18),
    (494814687975473231923200, 18), (556666523972407385913600, 18),
    (477142734833492045068800, 18), (715714102250238067603200, 18),
    (95428546966698409013760, 17), (136326495666712012876800, 17),
    (238571367416746022534400, 17), (437380840264034374646400, 18),
    (510277646974706770420800, 18), (918499764554472186757440, 18),
    (636190313111322726758400, 18), (848253750815096969011200, 18)]

private def frontier14 : List (Nat × Nat) :=
  [(39019672537494460574515200, 19), (48774590671868075718144000, 19),
    (68284426940615306005401600, 19), (91045902587487074673868800, 19),
    (102426640410922959008102400, 19), (65845697407021902219494400, 19),
    (131691394814043804438988800, 19), (19753709222106570665848320, 19),
    (21948565802340634073164800, 19), (25084075202675010369331200, 19),
    (54871414505851585182912000, 19), (70418315282509534318070400, 19),
    (105627472923764301477105600, 19), (147878462093270022067947840, 19),
    (190129451262775742658790080, 20), (214608198956219533159833600, 20)]

private def frontier15 : List (Nat × Nat) :=
  [(6730893512717794449103872000, 21), (9423250917804912228745420800, 21),
    (12564334557073216304993894400, 21), (15705418196341520381242368000, 21),
    (16752446076097621739991859200, 21), (20940557595122027174989824000, 21),
    (33317922887953082523064166400, 21), (4543353121084511253145113600, 21),
    (4615469837292201907956940800, 21), (10096340269076691673655808000, 21),
    (11358382802711278132862784000, 21), (24294318772465789339734288000, 21),
    (34012046281452105075628003200, 21)]

private def frontier16 : List (Nat × Nat) :=
  [(1548105507925092723293890560000, 22), (1950612939985616831350302105600, 22),
    (2167347711095129812611446784000, 22), (3612246185158549687685744640000, 23),
    (4238368857252698300217940377600, 23), (4816328246878066250247659520000, 23),
    (6896810037806288082274282444800, 23), (940474096064493829401038515200, 22),
    (849246450061765151064077107200, 22), (955402256319485794947086745600, 22),
    (2322158261887639084940835840000, 23), (2612428044623593970558440320000, 23),
    (6146462649433844702952774864000, 23)]

private def frontier17 : List (Nat × Nat) :=
  [(284851413458217061086075863040000, 24), (356064266822771326357594828800000, 24),
    (448640976196691871210569484288000, 24), (498489973551879856900632760320000, 24),
    (548338970907067842590696036352000, 24), (913898284845113070984493393920000, 24),
    (1586266308695446258923084962304000, 25), (1744892939564990884815393458534400, 25),
    (156261346811364787795790187724800, 24), (214859351865626583219211508121600, 24),
    (480686760210741290582753018880000, 24), (534096400234156989536392243200000, 24),
    (1413686409369784281679138218720000, 25)]

private def frontier18 : List (Nat × Nat) :=
  [(91722155133545893669716427898880000, 26), (81894781369237405062246810624000000, 26),
    (92868682072715217340587883247616000, 26), (137583232700318840504574641848320000, 26),
    (328357125899957375597078587196928000, 26), (364841250999952639552309541329920000, 26),
    (35940109766613901193031743176704000, 26), (49417650929094114140418646867968000, 26),
    (99502159363623447150629874908160000, 26), (122842172053856107593370215936000000, 26)]

private def frontier19 : List (Nat × Nat) :=
  [(21096095680715555544034778416742400000, 28), (25315314816858666652841734100090880000, 28),
    (20719379686417063480748443087872000000, 28), (92304836502988017806734313956469760000, 28),
    (9919470295585436729276761116770304000, 27), (31079069529625595221122664631808000000, 28)]

private def frontier20 : List (Nat × Nat) :=
  [(7278153009846866662691998553776128000000, 29),
    (5718548793451109520686570292252672000000, 29),
    (27599146114393417324213559872984458240000, 30),
    (2053330351186185402960289551171452928000, 29),
    (10007460388539441661201498011442176000000, 29)]

private def frontier21 : List (Nat × Nat) :=
  [(2008770230717735198902991600842211328000000, 31),
    (2992230656173293056699247905421210624000000, 31),
    (3222402245109700214906882359684380672000000, 31)]

private def frontier22 : List (Nat × Nat) :=
  [(646824014291110734046763295471192047616000000, 33),
    (825855661103828883648992421896254132224000000, 33),
    (963498271287800364257157825545629820928000000, 33),
    (1111728774562846574142874414091111331840000000, 33)]

private def frontier23 : List (Nat × Nat) :=
  [(208277332601737656363057781141723839332352000000, 35)]

private def frontier24 : List (Nat × Nat) :=
  [(76646058397439457541605263460154372874305536000000, 37)]

private def frontier25 : List (Nat × Nat) :=
  [(29968608833398827898767658012920359793853464576000000, 39)]

private def frontier26 : List (Nat × Nat) :=
  [(13785560063363460833433122685943365505172593704960000000, 40)]

private def frontier27 : List (Nat × Nat) :=
  [(6341357629147191983379236435533948132379393104281600000000, 42)]

private def frontier28 : List (Nat × Nat) :=
  []

private theorem frontier0_exact : IsFrontier 0 frontier0 := by
  intro n
  change n ∈ [1] ↔ n = 1
  exact List.mem_singleton

section

-- Each closed check evaluates one literal frontier and its outgoing edges.
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

private theorem frontier1_exact : IsFrontier 1 frontier1 :=
  advance (children := frontier1) frontier0_exact (by decide +kernel)

private theorem frontier2_exact : IsFrontier 2 frontier2 :=
  advance (children := frontier2) frontier1_exact (by decide +kernel)

private theorem frontier3_exact : IsFrontier 3 frontier3 :=
  advance (children := frontier3) frontier2_exact (by decide +kernel)

private theorem frontier4_exact : IsFrontier 4 frontier4 :=
  advance (children := frontier4) frontier3_exact (by decide +kernel)

private theorem frontier5_exact : IsFrontier 5 frontier5 :=
  advance (children := frontier5) frontier4_exact (by decide +kernel)

private theorem frontier6_exact : IsFrontier 6 frontier6 :=
  advance (children := frontier6) frontier5_exact (by decide +kernel)

private theorem frontier7_exact : IsFrontier 7 frontier7 :=
  advance (children := frontier7) frontier6_exact (by decide +kernel)

private theorem frontier8_exact : IsFrontier 8 frontier8 :=
  advance (children := frontier8) frontier7_exact (by decide +kernel)

private theorem frontier9_exact : IsFrontier 9 frontier9 :=
  advance (children := frontier9) frontier8_exact (by decide +kernel)

private theorem frontier10_exact : IsFrontier 10 frontier10 :=
  advance (children := frontier10) frontier9_exact (by decide +kernel)

private theorem frontier11_exact : IsFrontier 11 frontier11 :=
  advance (children := frontier11) frontier10_exact (by decide +kernel)

private theorem frontier12_exact : IsFrontier 12 frontier12 :=
  advance (children := frontier12) frontier11_exact (by decide +kernel)

private theorem frontier13_exact : IsFrontier 13 frontier13 :=
  advance (children := frontier13) frontier12_exact (by decide +kernel)

private theorem frontier14_exact : IsFrontier 14 frontier14 :=
  advance (children := frontier14) frontier13_exact (by decide +kernel)

private theorem frontier15_exact : IsFrontier 15 frontier15 :=
  advance (children := frontier15) frontier14_exact (by decide +kernel)

private theorem frontier16_exact : IsFrontier 16 frontier16 :=
  advance (children := frontier16) frontier15_exact (by decide +kernel)

private theorem frontier17_exact : IsFrontier 17 frontier17 :=
  advance (children := frontier17) frontier16_exact (by decide +kernel)

private theorem frontier18_exact : IsFrontier 18 frontier18 :=
  advance (children := frontier18) frontier17_exact (by decide +kernel)

private theorem frontier19_exact : IsFrontier 19 frontier19 :=
  advance (children := frontier19) frontier18_exact (by decide +kernel)

private theorem frontier20_exact : IsFrontier 20 frontier20 :=
  advance (children := frontier20) frontier19_exact (by decide +kernel)

private theorem frontier21_exact : IsFrontier 21 frontier21 :=
  advance (children := frontier21) frontier20_exact (by decide +kernel)

private theorem frontier22_exact : IsFrontier 22 frontier22 :=
  advance (children := frontier22) frontier21_exact (by decide +kernel)

private theorem frontier23_exact : IsFrontier 23 frontier23 :=
  advance (children := frontier23) frontier22_exact (by decide +kernel)

private theorem frontier24_exact : IsFrontier 24 frontier24 :=
  advance (children := frontier24) frontier23_exact (by decide +kernel)

private theorem frontier25_exact : IsFrontier 25 frontier25 :=
  advance (children := frontier25) frontier24_exact (by decide +kernel)

private theorem frontier26_exact : IsFrontier 26 frontier26 :=
  advance (children := frontier26) frontier25_exact (by decide +kernel)

private theorem frontier27_exact : IsFrontier 27 frontier27 :=
  advance (children := frontier27) frontier26_exact (by decide +kernel)

private theorem frontier28_exact : IsFrontier 28 frontier28 :=
  advance (children := frontier28) frontier27_exact (by decide +kernel)

private theorem lastVertex_mem :
    6341357629147191983379236435533948132379393104281600000000 ∈
      frontier27.map Prod.fst := by
  decide +kernel

end

private theorem path27 : ReachableDepth 27 :=
  ⟨_, (frontier27_exact _).mp lastVertex_mem⟩

private theorem no_path28 (n : Nat) : ¬ ReachableIn 28 n := by
  intro h
  have hmem : n ∈ ([] : List Nat) := (frontier28_exact n).mpr h
  exact List.not_mem_nil hmem

private theorem depth_le_27 : ∀ k n : Nat, ReachableIn k n → k ≤ 27 := by
  intro k
  induction k with
  | zero =>
    intro _ _
    exact Nat.zero_le _
  | succ k ih =>
    intro n h
    obtain ⟨a, ha, hs⟩ := h
    have hk := ih a ha
    by_contra hlarge
    have heq : k.succ = 28 := by omega
    apply no_path28 n
    rw [← heq]
    exact ⟨a, ha, hs⟩

/-- The longest finite legal path from 1 has 27 edges, hence 28 terms including
the initial 1. Every infinite legal sequence would give a path with 28 edges. -/
theorem result :
    ReachableDepth 27 ∧
      (∀ k : Nat, ReachableDepth k → k ≤ 27) ∧
      ¬ (∃ a : Nat → Nat, a 0 = 1 ∧ ∀ k : Nat, QuotientStep (a k) (a (k + 1))) := by
  refine ⟨path27, ?_, ?_⟩
  · rintro k ⟨n, hpath⟩
    exact depth_le_27 k n hpath
  · rintro ⟨a, hroot, hstep⟩
    have hpath (k : Nat) : ReachableIn k (a k) := by
      induction k with
      | zero => exact hroot
      | succ k ih => exact ⟨a k, ih, hstep k⟩
    exact no_path28 (a 28) (hpath 28)

end D5.S3.Arith.Digits.HarshadBaseTwentyFour
