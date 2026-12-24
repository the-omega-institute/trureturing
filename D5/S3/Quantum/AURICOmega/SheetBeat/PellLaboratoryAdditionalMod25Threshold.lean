/- GID: D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryAdditionalMod25Threshold
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryAdditionalMod25Threshold
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryAdditionalMod25Threshold.has_hit_at_additional_mod25_root; result=D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryAdditionalMod25Threshold.no_hit_at_additional_mod25_root; claim=D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryAdditionalMod25Threshold.has_hit_at_additional_mod25_root
   digest: Seven additional point roots modulo 25 exclude exact finite Pell threshold hits. -/

import D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold
import Mathlib.Data.ZMod.Basic

/-! A shared exact table for each of two Pell point-residue classes modulo 25. -/

set_option autoImplicit false
set_option warningAsError true

-- The utility header stores full declaration selectors on one line.
set_option linter.style.longLine false

namespace D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryAdditionalMod25Threshold

open D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicBlockTransport
open BlockCoordinates

private abbrev Residue := ZMod 25
private abbrev State := BlockCoordinates Residue

private def scale (factor : Residue) (s : State) : State :=
  ⟨factor * s.u, factor * s.v, factor * s.z, factor * s.h, factor * s.k⟩

private theorem scale_mul (a b : Residue) (s : State) :
    scale a (scale b s) = scale (a * b) s := by
  cases s
  simp only [scale, mul_assoc]

private theorem step_scale (r factor : Residue) (s : State) (row : Fin 3) :
    step r (scale factor s) row = scale (factor ^ 2) (step r s row) := by
  rcases s with ⟨u, v, z, h, k⟩
  fin_cases row <;>
    norm_num [step, pinch, square, scale, Fin.ext_iff] <;>
    ring_nf <;> trivial

private theorem read_scale (factor : Residue) (s : State) :
    read (scale factor s) = factor * read s := by
  cases s
  simp only [BlockCoordinates.read, scale]
  ring

private theorem unit_iff_mod5 (x : Residue) : IsUnit x ↔ x.val % 5 ≠ 0 := by
  have h : (List.finRange 25).all
      (fun i => decide (i.val.Coprime 25 ↔ i.val % 5 ≠ 0)) = true := by decide +kernel
  have hval : x.val.Coprime 25 ↔ x.val % 5 ≠ 0 :=
    of_decide_eq_true (List.all_eq_true.mp h ⟨x.val, x.val_lt⟩ (List.mem_finRange _))
  rw [← hval]
  simpa only [ZMod.natCast_zmod_val] using ZMod.isUnit_iff_coprime x.val 25

private def firstUnit (s : State) : Residue :=
  if s.u.val % 5 ≠ 0 then s.u else
  if s.v.val % 5 ≠ 0 then s.v else
  if s.z.val % 5 ≠ 0 then s.z else
  if s.h.val % 5 ≠ 0 then s.h else s.k

private def field (word offset width : Nat) : Nat :=
  (word >>> offset) % (2 ^ width)

/-- Sixteen consecutive 67-bit rows per chunk. -/
private def readChunk (chunks : Array Nat) (index : Nat) : Nat :=
  field chunks[index / 16]! (67 * (index % 16)) 67

-- Each packed table line is a single generated integer.
set_option linter.style.longLine false in
private def table2 : Fin 285 → Nat := readChunk #[
  0x148a04f2000d5518226110952002d6a5844823112400855410884401f0000003cc10f0543a48008ea4021c0d84c900389480434190c0000001eb085c2c1524004c50c10a04c24480304a1821108039b0011c5a841e0e06b600710b50830160a00000052a1048200e000000a40206018112001c4f3040a0401a40011de6080c04010000003661,
  0x1813c7e4802647ac24e268f1b00402f584984b1bc800aadf0092866496c00183d61240c48f2001757c02462291000000058048642209200225f509007e3e2400923ea11e8f076d8020b7d423a1b0e640054cf58470371b4800a85e608d468336c00b83ea1190b863200035798230178ba4001aaf5845a27164800a994608ac4a2a4801582821,
  0x34848264802a65402680986c90004caa84ce5f333600586950998ba652400babc213216cc72002a1a042632d15db00056fa84c4612fb6000ae950984c05e240155bc212f978ba4800c679825c2b16e40018d4804b6542d3600341e60964b05690001ad0212c15caad801617d42562a951b0040cf304a652288000000b508e88250240049bd61,
  0x3d1d8f32002152d42783b9da4002ea58049a7539920032ca609d4e81e4800b0aa01398782e900170518237379c9b0040c5804e4150b120035550092ce26f6c010596a1389c03a4800d052c26f0e854900182aa84926e369200598a609b8281c480105a8c136870d890002b540247341adb002e05a84d61b3512008194b08c4d2686c00681601,
  0x489e5212000d52ac28f471d49001aa58051c8d3a24005995508e502716c0100956140858e04800cb51828c36a2c90054c5805166c45240032d5508bcd67b6c001815613d9a82448016651820344a20000000a5850e86429200260a60a11068224018214c11b1c902d802152982803e1fe4005565804fc7d3e4800ac0b508b8f6696c015814c1,
  0x552a54e9002102d42a95429a400560a8054ea652c800855500a913aa36c0010bd6151a69444800d52d42a24c279200056a08542a04eb60032de10a813e9c24001594c14fa793690021055429d4e26890054c5a85389b4ca400585410a69329848015aa8c10225d2c00000051828042a5490011c5804f094419200710b00a4d247d9001531561,
  0x3813070900170a1826c1a92a40042b4a85144a5a48003568b0ad0928c6c01583cc1091208090002ba40240238be40042afa843630192400aae8b09a86448480105d0c159aa96448002b7982b253ac52002c2508562a555c8000994b0ac146af6c00b33c2157a893e4801612982ae56aa89002c2f3055aac54a4000aca10ab156a8900060a961,
  0x5e904844800d0a2c2925e2e9b0042aa30578bb281200356900ae8a041240065d0c109900609000cba542905b2e5b00560a305724f5c1200a9a9009e56eb66c001829615b8f87e480206a2c2b61f93c9002cd43051ab5274800a9a8b0ad51e4d6c010abcc13a1387b2002b0a5421d1c0e92002eb45842c4326240058690090c724b9001583ea1,
  0x6605d1a90017552c21767ad640054343059e3b47b600819f00b291414480155a9610a2d19d200035a182ce460d1b001a0f8059acc399200225550b2cdcca2400922aa13e2f592d8020b5542c86231e40054ca5858cc5624800a854609d986b76c00b82aa1612f9832000355182c05fafa4001aaa5842a3a21a40059a9509f574bd6c0100a961,
  0x6e36db1200021a182db06839b002e0f585b4d96ba4000c1460b65b0d690006850216c03820d8020b7ac2d76b35640056b4a85ac106a3600305f00b55a80d6c00133e01641ccea48009352c2c0369b89004c8a585a6d262c800aad500b4582d09000baaa013fb2578d802065402c9212ec9001834a84eeb961b600341500b0d703e24001352a1,
  0x75b79b890017555420f7539d2002ea5a85d4e9734800819410ba5d0e56c001352017403c224802b57ac2e773392400042a305cce571b6005c28b0b9422e2240060bc217238dc2d8020ba2c2e3713809002d6f805c2e0079200099e10839b4df2400b596016fb5dbc9002015182de6ab6e40040d40841add6d1200304a10b75b8d9480155aaa1,
  0x77a09064802a67c02ee41a5090004cfa84a07e402400585f009090e934800babd61439fd252002a12982bb499f92002ccfa847c91422400aadeb0a11207790001a94c1279e0f490002b7c02b83d245200196fa8476cc471200304b508d116ca24001316a108b9dda9002ab2d42ed723b24001a0a085d8e1743600306900841beeb2400131421,
  0x1e1cd984800d02ac233651b890040c558588f57bb6008568608787acf900155d2015f3d9ded802b0a1821c670d64002eb4804828043a4005c1e60b15e4f56c010352017aa150c4800d57c02d27a3c9b004174a85e8f34a9200341eb0bc92a85240060bea11fa10f090020b7982d0773c5b002e14a85e294781200819eb0b05deee6c00685201,
  0x12bee01200030a543007cbf9b00402f08446ff7ec800a9a860bfdfcfc6c00633ea17f0904c4800352c02227ebee4004034a85fafc7d36000c1e10bf04c2b24015096017dbe9f2d8016b7982fa15be09001965585f2f8121200598ab0be05423480010aa0163bdde8d80201a2c2f7433cc900196f3057ef17b36000c28b0bd9e0822400b33cc1,
  0x4a301849002ab2ac2f0613452004165304590685b6000c2810c2e0709240065bd6115401ff2000d5a1822885421b0040340861509839200599eb0c24522d480010960113c220cd800c6a5430883c1490006af8060e2d822400854a10c1a0b03240150be0182c120490016b2ac30416406400402aa86070214a400ac0a10c0a02289000182aa1,
  0x2bc421e4800c62983102c971200542a584ab0f8712005d4a10c3cb86448001aa9612a43a1a4800212d430e32431200416a8061b0c2ca4005c1500c30c658900108516142b219a9001662d428365b012001965a852ac66424005d4ab0a199ad34800b0960166b1da52002b05542f369b192002e0530504d165a4000acb00b2da0bf90010aaaa1,
  0x4da9161200215a402995846240004d4585311850c8003068b0c615ea06c01083e0132c4e2e90020b2c02608bc592002e058062e6233c8008414b097a2d1548015095618b19e2920003550425d8ac4d20006a55862b14894800319500c50cd116c010350c189c48c52002a150431288985b001a143062265301200085f5096a1b102401559421,
  0x406170a6c00b5d0c1713b6389000302982e08e3a9200402530638ec74c800ad5550b51d6dd24015a956155ab966d80210a402a859c6db0019740854d1b8d36000868b0c6d65192401533ea152c695cd80166a0431a8cab49001aafa8632b1562400ad4a60a7942a49001585201
] ∘ Fin.val

set_option linter.style.longLine false in
private def table4 : Fin 313 → Nat := readChunk #[
  0x158a8520000c12ac2281209c00004255844c25120000598a1088c44210000003d611007c3c48030455421d0e06c900130aa84121a0c80008040000602e0e00004c3d610b054220001c47d42060a04c0002c200002411080000239f5083c1c0d0001823d610602c14000000a2c2090401c00dc02a2bc0c0502001b58545780c04010000003661,
  0x278783e480030a4024e2687890004d4304981d25b600a869509283849240060d0c12406c38480201a40247231164006080a8488432148009e0060904524000001315611f89c7c0000cb28423d188f00004025a84762f1d0000804a108e4703790018980c11b0d469200098054233190c40000605a84602c178000318b508b85a2c0000181421,
  0x349941a00020629826833998000556a084ce0e0b80000acb509982e6500006814c13218cc200020b52c263310480001a05084c2120b0000084a60980b65f00015aa9612f8442a0000c12c025e2e96c000182a084ba5c0800005c0ab096c201100001316012d164b00000002ac2572b1549006094a84a853291200262950944a0206c001ad2a1,
  0x3d97cf400002650427a0a9700004165584f26d3c00000ad5509e0d60f00015094213b9a4ec000175504276068380002c25a848a751ca4000980609d06e389000158161399186f2000350542431b1c92005420a84e2352148003040609c068359001008201379b8da00016155426e0c1b000006a5084da6c358000840ab09a8cc69000010aaa1,
  0x471389e9000307c028d4613920004cf305188b2692000ae8b0a289852240150bea12912d12d80201a402882521d200182f3050e494312005868b0a14904a480100be011ba108e9000350542832291a4000600805043822c8000980608d4888148006080c14010c692002a105427f2110e4002c20584fc613e80005c14b09f42c7c0001031421,
  0x538c0760000355402a652a8c00056140854aa417000032d4b0a90742d0000b594c1518b8600002a154020351284000000a585409f4f1200c11f50a75389b24004c3ea14d264aed800357d42982a958900060f8052e962a9200099e60a54a8946c0150bea14994d244800c17982912914c900402f80520562892000d5f509591e506c00185201,
  0x5cae16e0000d5a542b820ad80002cca0856eb65a80000854b0ad880b400010a96015aad0540002b02c02b357ac80004214a8564ae130000585460ac560af0000b0d021580a07e0002a65542af1fab8000056a3055c3e128000840b00ab558a90000b35161562ac660002015042ab550c80001aa530552331e80005ad460aa146a70000b5d161,
  0x639fd00d8016102c2c654b1400019745858a3d6200000c1410b1078aa00015314c161a9d84000215a042c21da900002cca58582b7600000a9a950b016a2b000065a8215fac97c00002ba042be130a00001aaaa8470473aa4000ac0b0af4e6746c001581615e20ce6d8003505423439111200402080576713fb600304060ae8e0716c01008201,
  0x2ab551ed80026a182d446a3a4000605805a6d246c800098a60b49a28c480015bd616887d16480035a542d0452452005425a84a68967b600306860b3910cd90006094c166a1d989001617ac2cc4306c9005434a859685444800804b00918728448001802016520906d800300402c93a209b0004c030484811b24005840b0b2100706c015082a1,
  0x742793e4800302c02e77327890004c5305ca9d723600a84b50b8d38e224006094c170a6d384802012c02e04fa6890006a5a853edf4cb6000c1f00b792e9848001816016eb712e9000262982dc28a58900056f585b6954d9200a84b50a6d28da6c0100be016ca4db09000c12982d8491309002c2f585ae9149a400804b00b59309048001a96a1,
  0x7d1edf2000201a182f93d1740002d6a8041ef87a80000d5eb0be1ee6f0000bad0217bbd8dc0002065182f60786000018c5805ea6f3c800031a860839e2f40001083d617a1a8ee00020ba4020d79bc400006af085e6f2340000a868b0bc8ec6700006328c1789a0d4000170a402f077bb89006085a85daec759200260b50ba9d2a06c001a96a1,
  0xabf2040000d07843022f1800005574a84eabc5e92000ac0b091d94bc24001a82a1222ed8e4800c10182725d2ec90040208042501800000aadf50c04fcff000060d021803fdfc0002b5a2c2ff3ebf400004ca805fcfd318000305500bf4f86200015a96a108be9f80002b57d42fc7c978000061430420fb7d0000819e10becc07b0000bad2a1,
  0x4933c3ad80161a2c21c67421b00182a30610cd83c800584ab0c1d9848480150bea10db2d9cd8020154028464b28900060080472bd6492000980608d990ba24015082a140b1d9048016102c2187ac18000542f5860c79828000aae810c14f0f600006828c10bbd2080002a17843043bbc800006b45842d008180005d5f50c0dfc640000135021,
  0x4f43dbed800267982506eb7a400060a8051f0e6ec800099460c3920dc480015956186b6dc29002a155429c6d431b00182f30512d985c800305460c2db08a4800b0956125b5db32002015402206f35a40006aaa852c206ab6000ae8b087da6d46c00182a010f429a6d8002651830a84b4a4000565586124f68a4000d5f50875a0d7900150aaa1,
  0x903b9de48003054031f8f3b890004ca3050ced65b600a85550c75d91c240060a8c18dbadd848020154031a77ba890006aaa85df1974b6000c0b00c61cee84800182a018bc59ce9000265183164d39890005655862ae5759200a85550badc9146c0100960189b8e249000c1518312712549002c2558622e171a400805500c41d0e048001aaaa1,
  0x93b164a0002a1a4032692ab000006b48064ac45580003195508be48a600006abcc116aa1860002017d422c61c9000054cf30648c25280000869008aa46b9000015bc2191c8970000161a1832215904000420a80452b9608000ad5e6089d66bf0001583e0112c85620000267ac3215f2c000056b430448b1598000855f00a2da8f06c001aaaa1,
  0x7315e1ed8002b7ac2d56b43a400056a584a90d88c800a86950b8a18546c00b0bd6167c2da120016152c24d78429b00056a585e08e84c8000d4b5092610ed6c00b0a96176c1d0b2002a12d424060ca00002c2f08650c09100000ae8608f97f21000060bd611e4995a00021578423a532a0000060fa8464c6938000ac1e108c64f260000b5bd61,
  0x99cca3e900026a1833275478900056a586631d982400306860cc238e52400b0a96197c6e3a900201a4032e9046920006b4a85dd2d8cb600098a60a662f1890001852016fcb22f200026a1832c70459200056a58657158da400a86950bb2292a6c006094c16d44e532000c1a183298936d2002c2a585291189c80080690095e311090001ad2a1,
  0x724be632002017c02a09a4ba40006afa863ca096b6000acab0c3e212c900015d1614ecae5f2002a17d431c95275b002c25586192986c8005868b09f20735000100bcc13641a6c0001707c026b9b3e0000416f8066d057b800008695099608f30000633e01314d602000030798335321f80002d74804b9027d8000085e60cd23f204800185201,
  0x4b65d38900015bd61954de572001617ac2b49448c000420fa8554ad630000085f00ba667349000183e018cce2672000267983388d4c9200057458629319bc800305e60cde61154800b0d161
] ∘ Fin.val

private def point (base : Residue) (digit : Fin 5) : Residue :=
  base + 5 * (digit.val : Residue)

private def state {n : Nat} (table : Fin n → Nat) (i : Fin n) (digit : Fin 5) : State :=
  let word := table i
  let coord (j : Nat) : Residue :=
    (field word (5*j) 5 : Residue) + 5 * (digit.val : Residue) *
      (field word (25 + 3*j) 3 : Residue)
  ⟨coord 0, coord 1, coord 2, coord 3, coord 4⟩

private def nextIndex {n : Nat} (table : Fin n → Nat) (i : Fin n) (row : Fin 3) : Nat :=
  field (table i) (40 + 9*row.val) 9

private def successor {n : Nat} (table : Fin n → Nat) (i : Fin n) (row : Fin 3) : Fin n :=
  if h : nextIndex table i row < n then ⟨nextIndex table i row, h⟩ else i

private def factor {n : Nat} (table : Fin n → Nat) (base : Residue)
    (i : Fin n) (digit : Fin 5) (row : Fin 3) : Residue :=
  firstUnit (step (point base digit) (state table i digit) row)

private abbrev EdgeGood {n : Nat} (table : Fin n → Nat) (base : Residue)
    (i : Fin n) (digit : Fin 5) (row : Fin 3) : Prop :=
  let f := factor table base i digit row
  nextIndex table i row < n ∧ f.val % 5 ≠ 0 ∧
    step (point base digit) (state table i digit) row = scale f (state table (successor table i row) digit)

private abbrev SideNonzero {n : Nat} (table : Fin n → Nat) (base : Residue)
    (i : Fin n) (digit : Fin 5) (row : Fin 3) : Prop :=
  read (step (point base digit) (state table i digit) row) ≠ 0

private abbrev EntryGood {n : Nat} (table : Fin n → Nat) (base : Residue)
    (exception : Fin 5) (i : Fin n) (digit : Fin 5) : Prop :=
  EdgeGood table base i digit 0 ∧ EdgeGood table base i digit 1 ∧ EdgeGood table base i digit 2 ∧
    (digit ≠ exception → SideNonzero table base i digit 0 ∧ SideNonzero table base i digit 1)

private def checkEntry {n : Nat} (table : Fin n → Nat) (base : Residue)
    (exception : Fin 5) (i : Fin n) : Bool :=
  (List.finRange 5).all (fun digit => decide (EntryGood table base exception i digit))

private theorem entry_checked {n : Nat} {table : Fin n → Nat} {base : Residue}
    {exception : Fin 5} (cert : (List.finRange n).all (checkEntry table base exception) = true)
    (i : Fin n) (digit : Fin 5) : EntryGood table base exception i digit :=
  of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp cert i (List.mem_finRange i)) digit (List.mem_finRange digit))

private theorem edge_checked {n : Nat} {table : Fin n → Nat} {base : Residue}
    {exception : Fin 5} (cert : (List.finRange n).all (checkEntry table base exception) = true)
    (i : Fin n) (digit : Fin 5) (row : Fin 3) : EdgeGood table base i digit row := by
  obtain ⟨h0, h1, h2, _⟩ := entry_checked cert i digit
  fin_cases row
  · exact h0
  · exact h1
  · exact h2

private theorem folded_state {n : Nat} {table : Fin n → Nat} {base : Residue}
    {exception : Fin 5} (cert : (List.finRange n).all (checkEntry table base exception) = true)
    (digit : Fin 5) (rows : List (Fin 3)) (i : Fin n) (u : Residue)
    (hu : IsUnit u) :
    ∃ j v, IsUnit v ∧ rows.foldl (step (point base digit)) (scale u (state table i digit)) =
      scale v (state table j digit) := by
  induction rows generalizing i u with
  | nil => exact ⟨i, u, hu, rfl⟩
  | cons row rows ih =>
    obtain ⟨_, hf, heq⟩ := edge_checked cert i digit row
    simp only [List.foldl_cons, step_scale, heq, scale_mul]
    exact ih (successor table i row) (u ^ 2 * factor table base i digit row)
      ((hu.pow 2).mul ((unit_iff_mod5 _).mpr hf))

private theorem side_nonzero {n : Nat} {table : Fin n → Nat} {base : Residue}
    {exception : Fin 5} (cert : (List.finRange n).all (checkEntry table base exception) = true)
    (digit : Fin 5) (hd : digit ≠ exception) (initial : Fin n)
    (hs : (seed : State) = scale 4 (state table initial digit))
    (rows : List (Fin 3)) (side : Fin 3) (hside : side = 0 ∨ side = 1) :
    read (step (point base digit) (rows.foldl (step (point base digit)) seed) side) ≠ 0 := by
  have h4 : IsUnit (4 : Residue) := (unit_iff_mod5 _).mpr (by decide +kernel)
  obtain ⟨i, u, hu, hi⟩ := folded_state cert digit rows initial 4 h4
  obtain ⟨h0, h1⟩ := (entry_checked cert i digit).2.2.2 hd
  have hn : SideNonzero table base i digit side := by
    rcases hside with rfl | rfl
    · exact h0
    · exact h1
  rw [hs, hi, step_scale, read_scale]
  intro hz
  obtain ⟨inverse, hinv⟩ := isUnit_iff_exists_inv'.mp (hu.pow 2)
  have h := congrArg (inverse * ·) hz
  rw [← mul_assoc, hinv, one_mul, mul_zero] at h
  exact hn h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
-- Kernel reduction checks transitions at all 285 states for each of the five lift digits.
private theorem table2_checked : (List.finRange 285).all (checkEntry table2 2 4) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
-- Kernel reduction checks transitions at all 313 states for each of the five lift digits.
private theorem table4_checked : (List.finRange 313).all (checkEntry table4 4 0) = true := by
  decide +kernel

/-- A nonzero comparison for any chronological prefix followed by a side row. -/
private def SideCertificate (r : Residue) : Prop :=
  ∀ (rows : List (Fin 3)) (side : Fin 3), (side = 0 ∨ side = 1) →
    read (step r (rows.foldl (step r) seed) side) ≠ 0

private theorem side_base_two (d : Fin 5) (hd : d ≠ 4) : SideCertificate (2 + 5*(d.val : Residue)) := by
  have hseed : ∀ d : Fin 5, (seed : State) = scale 4 (state table2 0 d) := by decide +kernel
  exact side_nonzero table2_checked d hd 0 (hseed d)

private theorem side_base_four (d : Fin 5) (hd : d ≠ 0) : SideCertificate (4 + 5*(d.val : Residue)) := by
  have hseed : ∀ d : Fin 5, (seed : State) = scale 4 (state table4 0 d) := by decide +kernel
  exact side_nonzero table4_checked d hd 0 (hseed d)

private theorem side_for_successful_point (r : Residue)
    (hr : r = 2 ∨ r = 7 ∨ r = 12 ∨ r = 17 ∨ r = 9 ∨ r = 14 ∨ r = 19 ∨ r = 24) :
    SideCertificate r := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact side_base_two 0 (by decide)
  · exact side_base_two 1 (by decide)
  · exact side_base_two 2 (by decide)
  · exact side_base_two 3 (by decide)
  · exact side_base_four 1 (by decide)
  · exact side_base_four 2 (by decide)
  · exact side_base_four 3 (by decide)
  · exact side_base_four 4 (by decide)


open Polynomial
open PellLaboratoryBellGap (score)
open PellLaboratoryDyadicThreshold (no_hit_of_side_certificate)

/-- A finite squared-score hit whose primitive relation has a root at one of
the seven additional certified points modulo 25. -/
def has_hit_at_additional_mod25_root : Prop :=
  ∃ (r : ZMod 25) (c : ℝ) (gs : List (Fin 64)) (Q : Polynomial ℤ),
    (r = 2 ∨ r = 7 ∨ r = 17 ∨ r = 9 ∨ r = 14 ∨ r = 19 ∨ r = 24) ∧
      0 ≤ c ∧ c ≤ 1 ∧ gs ≠ [] ∧
      Q.IsPrimitive ∧ Irreducible (Q.map (Int.castRingHom ℚ)) ∧
      Q.eval₂ (Int.castRingHom ℝ) ((1 - c) / 2) = 0 ∧
      Q.eval₂ (Int.castRingHom (ZMod 25)) r = 0 ∧
      score c gs ^ 2 = 196 / 25

/-- The joint affine certificate excludes exact finite threshold hits at these seven points. -/
theorem no_hit_at_additional_mod25_root : ¬ has_hit_at_additional_mod25_root := by
  rintro ⟨r, c, gs, Q, hr, hc, hc₁, hne, hprim, hirr, hroot, hmod, hit⟩
  have cert : SideCertificate r := by
    apply side_for_successful_point
    rcases hr with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  exact no_hit_of_side_certificate r cert hc hc₁ gs hne hprim hirr hroot hmod hit

end D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryAdditionalMod25Threshold
