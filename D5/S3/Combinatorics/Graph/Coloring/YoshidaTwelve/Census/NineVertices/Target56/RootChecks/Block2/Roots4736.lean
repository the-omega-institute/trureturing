/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block2/Roots4736
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block2/Roots4736.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots4736

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 8654), (1, leaf 8655)],
  branch [(0, leaf 8654), (1, leaf 8656)],
  branch [(0, leaf 8657), (1, leaf 8658)],
  branch [(0, leaf 8662), (1, leaf 8649)],
  branch [(0, leaf 8661), (1, leaf 8649)],
  branch [(0, leaf 8650), (1, leaf 8651)],
  branch [(0, leaf 8652), (1, leaf 8653)],
  branch [(0, leaf 8654), (1, leaf 8655)],
  branch [(0, leaf 8663), (128, leaf 8664)],
  branch [(0, leaf 8665), (1, leaf 8666)],
  branch [(0, leaf 8667), (1, leaf 8668)],
  branch [(0, leaf 8669), (1, leaf 8670)],
  branch [(0, leaf 8671), (1, leaf 8666)],
  branch [(0, leaf 8667), (1, leaf 8672)],
  branch [(0, leaf 8669), (1, leaf 8670)],
  branch [(0, leaf 8665), (1, leaf 8666)],
  branch [(0, leaf 8667), (1, leaf 8668)],
  branch [(0, leaf 8673), (1, leaf 8666)],
  branch [(0, leaf 8671), (1, leaf 8666)],
  branch [(0, leaf 8667), (1, leaf 8674), (3, leaf 8675)],
  branch [(0, leaf 8669), (1, leaf 8670)],
  branch [(0, leaf 8676), (128, leaf 8677)],
  branch [(0, leaf 8678), (1, leaf 8679), (2, leaf 8680), (3, leaf 8681), (7, leaf 8682), (15, leaf
    8683)],
  branch [(0, leaf 8613), (1, leaf 8614)],
  branch [(0, leaf 8684), (1, leaf 8679), (2, leaf 8680), (3, leaf 8681), (7, leaf 8685), (15, leaf
    8686)],
  branch [(0, leaf 8687), (1, leaf 8688)],
  branch [(0, leaf 8689), (1, leaf 8690)],
  branch [(0, leaf 8691), (1, leaf 8690)],
  branch [(0, leaf 8689), (1, leaf 8690)],
  branch [(0, leaf 8692), (1, leaf 8693), (3, leaf 8694), (7, leaf 8695), (15, leaf 8696)],
  branch [(0, leaf 8697), (1, leaf 8698)],
  branch [(0, leaf 8699), (1, leaf 8700)],
  branch [(0, leaf 8662), (1, leaf 8649)],
  branch [(0, leaf 8662), (1, leaf 8649)],
  branch [(0, leaf 8701), (1, leaf 8702)],
  branch [(0, leaf 8703), (1, leaf 8704)],
  branch [(0, leaf 8705), (1, leaf 8706)],
  branch [(0, leaf 8707), (1, leaf 8704)],
  branch [(0, leaf 8708), (1, leaf 8706)],
  branch [(0, leaf 8709), (1, leaf 8710)],
  branch [(0, leaf 8711), (1, leaf 8704)],
  branch [(0, leaf 8712), (1, leaf 8713)],
  branch [(0, leaf 8709), (1, leaf 8714)],
  branch [(0, leaf 8715), (1, leaf 8704)],
  branch [(0, leaf 8716), (1, leaf 8706)],
  branch [(0, leaf 8717), (1, leaf 8706)],
  branch [(0, leaf 8709), (1, leaf 8710)],
  branch [(0, leaf 8718), (1, leaf 8704)],
  branch [(0, leaf 8708), (1, leaf 8706)],
  branch [(0, leaf 8711), (1, leaf 8704)],
  branch [(0, leaf 8719), (1, leaf 8706)],
  branch [(0, leaf 8717), (1, leaf 8706)],
  branch [(0, leaf 8720), (2, leaf 8721)],
  branch [(0, leaf 8722), (128, leaf 8723), (129, leaf 8706)],
  branch [(0, leaf 8724), (1, leaf 8725)],
  branch [(0, leaf 8726), (1, leaf 8727)],
  branch [(0, leaf 8726), (1, leaf 8727)],
  branch [(0, leaf 8728), (1, leaf 8729)],
  branch [(0, leaf 8730), (1, leaf 8725)],
  branch [(0, leaf 8731), (1, leaf 8725)],
  branch [(0, leaf 8732), (1, leaf 8733)],
  branch [(0, leaf 8724), (1, leaf 8725)],
  branch [(0, leaf 8731), (1, leaf 8725)],
  branch [(0, leaf 8726), (1, leaf 8727)],
  branch [(0, leaf 8726), (1, leaf 8727)],
  branch [(0, leaf 8734), (1, leaf 8725)],
  branch [(0, leaf 8730), (1, leaf 8725)],
  branch [(0, leaf 8731), (1, leaf 8725)],
  branch [(0, leaf 8732), (1, leaf 8733)],
  branch [(0, leaf 8735), (128, leaf 8736), (129, leaf 8725)],
  branch [(0, leaf 8737), (1, leaf 8738)],
  branch [(0, leaf 8739), (1, leaf 8740)],
  branch [(0, leaf 8741), (1, leaf 8738)],
  branch [(0, leaf 8742), (1, leaf 8743)],
  branch [(0, leaf 8744), (1, leaf 8743)],
  branch [(0, leaf 8745), (1, leaf 8743)],
  branch [(0, leaf 8746), (1, leaf 8747)],
  branch [(0, leaf 8748), (1, leaf 8749)],
  branch [(0, leaf 8745), (1, leaf 8743)],
  branch [(0, leaf 8746), (1, leaf 8747)],
  branch [(0, leaf 8750), (1, leaf 8743)],
  branch [(0, leaf 8744), (1, leaf 8743)],
  branch [(0, leaf 8703), (1, leaf 8704)],
  branch [(0, leaf 8716), (1, leaf 8706)],
  branch [(0, leaf 8705), (1, leaf 8706)],
  branch [(0, leaf 8717), (1, leaf 8706)],
  branch [(0, leaf 8708), (1, leaf 8706)],
  branch [(0, leaf 8751), (1, leaf 8710)],
  branch [(0, leaf 8718), (1, leaf 8704)],
  branch [(0, leaf 8752), (1, leaf 8704)],
  branch [(0, leaf 8719), (1, leaf 8706)],
  branch [(0, leaf 8724), (1, leaf 8753)],
  branch [(0, leaf 8734), (1, leaf 8753)],
  branch [(0, leaf 8724), (1, leaf 8753)],
  branch [(0, leaf 8754), (1, leaf 8755)],
  branch [(0, leaf 8741), (1, leaf 8738)],
  branch [(0, leaf 8717), (1, leaf 8706)],
  branch [(0, leaf 8719), (1, leaf 8710)],
  branch [(0, leaf 8718), (1, leaf 8704)],
  branch [(0, leaf 8719), (1, leaf 8706)],
  branch [(0, leaf 8756), (1, leaf 8704), (2, leaf 8721)],
  branch [(0, leaf 8734), (1, leaf 8757)],
  branch [(0, leaf 8758), (1, leaf 8759)],
  branch [(0, leaf 8760), (1, leaf 8759)],
  branch [(0, leaf 8758), (1, leaf 8759)],
  branch [(0, leaf 8761), (1, leaf 8759)],
  branch [(0, leaf 8762), (1, leaf 8759)],
  branch [(0, leaf 8762), (1, leaf 8759)],
  branch [(0, leaf 8763), (1, leaf 8764)],
  branch [(0, leaf 8765), (1, leaf 8759)],
  branch [(0, leaf 8758), (1, leaf 8759)],
  branch [(0, leaf 8761), (1, leaf 8759)],
  branch [(0, leaf 8762), (1, leaf 8759)],
  branch [(0, leaf 8766), (128, leaf 8767)],
  branch [(0, leaf 8758), (1, leaf 8768)],
  branch [(0, leaf 8761), (1, leaf 8768)],
  branch [(0, leaf 8762), (1, leaf 8768)],
  branch [(0, leaf 8765), (1, leaf 8768)],
  branch [(0, leaf 8758), (1, leaf 8768)],
  branch [(0, leaf 8769), (1, leaf 8770)],
  branch [(0, leaf 8771), (1, leaf 8770)],
  branch [(0, leaf 8772), (1, leaf 8773)],
  branch [(0, leaf 8774), (1, leaf 8775)],
  branch [(0, leaf 8769), (1, leaf 8770)],
  branch [(0, leaf 8689), (1, leaf 8776)],
  branch [(0, leaf 8777), (1, leaf 8725)],
  branch [(0, leaf 8778), (1, leaf 8725)],
  branch [(0, leaf 8731), (1, leaf 8725)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 4736) (leaf 0))

private theorem checked4736_4740 (i : Nat) (hl : 4736 ≤ i) (hh : i < 4740) :
    checkRoot i = true :=
  checkBlock_sound (start := 4736) (count := 4) rfl i hl hh
private theorem checked4740_4744 (i : Nat) (hl : 4740 ≤ i) (hh : i < 4744) :
    checkRoot i = true :=
  checkBlock_sound (start := 4740) (count := 4) rfl i hl hh
private theorem checked4736_4744 (i : Nat) (hl : 4736 ≤ i) (hh : i < 4744) :
    checkRoot i = true :=
  replay_split checked4736_4740 checked4740_4744 i hl hh
private theorem checked4744_4748 (i : Nat) (hl : 4744 ≤ i) (hh : i < 4748) :
    checkRoot i = true :=
  checkBlock_sound (start := 4744) (count := 4) rfl i hl hh
private theorem checked4748_4752 (i : Nat) (hl : 4748 ≤ i) (hh : i < 4752) :
    checkRoot i = true :=
  checkBlock_sound (start := 4748) (count := 4) rfl i hl hh
private theorem checked4744_4752 (i : Nat) (hl : 4744 ≤ i) (hh : i < 4752) :
    checkRoot i = true :=
  replay_split checked4744_4748 checked4748_4752 i hl hh
private theorem checked4736_4752 (i : Nat) (hl : 4736 ≤ i) (hh : i < 4752) :
    checkRoot i = true :=
  replay_split checked4736_4744 checked4744_4752 i hl hh
private theorem checked4752_4756 (i : Nat) (hl : 4752 ≤ i) (hh : i < 4756) :
    checkRoot i = true :=
  checkBlock_sound (start := 4752) (count := 4) rfl i hl hh
private theorem checked4756_4760 (i : Nat) (hl : 4756 ≤ i) (hh : i < 4760) :
    checkRoot i = true :=
  checkBlock_sound (start := 4756) (count := 4) rfl i hl hh
private theorem checked4752_4760 (i : Nat) (hl : 4752 ≤ i) (hh : i < 4760) :
    checkRoot i = true :=
  replay_split checked4752_4756 checked4756_4760 i hl hh
private theorem checked4760_4764 (i : Nat) (hl : 4760 ≤ i) (hh : i < 4764) :
    checkRoot i = true :=
  checkBlock_sound (start := 4760) (count := 4) rfl i hl hh
private theorem checked4764_4768 (i : Nat) (hl : 4764 ≤ i) (hh : i < 4768) :
    checkRoot i = true :=
  checkBlock_sound (start := 4764) (count := 4) rfl i hl hh
private theorem checked4760_4768 (i : Nat) (hl : 4760 ≤ i) (hh : i < 4768) :
    checkRoot i = true :=
  replay_split checked4760_4764 checked4764_4768 i hl hh
private theorem checked4752_4768 (i : Nat) (hl : 4752 ≤ i) (hh : i < 4768) :
    checkRoot i = true :=
  replay_split checked4752_4760 checked4760_4768 i hl hh
private theorem checked4736_4768 (i : Nat) (hl : 4736 ≤ i) (hh : i < 4768) :
    checkRoot i = true :=
  replay_split checked4736_4752 checked4752_4768 i hl hh
private theorem checked4768_4772 (i : Nat) (hl : 4768 ≤ i) (hh : i < 4772) :
    checkRoot i = true :=
  checkBlock_sound (start := 4768) (count := 4) rfl i hl hh
private theorem checked4772_4776 (i : Nat) (hl : 4772 ≤ i) (hh : i < 4776) :
    checkRoot i = true :=
  checkBlock_sound (start := 4772) (count := 4) rfl i hl hh
private theorem checked4768_4776 (i : Nat) (hl : 4768 ≤ i) (hh : i < 4776) :
    checkRoot i = true :=
  replay_split checked4768_4772 checked4772_4776 i hl hh
private theorem checked4776_4780 (i : Nat) (hl : 4776 ≤ i) (hh : i < 4780) :
    checkRoot i = true :=
  checkBlock_sound (start := 4776) (count := 4) rfl i hl hh
private theorem checked4780_4784 (i : Nat) (hl : 4780 ≤ i) (hh : i < 4784) :
    checkRoot i = true :=
  checkBlock_sound (start := 4780) (count := 4) rfl i hl hh
private theorem checked4776_4784 (i : Nat) (hl : 4776 ≤ i) (hh : i < 4784) :
    checkRoot i = true :=
  replay_split checked4776_4780 checked4780_4784 i hl hh
private theorem checked4768_4784 (i : Nat) (hl : 4768 ≤ i) (hh : i < 4784) :
    checkRoot i = true :=
  replay_split checked4768_4776 checked4776_4784 i hl hh
private theorem checked4784_4788 (i : Nat) (hl : 4784 ≤ i) (hh : i < 4788) :
    checkRoot i = true :=
  checkBlock_sound (start := 4784) (count := 4) rfl i hl hh
private theorem checked4788_4792 (i : Nat) (hl : 4788 ≤ i) (hh : i < 4792) :
    checkRoot i = true :=
  checkBlock_sound (start := 4788) (count := 4) rfl i hl hh
private theorem checked4784_4792 (i : Nat) (hl : 4784 ≤ i) (hh : i < 4792) :
    checkRoot i = true :=
  replay_split checked4784_4788 checked4788_4792 i hl hh
private theorem checked4792_4796 (i : Nat) (hl : 4792 ≤ i) (hh : i < 4796) :
    checkRoot i = true :=
  checkBlock_sound (start := 4792) (count := 4) rfl i hl hh
private theorem checked4796_4800 (i : Nat) (hl : 4796 ≤ i) (hh : i < 4800) :
    checkRoot i = true :=
  checkBlock_sound (start := 4796) (count := 4) rfl i hl hh
private theorem checked4792_4800 (i : Nat) (hl : 4792 ≤ i) (hh : i < 4800) :
    checkRoot i = true :=
  replay_split checked4792_4796 checked4796_4800 i hl hh
private theorem checked4784_4800 (i : Nat) (hl : 4784 ≤ i) (hh : i < 4800) :
    checkRoot i = true :=
  replay_split checked4784_4792 checked4792_4800 i hl hh
private theorem checked4768_4800 (i : Nat) (hl : 4768 ≤ i) (hh : i < 4800) :
    checkRoot i = true :=
  replay_split checked4768_4784 checked4784_4800 i hl hh
private theorem checked4736_4800 (i : Nat) (hl : 4736 ≤ i) (hh : i < 4800) :
    checkRoot i = true :=
  replay_split checked4736_4768 checked4768_4800 i hl hh
private theorem checked4800_4804 (i : Nat) (hl : 4800 ≤ i) (hh : i < 4804) :
    checkRoot i = true :=
  checkBlock_sound (start := 4800) (count := 4) rfl i hl hh
private theorem checked4804_4808 (i : Nat) (hl : 4804 ≤ i) (hh : i < 4808) :
    checkRoot i = true :=
  checkBlock_sound (start := 4804) (count := 4) rfl i hl hh
private theorem checked4800_4808 (i : Nat) (hl : 4800 ≤ i) (hh : i < 4808) :
    checkRoot i = true :=
  replay_split checked4800_4804 checked4804_4808 i hl hh
private theorem checked4808_4812 (i : Nat) (hl : 4808 ≤ i) (hh : i < 4812) :
    checkRoot i = true :=
  checkBlock_sound (start := 4808) (count := 4) rfl i hl hh
private theorem checked4812_4816 (i : Nat) (hl : 4812 ≤ i) (hh : i < 4816) :
    checkRoot i = true :=
  checkBlock_sound (start := 4812) (count := 4) rfl i hl hh
private theorem checked4808_4816 (i : Nat) (hl : 4808 ≤ i) (hh : i < 4816) :
    checkRoot i = true :=
  replay_split checked4808_4812 checked4812_4816 i hl hh
private theorem checked4800_4816 (i : Nat) (hl : 4800 ≤ i) (hh : i < 4816) :
    checkRoot i = true :=
  replay_split checked4800_4808 checked4808_4816 i hl hh
private theorem checked4816_4820 (i : Nat) (hl : 4816 ≤ i) (hh : i < 4820) :
    checkRoot i = true :=
  checkBlock_sound (start := 4816) (count := 4) rfl i hl hh
private theorem checked4820_4824 (i : Nat) (hl : 4820 ≤ i) (hh : i < 4824) :
    checkRoot i = true :=
  checkBlock_sound (start := 4820) (count := 4) rfl i hl hh
private theorem checked4816_4824 (i : Nat) (hl : 4816 ≤ i) (hh : i < 4824) :
    checkRoot i = true :=
  replay_split checked4816_4820 checked4820_4824 i hl hh
private theorem checked4824_4828 (i : Nat) (hl : 4824 ≤ i) (hh : i < 4828) :
    checkRoot i = true :=
  checkBlock_sound (start := 4824) (count := 4) rfl i hl hh
private theorem checked4828_4832 (i : Nat) (hl : 4828 ≤ i) (hh : i < 4832) :
    checkRoot i = true :=
  checkBlock_sound (start := 4828) (count := 4) rfl i hl hh
private theorem checked4824_4832 (i : Nat) (hl : 4824 ≤ i) (hh : i < 4832) :
    checkRoot i = true :=
  replay_split checked4824_4828 checked4828_4832 i hl hh
private theorem checked4816_4832 (i : Nat) (hl : 4816 ≤ i) (hh : i < 4832) :
    checkRoot i = true :=
  replay_split checked4816_4824 checked4824_4832 i hl hh
private theorem checked4800_4832 (i : Nat) (hl : 4800 ≤ i) (hh : i < 4832) :
    checkRoot i = true :=
  replay_split checked4800_4816 checked4816_4832 i hl hh
private theorem checked4832_4836 (i : Nat) (hl : 4832 ≤ i) (hh : i < 4836) :
    checkRoot i = true :=
  checkBlock_sound (start := 4832) (count := 4) rfl i hl hh
private theorem checked4836_4840 (i : Nat) (hl : 4836 ≤ i) (hh : i < 4840) :
    checkRoot i = true :=
  checkBlock_sound (start := 4836) (count := 4) rfl i hl hh
private theorem checked4832_4840 (i : Nat) (hl : 4832 ≤ i) (hh : i < 4840) :
    checkRoot i = true :=
  replay_split checked4832_4836 checked4836_4840 i hl hh
private theorem checked4840_4844 (i : Nat) (hl : 4840 ≤ i) (hh : i < 4844) :
    checkRoot i = true :=
  checkBlock_sound (start := 4840) (count := 4) rfl i hl hh
private theorem checked4844_4848 (i : Nat) (hl : 4844 ≤ i) (hh : i < 4848) :
    checkRoot i = true :=
  checkBlock_sound (start := 4844) (count := 4) rfl i hl hh
private theorem checked4840_4848 (i : Nat) (hl : 4840 ≤ i) (hh : i < 4848) :
    checkRoot i = true :=
  replay_split checked4840_4844 checked4844_4848 i hl hh
private theorem checked4832_4848 (i : Nat) (hl : 4832 ≤ i) (hh : i < 4848) :
    checkRoot i = true :=
  replay_split checked4832_4840 checked4840_4848 i hl hh
private theorem checked4848_4852 (i : Nat) (hl : 4848 ≤ i) (hh : i < 4852) :
    checkRoot i = true :=
  checkBlock_sound (start := 4848) (count := 4) rfl i hl hh
private theorem checked4852_4856 (i : Nat) (hl : 4852 ≤ i) (hh : i < 4856) :
    checkRoot i = true :=
  checkBlock_sound (start := 4852) (count := 4) rfl i hl hh
private theorem checked4848_4856 (i : Nat) (hl : 4848 ≤ i) (hh : i < 4856) :
    checkRoot i = true :=
  replay_split checked4848_4852 checked4852_4856 i hl hh
private theorem checked4856_4860 (i : Nat) (hl : 4856 ≤ i) (hh : i < 4860) :
    checkRoot i = true :=
  checkBlock_sound (start := 4856) (count := 4) rfl i hl hh
private theorem checked4860_4864 (i : Nat) (hl : 4860 ≤ i) (hh : i < 4864) :
    checkRoot i = true :=
  checkBlock_sound (start := 4860) (count := 4) rfl i hl hh
private theorem checked4856_4864 (i : Nat) (hl : 4856 ≤ i) (hh : i < 4864) :
    checkRoot i = true :=
  replay_split checked4856_4860 checked4860_4864 i hl hh
private theorem checked4848_4864 (i : Nat) (hl : 4848 ≤ i) (hh : i < 4864) :
    checkRoot i = true :=
  replay_split checked4848_4856 checked4856_4864 i hl hh
private theorem checked4832_4864 (i : Nat) (hl : 4832 ≤ i) (hh : i < 4864) :
    checkRoot i = true :=
  replay_split checked4832_4848 checked4848_4864 i hl hh
private theorem checked4800_4864 (i : Nat) (hl : 4800 ≤ i) (hh : i < 4864) :
    checkRoot i = true :=
  replay_split checked4800_4832 checked4832_4864 i hl hh
private theorem checked4736_4864 (i : Nat) (hl : 4736 ≤ i) (hh : i < 4864) :
    checkRoot i = true :=
  replay_split checked4736_4800 checked4800_4864 i hl hh

theorem covered (i : Nat) (hl : 4736 ≤ i)
    (hh : i < 4864) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked4736_4864 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots4736
