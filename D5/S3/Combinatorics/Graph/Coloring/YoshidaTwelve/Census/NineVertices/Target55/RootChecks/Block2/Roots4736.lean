/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block2/Roots4736
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block2/Roots4736.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots4736

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 4983), (1, leaf 4984)],
  branch [(0, leaf 4983), (1, leaf 4984)],
  branch [(0, leaf 4985), (1, leaf 4986)],
  branch [(0, leaf 4989), (1, leaf 4978)],
  branch [(0, leaf 4988), (1, leaf 4978)],
  branch [(0, leaf 4979), (1, leaf 4980)],
  branch [(0, leaf 4981), (1, leaf 4982)],
  branch [(0, leaf 4983), (1, leaf 4984)],
  branch [(0, leaf 4990), (128, leaf 4991)],
  branch [(0, leaf 4992), (1, leaf 4993)],
  branch [(0, leaf 4994), (1, leaf 4995)],
  branch [(0, leaf 4996), (1, leaf 4997)],
  branch [(0, leaf 4998), (1, leaf 4993)],
  branch [(0, leaf 4994), (1, leaf 4995)],
  branch [(0, leaf 4996), (1, leaf 4997)],
  branch [(0, leaf 4992), (1, leaf 4993)],
  branch [(0, leaf 4994), (1, leaf 4995)],
  branch [(0, leaf 4989), (1, leaf 4993)],
  branch [(0, leaf 4998), (1, leaf 4993)],
  branch [(0, leaf 4994), (1, leaf 4995)],
  branch [(0, leaf 4996), (1, leaf 4997)],
  branch [(0, leaf 4999), (128, leaf 5000)],
  branch [(0, leaf 5001), (1, leaf 5002), (3, leaf 5003), (7, leaf 5004), (15, leaf 4949)],
  branch [(0, leaf 5005), (1, leaf 4944)],
  branch [(0, leaf 5001), (1, leaf 5002), (3, leaf 5003), (7, leaf 5006), (15, leaf 4949)],
  branch [(0, leaf 5007), (1, leaf 4964)],
  branch [(0, leaf 5008), (1, leaf 4993)],
  branch [(0, leaf 4989), (1, leaf 4993)],
  branch [(0, leaf 5008), (1, leaf 4993)],
  branch [(0, leaf 5009), (1, leaf 4966), (3, leaf 4968), (4, leaf 5010), (7, leaf 5006), (15, leaf 4949)],
  branch [(0, leaf 4950), (1, leaf 4951)],
  branch [(0, leaf 5007), (1, leaf 4964)],
  branch [(0, leaf 4981), (1, leaf 5011)],
  branch [(0, leaf 4989), (1, leaf 5012)],
  branch [(0, leaf 4989), (1, leaf 4993)],
  branch [(0, leaf 5013), (1, leaf 5014)],
  branch [(0, leaf 5015), (1, leaf 5016)],
  branch [(0, leaf 5013), (1, leaf 5014)],
  branch [(0, leaf 5017), (1, leaf 5018)],
  branch [(0, leaf 5019), (1, leaf 5020)],
  branch [(0, leaf 5013), (1, leaf 5014)],
  branch [(0, leaf 5021), (1, leaf 5022)],
  branch [(0, leaf 5019), (1, leaf 5020)],
  branch [(0, leaf 5013), (1, leaf 5014)],
  branch [(0, leaf 5023), (1, leaf 5016)],
  branch [(0, leaf 5024), (1, leaf 5016)],
  branch [(0, leaf 5019), (1, leaf 5020)],
  branch [(0, leaf 5013), (1, leaf 5014)],
  branch [(0, leaf 5017), (1, leaf 5018)],
  branch [(0, leaf 5013), (1, leaf 5014)],
  branch [(0, leaf 5025), (1, leaf 5016)],
  branch [(0, leaf 5024), (1, leaf 5016)],
  branch [(0, leaf 5013), (1, leaf 5014)],
  branch [(0, leaf 5026), (128, leaf 5027)],
  branch [(0, leaf 5028), (1, leaf 5029)],
  branch [(0, leaf 5030), (1, leaf 5029)],
  branch [(0, leaf 5030), (1, leaf 5029)],
  branch [(0, leaf 5031), (1, leaf 5032)],
  branch [(0, leaf 5033), (1, leaf 5029)],
  branch [(0, leaf 5034), (1, leaf 5029)],
  branch [(0, leaf 5035), (1, leaf 5036)],
  branch [(0, leaf 5028), (1, leaf 5029)],
  branch [(0, leaf 5034), (1, leaf 5029)],
  branch [(0, leaf 5030), (1, leaf 5029)],
  branch [(0, leaf 5030), (1, leaf 5029)],
  branch [(0, leaf 5037), (1, leaf 5029)],
  branch [(0, leaf 5033), (1, leaf 5029)],
  branch [(0, leaf 5034), (1, leaf 5029)],
  branch [(0, leaf 5035), (1, leaf 5036)],
  branch [(0, leaf 5038), (128, leaf 5039)],
  branch [(0, leaf 5040), (1, leaf 5041)],
  branch [(0, leaf 5042), (1, leaf 5043)],
  branch [(0, leaf 5037), (1, leaf 5041)],
  branch [(0, leaf 5044), (1, leaf 5045)],
  branch [(0, leaf 5046), (1, leaf 5045)],
  branch [(0, leaf 5047), (1, leaf 5045)],
  branch [(0, leaf 5048), (1, leaf 5049)],
  branch [(0, leaf 5050), (1, leaf 5051)],
  branch [(0, leaf 5047), (1, leaf 5045)],
  branch [(0, leaf 5048), (1, leaf 5049)],
  branch [(0, leaf 5052), (1, leaf 5045)],
  branch [(0, leaf 5046), (1, leaf 5045)],
  branch [(0, leaf 5053), (1, leaf 5054)],
  branch [(0, leaf 5023), (1, leaf 5055)],
  branch [(0, leaf 5015), (1, leaf 5055)],
  branch [(0, leaf 5024), (1, leaf 5055)],
  branch [(0, leaf 5017), (1, leaf 5056)],
  branch [(0, leaf 5019), (1, leaf 5057)],
  branch [(0, leaf 5053), (1, leaf 5054)],
  branch [(0, leaf 5053), (1, leaf 5054)],
  branch [(0, leaf 5025), (1, leaf 5055)],
  branch [(0, leaf 5058), (1, leaf 5029)],
  branch [(0, leaf 5037), (1, leaf 5029)],
  branch [(0, leaf 5058), (1, leaf 5029)],
  branch [(0, leaf 5042), (1, leaf 5043)],
  branch [(0, leaf 5037), (1, leaf 5041)],
  branch [(0, leaf 5024), (1, leaf 5055)],
  branch [(0, leaf 5019), (1, leaf 5057)],
  branch [(0, leaf 5059), (1, leaf 5054)],
  branch [(0, leaf 5025), (1, leaf 5055)],
  branch [(0, leaf 5059), (1, leaf 5054)],
  branch [(0, leaf 5037), (1, leaf 5029)],
  branch [(0, leaf 5060), (1, leaf 5061)],
  branch [(0, leaf 5062), (1, leaf 5061)],
  branch [(0, leaf 5060), (1, leaf 5061)],
  branch [(0, leaf 5063), (1, leaf 5061)],
  branch [(0, leaf 5064), (1, leaf 5061)],
  branch [(0, leaf 5064), (1, leaf 5061)],
  branch [(0, leaf 5065), (1, leaf 5066)],
  branch [(0, leaf 5067), (1, leaf 5061)],
  branch [(0, leaf 5060), (1, leaf 5061)],
  branch [(0, leaf 5063), (1, leaf 5061)],
  branch [(0, leaf 5064), (1, leaf 5061)],
  branch [(0, leaf 5068), (128, leaf 5069)],
  branch [(0, leaf 5060), (1, leaf 5061)],
  branch [(0, leaf 5070), (1, leaf 5061)],
  branch [(0, leaf 5071), (1, leaf 5061)],
  branch [(0, leaf 5067), (1, leaf 5061)],
  branch [(0, leaf 5060), (1, leaf 5061)],
  branch [(0, leaf 5072), (1, leaf 5073)],
  branch [(0, leaf 5074), (1, leaf 5073)],
  branch [(0, leaf 5075), (1, leaf 5076)],
  branch [(0, leaf 5077), (1, leaf 5078)],
  branch [(0, leaf 5072), (1, leaf 5073)],
  branch [(0, leaf 5079), (1, leaf 5073)],
  branch [(0, leaf 5080), (1, leaf 5081)],
  branch [(0, leaf 5082), (1, leaf 5081)],
  branch [(0, leaf 5083), (1, leaf 5081)]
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

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots4736
