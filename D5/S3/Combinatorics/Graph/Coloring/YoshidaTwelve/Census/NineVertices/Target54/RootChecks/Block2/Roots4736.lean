/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block2/Roots4736
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block2/Roots4736.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots4736

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 5868), (1, leaf 5869)],
  branch [(0, leaf 5868), (1, leaf 5870)],
  branch [(0, leaf 5871), (1, leaf 5872)],
  branch [(0, leaf 5880), (1, leaf 5878)],
  branch [(0, leaf 5877), (1, leaf 5878)],
  branch [(0, leaf 5863), (1, leaf 5864)],
  branch [(0, leaf 5865), (1, leaf 5866)],
  branch [(0, leaf 5868), (1, leaf 5879)],
  branch [(0, leaf 5881), (128, leaf 5882)],
  branch [(0, leaf 5883), (1, leaf 5884)],
  branch [(0, leaf 5885), (1, leaf 5886)],
  branch [(0, leaf 5887), (1, leaf 5888)],
  branch [(0, leaf 5889), (1, leaf 5890)],
  branch [(0, leaf 5885), (1, leaf 5886)],
  branch [(0, leaf 5891), (1, leaf 5888)],
  branch [(0, leaf 5883), (1, leaf 5884)],
  branch [(0, leaf 5885), (1, leaf 5886)],
  branch [(0, leaf 5892), (1, leaf 5893)],
  branch [(0, leaf 5889), (1, leaf 5890)],
  branch [(0, leaf 5885), (1, leaf 5886)],
  branch [(0, leaf 5891), (1, leaf 5888)],
  branch [(0, leaf 5894), (128, leaf 5895)],
  branch [(0, leaf 5896), (1, leaf 5897), (3, leaf 5898), (7, leaf 5899), (15, leaf 5900)],
  branch [(0, leaf 5901), (1, leaf 5902)],
  branch [(0, leaf 5896), (1, leaf 5903), (3, leaf 5904), (7, leaf 5905), (15, leaf 5900)],
  branch [(0, leaf 5906), (1, leaf 5907)],
  branch [(0, leaf 5908), (1, leaf 5909)],
  branch [(0, leaf 5910), (1, leaf 5911)],
  branch [(0, leaf 5908), (1, leaf 5909)],
  branch [(0, leaf 5896), (1, leaf 5903), (3, leaf 5904), (7, leaf 5905), (15, leaf 5900)],
  branch [(0, leaf 5912), (1, leaf 5913)],
  branch [(0, leaf 5906), (1, leaf 5907)],
  branch [(0, leaf 5914), (1, leaf 5915)],
  branch [(0, leaf 5916), (1, leaf 5917)],
  branch [(0, leaf 5918), (1, leaf 5911)],
  branch [(0, leaf 5919), (1, leaf 5920)],
  branch [(0, leaf 5921), (1, leaf 5922)],
  branch [(0, leaf 5923), (1, leaf 5924)],
  branch [(0, leaf 5925), (1, leaf 5926)],
  branch [(0, leaf 5927), (1, leaf 5928)],
  branch [(0, leaf 5929), (1, leaf 5930)],
  branch [(0, leaf 5931), (1, leaf 5932)],
  branch [(0, leaf 5927), (1, leaf 5928)],
  branch [(0, leaf 5929), (1, leaf 5933)],
  branch [(0, leaf 5934), (1, leaf 5935)],
  branch [(0, leaf 5936), (1, leaf 5937)],
  branch [(0, leaf 5927), (1, leaf 5938)],
  branch [(0, leaf 5923), (1, leaf 5924)],
  branch [(0, leaf 5925), (1, leaf 5926)],
  branch [(0, leaf 5929), (1, leaf 5930)],
  branch [(0, leaf 5939), (1, leaf 5935)],
  branch [(0, leaf 5936), (1, leaf 5937)],
  branch [(0, leaf 5923), (1, leaf 5924)],
  branch [(0, leaf 5940), (128, leaf 5941)],
  branch [(0, leaf 5942), (1, leaf 5943)],
  branch [(0, leaf 5944), (1, leaf 5945)],
  branch [(0, leaf 5946), (1, leaf 5945)],
  branch [(0, leaf 5947), (1, leaf 5948)],
  branch [(0, leaf 5949), (1, leaf 5950)],
  branch [(0, leaf 5951), (1, leaf 5952)],
  branch [(0, leaf 5953), (1, leaf 5954)],
  branch [(0, leaf 5942), (1, leaf 5943)],
  branch [(0, leaf 5951), (1, leaf 5952)],
  branch [(0, leaf 5944), (1, leaf 5945)],
  branch [(0, leaf 5946), (1, leaf 5945)],
  branch [(0, leaf 5955), (1, leaf 5950)],
  branch [(0, leaf 5949), (1, leaf 5950)],
  branch [(0, leaf 5951), (1, leaf 5952)],
  branch [(0, leaf 5953), (1, leaf 5954)],
  branch [(0, leaf 5956), (128, leaf 5957)],
  branch [(0, leaf 5958), (1, leaf 5959)],
  branch [(0, leaf 5960), (1, leaf 5961)],
  branch [(0, leaf 5962), (1, leaf 5959)],
  branch [(0, leaf 5963), (1, leaf 5964)],
  branch [(0, leaf 5965), (1, leaf 5964)],
  branch [(0, leaf 5966), (1, leaf 5964)],
  branch [(0, leaf 5967), (1, leaf 5968)],
  branch [(0, leaf 5969), (1, leaf 5970)],
  branch [(0, leaf 5966), (1, leaf 5964)],
  branch [(0, leaf 5967), (1, leaf 5968)],
  branch [(0, leaf 5962), (1, leaf 5964)],
  branch [(0, leaf 5965), (1, leaf 5964)],
  branch [(0, leaf 5971), (1, leaf 5972)],
  branch [(0, leaf 5973), (1, leaf 5974)],
  branch [(0, leaf 5975), (1, leaf 5974)],
  branch [(0, leaf 5976), (1, leaf 5974)],
  branch [(0, leaf 5977), (1, leaf 5978)],
  branch [(0, leaf 5979), (1, leaf 5980)],
  branch [(0, leaf 5971), (1, leaf 5972)],
  branch [(0, leaf 5971), (1, leaf 5972)],
  branch [(0, leaf 5981), (1, leaf 5974)],
  branch [(0, leaf 5982), (1, leaf 5983)],
  branch [(0, leaf 5962), (1, leaf 5983)],
  branch [(0, leaf 5982), (1, leaf 5983)],
  branch [(0, leaf 5960), (1, leaf 5961)],
  branch [(0, leaf 5962), (1, leaf 5984)],
  branch [(0, leaf 5976), (1, leaf 5985)],
  branch [(0, leaf 5979), (1, leaf 5980)],
  branch [(0, leaf 5971), (1, leaf 5972)],
  branch [(0, leaf 5981), (1, leaf 5985)],
  branch [(0, leaf 5971), (1, leaf 5972)],
  branch [(0, leaf 5962), (1, leaf 5983)],
  branch [(0, leaf 5986), (1, leaf 5987), (2, leaf 5988)],
  branch [(0, leaf 5989), (1, leaf 5990)],
  branch [(0, leaf 5991), (1, leaf 5987)],
  branch [(0, leaf 5992), (1, leaf 5993)],
  branch [(0, leaf 5994), (1, leaf 5995)],
  branch [(0, leaf 5996), (1, leaf 5995)],
  branch [(0, leaf 5997), (1, leaf 5998)],
  branch [(0, leaf 5999), (1, leaf 5990)],
  branch [(0, leaf 5991), (1, leaf 5987)],
  branch [(0, leaf 6000), (1, leaf 6001)],
  branch [(0, leaf 5996), (1, leaf 5995)],
  branch [(0, leaf 6002), (128, leaf 6003)],
  branch [(0, leaf 6004), (1, leaf 6005)],
  branch [(0, leaf 6006), (1, leaf 6005)],
  branch [(0, leaf 6007), (1, leaf 6005)],
  branch [(0, leaf 6008), (1, leaf 6005)],
  branch [(0, leaf 6004), (1, leaf 6005)],
  branch [(0, leaf 6009), (1, leaf 6010)],
  branch [(0, leaf 6011), (1, leaf 6012)],
  branch [(0, leaf 6013), (1, leaf 6014)],
  branch [(0, leaf 6015), (1, leaf 6016)],
  branch [(0, leaf 6009), (1, leaf 6010)],
  branch [(0, leaf 6017), (1, leaf 6018)],
  branch [(0, leaf 6019), (1, leaf 6020)],
  branch [(0, leaf 6021), (1, leaf 6020)],
  branch [(0, leaf 6022), (1, leaf 6020)]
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

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 4736 ≤ i)
    (hh : i < 4864) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked4736_4864 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots4736
