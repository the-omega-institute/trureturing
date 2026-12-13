/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block2/Roots5760
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block2/Roots5760.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots5760

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 6798), (1, leaf 6799)],
  branch [(0, leaf 6800), (1, leaf 6801)],
  branch [(0, leaf 6802), (1, leaf 6803)],
  branch [(0, leaf 6804), (1, leaf 6805)],
  branch [(0, leaf 6806), (1, leaf 6807)],
  branch [(0, leaf 6808), (1, leaf 6781)],
  branch [(0, leaf 6809), (1, leaf 6810)],
  branch [(0, leaf 6796), (1, leaf 6797)],
  branch [(0, leaf 6804), (1, leaf 6811)],
  branch [(0, leaf 6812), (1, leaf 6813)],
  branch [(0, leaf 6814), (1, leaf 6815)],
  branch [(0, leaf 6786), (1, leaf 6787)],
  branch [(0, leaf 6788), (1, leaf 6789)],
  branch [(0, leaf 6790), (1, leaf 6791)],
  branch [(0, leaf 6792), (1, leaf 6793)],
  branch [(0, leaf 6794), (1, leaf 6795)],
  branch [(0, leaf 6788), (1, leaf 6789)],
  branch [(0, leaf 6796), (1, leaf 6797)],
  branch [(0, leaf 6816), (1, leaf 6815)],
  branch [(0, leaf 6788), (1, leaf 6789)],
  branch [(0, leaf 6817), (128, leaf 6818)],
  branch [(0, leaf 6819), (1, leaf 6820)],
  branch [(0, leaf 6821), (1, leaf 6822)],
  branch [(0, leaf 6823), (1, leaf 6824)],
  branch [(0, leaf 6825), (1, leaf 6826)],
  branch [(0, leaf 6827), (1, leaf 6828)],
  branch [(0, leaf 6829), (1, leaf 6830)],
  branch [(0, leaf 6831), (1, leaf 6832)],
  branch [(0, leaf 6833), (1, leaf 6834)],
  branch [(0, leaf 6827), (1, leaf 6828)],
  branch [(0, leaf 6829), (1, leaf 6830)],
  branch [(0, leaf 6819), (1, leaf 6820)],
  branch [(0, leaf 6835), (1, leaf 6834)],
  branch [(0, leaf 6836), (1, leaf 6834)],
  branch [(0, leaf 6823), (1, leaf 6837)],
  branch [(0, leaf 6838), (1, leaf 6839)],
  branch [(0, leaf 6825), (1, leaf 6826)],
  branch [(0, leaf 6827), (1, leaf 6828)],
  branch [(0, leaf 6829), (1, leaf 6830)],
  branch [(0, leaf 6831), (1, leaf 6832)],
  branch [(0, leaf 6833), (1, leaf 6834)],
  branch [(0, leaf 6825), (1, leaf 6826)],
  branch [(0, leaf 6827), (1, leaf 6828)],
  branch [(0, leaf 6829), (1, leaf 6830)],
  branch [(0, leaf 6833), (1, leaf 6834)],
  branch [(0, leaf 6840), (1, leaf 6777)],
  branch [(0, leaf 6838), (1, leaf 6839)],
  branch [(0, leaf 6841), (1, leaf 6842)],
  branch [(0, leaf 6843), (1, leaf 6844)],
  branch [(0, leaf 6845), (1, leaf 6846)],
  branch [(0, leaf 6847), (1, leaf 6846)],
  branch [(0, leaf 6848), (1, leaf 6849)],
  branch [(0, leaf 6850), (1, leaf 6851)],
  branch [(0, leaf 6852), (1, leaf 6853)],
  branch [(0, leaf 6854), (1, leaf 6855)],
  branch [(0, leaf 6843), (1, leaf 6856)],
  branch [(0, leaf 6857), (1, leaf 6858)],
  branch [(0, leaf 6847), (1, leaf 6846)],
  branch [(0, leaf 6847), (1, leaf 6846)],
  branch [(0, leaf 6847), (1, leaf 6846)],
  branch [(0, leaf 6782), (1, leaf 6846)],
  branch [(0, leaf 6859), (1, leaf 6851)],
  branch [(0, leaf 6847), (1, leaf 6846)],
  branch [(0, leaf 6860), (1, leaf 6861)],
  branch [(0, leaf 6862), (1, leaf 6863)],
  branch [(0, leaf 6860), (1, leaf 6861)],
  branch [(0, leaf 6864), (1, leaf 6863)],
  branch [(0, leaf 6865), (1, leaf 6866)],
  branch [(0, leaf 6867), (1, leaf 6868)],
  branch [(0, leaf 6869), (1, leaf 6866)],
  branch [(0, leaf 6870), (1, leaf 6851)],
  branch [(0, leaf 6871), (1, leaf 6872)],
  branch [(0, leaf 6827), (1, leaf 6873)],
  branch [(0, leaf 6860), (1, leaf 6861)],
  branch [(0, leaf 6864), (1, leaf 6863)],
  branch [(0, leaf 6874), (1, leaf 6866)],
  branch [(0, leaf 6871), (1, leaf 6872)],
  branch [(0, leaf 6875), (1, leaf 6851)],
  branch [(0, leaf 6876), (1, leaf 6877)],
  branch [(0, leaf 6878), (1, leaf 6879)],
  branch [(0, leaf 6880), (1, leaf 6815)],
  branch [(0, leaf 6881), (1, leaf 6882)],
  branch [(0, leaf 6876), (1, leaf 6877)],
  branch [(0, leaf 6883), (1, leaf 6884)],
  branch [(0, leaf 6885), (1, leaf 6886)],
  branch [(0, leaf 6887), (1, leaf 6888)],
  branch [(0, leaf 6887), (1, leaf 6888)],
  branch [(0, leaf 6885), (1, leaf 6886)],
  branch [(0, leaf 6887), (1, leaf 6888)],
  branch [(0, leaf 6878), (1, leaf 6879)],
  branch [(0, leaf 6889), (1, leaf 6815)],
  branch [(0, leaf 6885), (1, leaf 6886)],
  branch [(0, leaf 6890), (1, leaf 6891)],
  branch [(0, leaf 6892), (1, leaf 6893)],
  branch [(0, leaf 6894), (1, leaf 6895)],
  branch [(0, leaf 6896), (1, leaf 6897)],
  branch [(0, leaf 6898), (1, leaf 6899)],
  branch [(0, leaf 6900), (1, leaf 6901)],
  branch [(0, leaf 6896), (1, leaf 6897)],
  branch [(0, leaf 6902), (1, leaf 6903)],
  branch [(0, leaf 6904), (1, leaf 6905)],
  branch [(0, leaf 6906), (1, leaf 6907)],
  branch [(0, leaf 6902), (1, leaf 6903)],
  branch [(0, leaf 6906), (1, leaf 6907)],
  branch [(0, leaf 6902), (1, leaf 6903)],
  branch [(0, leaf 6902), (1, leaf 6903)],
  branch [(0, leaf 6908), (1, leaf 6905)],
  branch [(0, leaf 6904), (1, leaf 6905)],
  branch [(0, leaf 6909), (1, leaf 6910)],
  branch [(0, leaf 6911), (1, leaf 6912)],
  branch [(0, leaf 6913), (1, leaf 6914)],
  branch [(0, leaf 6915), (1, leaf 6916)],
  branch [(0, leaf 6917), (1, leaf 6918)],
  branch [(0, leaf 6915), (1, leaf 6919)],
  branch [(0, leaf 6915), (1, leaf 6916)],
  branch [(0, leaf 6920), (1, leaf 6921)],
  branch [(0, leaf 6922), (1, leaf 6923)],
  branch [(0, leaf 6920), (1, leaf 6921)],
  branch [(0, leaf 6924), (1, leaf 6925)],
  branch [(0, leaf 6920), (1, leaf 6921)],
  branch [(0, leaf 6926), (1, leaf 6927)],
  branch [(0, leaf 6928), (1, leaf 6929)],
  branch [(0, leaf 6930), (1, leaf 6931)],
  branch [(0, leaf 6930), (1, leaf 6931)],
  branch [(0, leaf 6932), (1, leaf 6923)],
  branch [(0, leaf 6786), (1, leaf 6923)],
  branch [(0, leaf 6928), (1, leaf 6929)],
  branch [(0, leaf 6928), (1, leaf 6929)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 5760) (leaf 0))

private theorem checked5760_5764 (i : Nat) (hl : 5760 ≤ i) (hh : i < 5764) :
    checkRoot i = true :=
  checkBlock_sound (start := 5760) (count := 4) rfl i hl hh
private theorem checked5764_5768 (i : Nat) (hl : 5764 ≤ i) (hh : i < 5768) :
    checkRoot i = true :=
  checkBlock_sound (start := 5764) (count := 4) rfl i hl hh
private theorem checked5760_5768 (i : Nat) (hl : 5760 ≤ i) (hh : i < 5768) :
    checkRoot i = true :=
  replay_split checked5760_5764 checked5764_5768 i hl hh
private theorem checked5768_5772 (i : Nat) (hl : 5768 ≤ i) (hh : i < 5772) :
    checkRoot i = true :=
  checkBlock_sound (start := 5768) (count := 4) rfl i hl hh
private theorem checked5772_5776 (i : Nat) (hl : 5772 ≤ i) (hh : i < 5776) :
    checkRoot i = true :=
  checkBlock_sound (start := 5772) (count := 4) rfl i hl hh
private theorem checked5768_5776 (i : Nat) (hl : 5768 ≤ i) (hh : i < 5776) :
    checkRoot i = true :=
  replay_split checked5768_5772 checked5772_5776 i hl hh
private theorem checked5760_5776 (i : Nat) (hl : 5760 ≤ i) (hh : i < 5776) :
    checkRoot i = true :=
  replay_split checked5760_5768 checked5768_5776 i hl hh
private theorem checked5776_5780 (i : Nat) (hl : 5776 ≤ i) (hh : i < 5780) :
    checkRoot i = true :=
  checkBlock_sound (start := 5776) (count := 4) rfl i hl hh
private theorem checked5780_5784 (i : Nat) (hl : 5780 ≤ i) (hh : i < 5784) :
    checkRoot i = true :=
  checkBlock_sound (start := 5780) (count := 4) rfl i hl hh
private theorem checked5776_5784 (i : Nat) (hl : 5776 ≤ i) (hh : i < 5784) :
    checkRoot i = true :=
  replay_split checked5776_5780 checked5780_5784 i hl hh
private theorem checked5784_5788 (i : Nat) (hl : 5784 ≤ i) (hh : i < 5788) :
    checkRoot i = true :=
  checkBlock_sound (start := 5784) (count := 4) rfl i hl hh
private theorem checked5788_5792 (i : Nat) (hl : 5788 ≤ i) (hh : i < 5792) :
    checkRoot i = true :=
  checkBlock_sound (start := 5788) (count := 4) rfl i hl hh
private theorem checked5784_5792 (i : Nat) (hl : 5784 ≤ i) (hh : i < 5792) :
    checkRoot i = true :=
  replay_split checked5784_5788 checked5788_5792 i hl hh
private theorem checked5776_5792 (i : Nat) (hl : 5776 ≤ i) (hh : i < 5792) :
    checkRoot i = true :=
  replay_split checked5776_5784 checked5784_5792 i hl hh
private theorem checked5760_5792 (i : Nat) (hl : 5760 ≤ i) (hh : i < 5792) :
    checkRoot i = true :=
  replay_split checked5760_5776 checked5776_5792 i hl hh
private theorem checked5792_5796 (i : Nat) (hl : 5792 ≤ i) (hh : i < 5796) :
    checkRoot i = true :=
  checkBlock_sound (start := 5792) (count := 4) rfl i hl hh
private theorem checked5796_5800 (i : Nat) (hl : 5796 ≤ i) (hh : i < 5800) :
    checkRoot i = true :=
  checkBlock_sound (start := 5796) (count := 4) rfl i hl hh
private theorem checked5792_5800 (i : Nat) (hl : 5792 ≤ i) (hh : i < 5800) :
    checkRoot i = true :=
  replay_split checked5792_5796 checked5796_5800 i hl hh
private theorem checked5800_5804 (i : Nat) (hl : 5800 ≤ i) (hh : i < 5804) :
    checkRoot i = true :=
  checkBlock_sound (start := 5800) (count := 4) rfl i hl hh
private theorem checked5804_5808 (i : Nat) (hl : 5804 ≤ i) (hh : i < 5808) :
    checkRoot i = true :=
  checkBlock_sound (start := 5804) (count := 4) rfl i hl hh
private theorem checked5800_5808 (i : Nat) (hl : 5800 ≤ i) (hh : i < 5808) :
    checkRoot i = true :=
  replay_split checked5800_5804 checked5804_5808 i hl hh
private theorem checked5792_5808 (i : Nat) (hl : 5792 ≤ i) (hh : i < 5808) :
    checkRoot i = true :=
  replay_split checked5792_5800 checked5800_5808 i hl hh
private theorem checked5808_5812 (i : Nat) (hl : 5808 ≤ i) (hh : i < 5812) :
    checkRoot i = true :=
  checkBlock_sound (start := 5808) (count := 4) rfl i hl hh
private theorem checked5812_5816 (i : Nat) (hl : 5812 ≤ i) (hh : i < 5816) :
    checkRoot i = true :=
  checkBlock_sound (start := 5812) (count := 4) rfl i hl hh
private theorem checked5808_5816 (i : Nat) (hl : 5808 ≤ i) (hh : i < 5816) :
    checkRoot i = true :=
  replay_split checked5808_5812 checked5812_5816 i hl hh
private theorem checked5816_5820 (i : Nat) (hl : 5816 ≤ i) (hh : i < 5820) :
    checkRoot i = true :=
  checkBlock_sound (start := 5816) (count := 4) rfl i hl hh
private theorem checked5820_5824 (i : Nat) (hl : 5820 ≤ i) (hh : i < 5824) :
    checkRoot i = true :=
  checkBlock_sound (start := 5820) (count := 4) rfl i hl hh
private theorem checked5816_5824 (i : Nat) (hl : 5816 ≤ i) (hh : i < 5824) :
    checkRoot i = true :=
  replay_split checked5816_5820 checked5820_5824 i hl hh
private theorem checked5808_5824 (i : Nat) (hl : 5808 ≤ i) (hh : i < 5824) :
    checkRoot i = true :=
  replay_split checked5808_5816 checked5816_5824 i hl hh
private theorem checked5792_5824 (i : Nat) (hl : 5792 ≤ i) (hh : i < 5824) :
    checkRoot i = true :=
  replay_split checked5792_5808 checked5808_5824 i hl hh
private theorem checked5760_5824 (i : Nat) (hl : 5760 ≤ i) (hh : i < 5824) :
    checkRoot i = true :=
  replay_split checked5760_5792 checked5792_5824 i hl hh
private theorem checked5824_5828 (i : Nat) (hl : 5824 ≤ i) (hh : i < 5828) :
    checkRoot i = true :=
  checkBlock_sound (start := 5824) (count := 4) rfl i hl hh
private theorem checked5828_5832 (i : Nat) (hl : 5828 ≤ i) (hh : i < 5832) :
    checkRoot i = true :=
  checkBlock_sound (start := 5828) (count := 4) rfl i hl hh
private theorem checked5824_5832 (i : Nat) (hl : 5824 ≤ i) (hh : i < 5832) :
    checkRoot i = true :=
  replay_split checked5824_5828 checked5828_5832 i hl hh
private theorem checked5832_5836 (i : Nat) (hl : 5832 ≤ i) (hh : i < 5836) :
    checkRoot i = true :=
  checkBlock_sound (start := 5832) (count := 4) rfl i hl hh
private theorem checked5836_5840 (i : Nat) (hl : 5836 ≤ i) (hh : i < 5840) :
    checkRoot i = true :=
  checkBlock_sound (start := 5836) (count := 4) rfl i hl hh
private theorem checked5832_5840 (i : Nat) (hl : 5832 ≤ i) (hh : i < 5840) :
    checkRoot i = true :=
  replay_split checked5832_5836 checked5836_5840 i hl hh
private theorem checked5824_5840 (i : Nat) (hl : 5824 ≤ i) (hh : i < 5840) :
    checkRoot i = true :=
  replay_split checked5824_5832 checked5832_5840 i hl hh
private theorem checked5840_5844 (i : Nat) (hl : 5840 ≤ i) (hh : i < 5844) :
    checkRoot i = true :=
  checkBlock_sound (start := 5840) (count := 4) rfl i hl hh
private theorem checked5844_5848 (i : Nat) (hl : 5844 ≤ i) (hh : i < 5848) :
    checkRoot i = true :=
  checkBlock_sound (start := 5844) (count := 4) rfl i hl hh
private theorem checked5840_5848 (i : Nat) (hl : 5840 ≤ i) (hh : i < 5848) :
    checkRoot i = true :=
  replay_split checked5840_5844 checked5844_5848 i hl hh
private theorem checked5848_5852 (i : Nat) (hl : 5848 ≤ i) (hh : i < 5852) :
    checkRoot i = true :=
  checkBlock_sound (start := 5848) (count := 4) rfl i hl hh
private theorem checked5852_5856 (i : Nat) (hl : 5852 ≤ i) (hh : i < 5856) :
    checkRoot i = true :=
  checkBlock_sound (start := 5852) (count := 4) rfl i hl hh
private theorem checked5848_5856 (i : Nat) (hl : 5848 ≤ i) (hh : i < 5856) :
    checkRoot i = true :=
  replay_split checked5848_5852 checked5852_5856 i hl hh
private theorem checked5840_5856 (i : Nat) (hl : 5840 ≤ i) (hh : i < 5856) :
    checkRoot i = true :=
  replay_split checked5840_5848 checked5848_5856 i hl hh
private theorem checked5824_5856 (i : Nat) (hl : 5824 ≤ i) (hh : i < 5856) :
    checkRoot i = true :=
  replay_split checked5824_5840 checked5840_5856 i hl hh
private theorem checked5856_5860 (i : Nat) (hl : 5856 ≤ i) (hh : i < 5860) :
    checkRoot i = true :=
  checkBlock_sound (start := 5856) (count := 4) rfl i hl hh
private theorem checked5860_5864 (i : Nat) (hl : 5860 ≤ i) (hh : i < 5864) :
    checkRoot i = true :=
  checkBlock_sound (start := 5860) (count := 4) rfl i hl hh
private theorem checked5856_5864 (i : Nat) (hl : 5856 ≤ i) (hh : i < 5864) :
    checkRoot i = true :=
  replay_split checked5856_5860 checked5860_5864 i hl hh
private theorem checked5864_5868 (i : Nat) (hl : 5864 ≤ i) (hh : i < 5868) :
    checkRoot i = true :=
  checkBlock_sound (start := 5864) (count := 4) rfl i hl hh
private theorem checked5868_5872 (i : Nat) (hl : 5868 ≤ i) (hh : i < 5872) :
    checkRoot i = true :=
  checkBlock_sound (start := 5868) (count := 4) rfl i hl hh
private theorem checked5864_5872 (i : Nat) (hl : 5864 ≤ i) (hh : i < 5872) :
    checkRoot i = true :=
  replay_split checked5864_5868 checked5868_5872 i hl hh
private theorem checked5856_5872 (i : Nat) (hl : 5856 ≤ i) (hh : i < 5872) :
    checkRoot i = true :=
  replay_split checked5856_5864 checked5864_5872 i hl hh
private theorem checked5872_5876 (i : Nat) (hl : 5872 ≤ i) (hh : i < 5876) :
    checkRoot i = true :=
  checkBlock_sound (start := 5872) (count := 4) rfl i hl hh
private theorem checked5876_5880 (i : Nat) (hl : 5876 ≤ i) (hh : i < 5880) :
    checkRoot i = true :=
  checkBlock_sound (start := 5876) (count := 4) rfl i hl hh
private theorem checked5872_5880 (i : Nat) (hl : 5872 ≤ i) (hh : i < 5880) :
    checkRoot i = true :=
  replay_split checked5872_5876 checked5876_5880 i hl hh
private theorem checked5880_5884 (i : Nat) (hl : 5880 ≤ i) (hh : i < 5884) :
    checkRoot i = true :=
  checkBlock_sound (start := 5880) (count := 4) rfl i hl hh
private theorem checked5884_5888 (i : Nat) (hl : 5884 ≤ i) (hh : i < 5888) :
    checkRoot i = true :=
  checkBlock_sound (start := 5884) (count := 4) rfl i hl hh
private theorem checked5880_5888 (i : Nat) (hl : 5880 ≤ i) (hh : i < 5888) :
    checkRoot i = true :=
  replay_split checked5880_5884 checked5884_5888 i hl hh
private theorem checked5872_5888 (i : Nat) (hl : 5872 ≤ i) (hh : i < 5888) :
    checkRoot i = true :=
  replay_split checked5872_5880 checked5880_5888 i hl hh
private theorem checked5856_5888 (i : Nat) (hl : 5856 ≤ i) (hh : i < 5888) :
    checkRoot i = true :=
  replay_split checked5856_5872 checked5872_5888 i hl hh
private theorem checked5824_5888 (i : Nat) (hl : 5824 ≤ i) (hh : i < 5888) :
    checkRoot i = true :=
  replay_split checked5824_5856 checked5856_5888 i hl hh
private theorem checked5760_5888 (i : Nat) (hl : 5760 ≤ i) (hh : i < 5888) :
    checkRoot i = true :=
  replay_split checked5760_5824 checked5824_5888 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 5760 ≤ i)
    (hh : i < 5888) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked5760_5888 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots5760
