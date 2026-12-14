/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block2/Roots5760
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block2/Roots5760.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots5760

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 9616), (1, leaf 9617)],
  branch [(0, leaf 9618), (1, leaf 9619)],
  branch [(0, leaf 9621), (1, leaf 9608)],
  branch [(0, leaf 9616), (1, leaf 9617)],
  branch [(0, leaf 9618), (1, leaf 9619)],
  branch [(0, leaf 9607), (1, leaf 9608)],
  branch [(0, leaf 9618), (1, leaf 9622)],
  branch [(0, leaf 9614), (1, leaf 9615)],
  branch [(0, leaf 9616), (1, leaf 9617)],
  branch [(0, leaf 9618), (1, leaf 9619)],
  branch [(0, leaf 9623), (1, leaf 9624)],
  branch [(0, leaf 9612), (1, leaf 9613)],
  branch [(0, leaf 9614), (1, leaf 9615)],
  branch [(0, leaf 9616), (1, leaf 9617)],
  branch [(0, leaf 9618), (1, leaf 9619)],
  branch [(0, leaf 9625), (1, leaf 9608)],
  branch [(0, leaf 9614), (1, leaf 9615)],
  branch [(0, leaf 9614), (1, leaf 9615)],
  branch [(0, leaf 9626), (1, leaf 9624)],
  branch [(0, leaf 9614), (1, leaf 9615)],
  branch [(0, leaf 9627), (128, leaf 9628), (129, leaf 9624)],
  branch [(0, leaf 9629), (1, leaf 9630)],
  branch [(0, leaf 9629), (1, leaf 9630)],
  branch [(0, leaf 9631), (1, leaf 9632)],
  branch [(0, leaf 9633), (1, leaf 9634)],
  branch [(0, leaf 9635), (1, leaf 9636)],
  branch [(0, leaf 9637), (1, leaf 9638)],
  branch [(0, leaf 9629), (1, leaf 9630)],
  branch [(0, leaf 9639), (1, leaf 9640)],
  branch [(0, leaf 9635), (1, leaf 9636)],
  branch [(0, leaf 9637), (1, leaf 9638)],
  branch [(0, leaf 9629), (1, leaf 9630)],
  branch [(0, leaf 9641), (1, leaf 9640)],
  branch [(0, leaf 9642), (1, leaf 9640)],
  branch [(0, leaf 9631), (1, leaf 9632)],
  branch [(0, leaf 9643), (1, leaf 9644)],
  branch [(0, leaf 9633), (1, leaf 9634)],
  branch [(0, leaf 9635), (1, leaf 9636)],
  branch [(0, leaf 9637), (1, leaf 9638)],
  branch [(0, leaf 9629), (1, leaf 9630)],
  branch [(0, leaf 9645), (1, leaf 9640)],
  branch [(0, leaf 9633), (1, leaf 9634)],
  branch [(0, leaf 9635), (1, leaf 9636)],
  branch [(0, leaf 9637), (1, leaf 9638)],
  branch [(0, leaf 9639), (1, leaf 9640)],
  branch [(0, leaf 9646), (1, leaf 9644)],
  branch [(0, leaf 9643), (1, leaf 9644)],
  branch [(0, leaf 9647), (1, leaf 9648), (3, leaf 9649)],
  branch [(0, leaf 9650), (1, leaf 9651)],
  branch [(0, leaf 9652), (1, leaf 9653)],
  branch [(0, leaf 9654), (1, leaf 9655), (3, leaf 9656)],
  branch [(0, leaf 9657), (1, leaf 9653)],
  branch [(0, leaf 9658), (1, leaf 9651)],
  branch [(0, leaf 9659), (1, leaf 9651)],
  branch [(0, leaf 9647), (1, leaf 9648), (3, leaf 9649)],
  branch [(0, leaf 9650), (1, leaf 9651)],
  branch [(0, leaf 9660), (1, leaf 9661)],
  branch [(0, leaf 9662), (1, leaf 9653)],
  branch [(0, leaf 9663), (1, leaf 9653)],
  branch [(0, leaf 9654), (1, leaf 9655), (3, leaf 9656)],
  branch [(0, leaf 9664), (1, leaf 9653)],
  branch [(0, leaf 9665), (1, leaf 9651)],
  branch [(0, leaf 9655), (2, leaf 9656)],
  branch [(0, leaf 9666), (1, leaf 9667)],
  branch [(0, leaf 9668), (1, leaf 9669)],
  branch [(0, leaf 9666), (1, leaf 9670), (3, leaf 9671)],
  branch [(0, leaf 9668), (1, leaf 9672), (3, leaf 9673)],
  branch [(0, leaf 9674), (1, leaf 9675)],
  branch [(0, leaf 9676), (1, leaf 9675)],
  branch [(0, leaf 9677), (1, leaf 9675)],
  branch [(0, leaf 9678), (1, leaf 9679)],
  branch [(0, leaf 9680), (1, leaf 9679)],
  branch [(0, leaf 9681), (1, leaf 9682), (3, leaf 9683)],
  branch [(0, leaf 9666), (1, leaf 9667)],
  branch [(0, leaf 9668), (1, leaf 9669)],
  branch [(0, leaf 9684), (1, leaf 9675)],
  branch [(0, leaf 9680), (1, leaf 9679)],
  branch [(0, leaf 9684), (1, leaf 9679)],
  branch [(0, leaf 9685), (1, leaf 9686)],
  branch [(0, leaf 9687), (1, leaf 9688)],
  branch [(0, leaf 9689), (1, leaf 9690)],
  branch [(0, leaf 9691), (1, leaf 9692)],
  branch [(0, leaf 9685), (1, leaf 9686)],
  branch [(0, leaf 9693), (1, leaf 9694)],
  branch [(0, leaf 9695), (1, leaf 9696)],
  branch [(0, leaf 9697), (1, leaf 9698)],
  branch [(0, leaf 9699), (1, leaf 9698)],
  branch [(0, leaf 9695), (1, leaf 9696)],
  branch [(0, leaf 9700), (1, leaf 9698)],
  branch [(0, leaf 9687), (1, leaf 9688)],
  branch [(0, leaf 9701), (1, leaf 9690)],
  branch [(0, leaf 9695), (1, leaf 9696)],
  branch [(0, leaf 9702), (1, leaf 9703), (3, leaf 9704)],
  branch [(0, leaf 9705), (1, leaf 9706)],
  branch [(0, leaf 9707), (1, leaf 9708)],
  branch [(0, leaf 9709), (1, leaf 9710)],
  branch [(0, leaf 9711), (1, leaf 9710)],
  branch [(0, leaf 9712), (1, leaf 9713)],
  branch [(0, leaf 9709), (1, leaf 9710)],
  branch [(0, leaf 9621), (1, leaf 9714)],
  branch [(0, leaf 9715), (1, leaf 9716)],
  branch [(0, leaf 9717), (1, leaf 9716)],
  branch [(0, leaf 9625), (1, leaf 9714)],
  branch [(0, leaf 9717), (1, leaf 9716)],
  branch [(0, leaf 9621), (1, leaf 9714)],
  branch [(0, leaf 9607), (1, leaf 9714)],
  branch [(0, leaf 9626), (1, leaf 9716)],
  branch [(0, leaf 9715), (1, leaf 9716)],
  branch [(0, leaf 9718), (1, leaf 9719)],
  branch [(0, leaf 9720), (1, leaf 9719)],
  branch [(0, leaf 9721), (1, leaf 9722)],
  branch [(0, leaf 9723), (1, leaf 9724)],
  branch [(0, leaf 9725), (1, leaf 9726)],
  branch [(0, leaf 9727), (1, leaf 9724)],
  branch [(0, leaf 9723), (1, leaf 9724)],
  branch [(0, leaf 9728), (1, leaf 9729)],
  branch [(0, leaf 9730), (1, leaf 9731)],
  branch [(0, leaf 9728), (1, leaf 9729)],
  branch [(0, leaf 9732), (1, leaf 9733)],
  branch [(0, leaf 9728), (1, leaf 9729)],
  branch [(0, leaf 9620), (1, leaf 9608)],
  branch [(0, leaf 9614), (1, leaf 9615)],
  branch [(0, leaf 9616), (1, leaf 9617)],
  branch [(0, leaf 9616), (1, leaf 9617)],
  branch [(0, leaf 9623), (1, leaf 9624)],
  branch [(0, leaf 9612), (1, leaf 9613)],
  branch [(0, leaf 9614), (1, leaf 9615)],
  branch [(0, leaf 9614), (1, leaf 9615)]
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

theorem covered (i : Nat) (hl : 5760 ≤ i)
    (hh : i < 5888) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked5760_5888 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots5760
