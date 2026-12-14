/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block1/Roots3712
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block1/Roots3712.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots3712

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 7325), (1, leaf 7522)],
  branch [(0, leaf 7671), (1, leaf 7672)],
  branch [(0, leaf 7673), (1, leaf 7674)],
  branch [(0, leaf 7675), (1, leaf 7676)],
  branch [(0, leaf 7543), (1, leaf 7544)],
  branch [(0, leaf 7677), (1, leaf 7678)],
  branch [(0, leaf 7679), (1, leaf 7680)],
  branch [(0, leaf 7543), (1, leaf 7544)],
  branch [(0, leaf 7681), (1, leaf 7364)],
  branch [(0, leaf 7363), (1, leaf 7364)],
  branch [(0, leaf 7682), (1, leaf 7683)],
  branch [(0, leaf 7684), (1, leaf 7685)],
  branch [(0, leaf 7686), (1, leaf 7687)],
  branch [(0, leaf 7688), (1, leaf 7689)],
  branch [(0, leaf 7686), (1, leaf 7687)],
  branch [(0, leaf 7690), (1, leaf 7691)],
  branch [(0, leaf 7686), (1, leaf 7687)],
  branch [(0, leaf 7688), (1, leaf 7689)],
  branch [(0, leaf 7688), (1, leaf 7692)],
  branch [(0, leaf 7690), (1, leaf 7691)],
  branch [(0, leaf 7690), (1, leaf 7693)],
  branch [(0, leaf 7694), (1, leaf 7695)],
  branch [(0, leaf 7684), (1, leaf 7685)],
  branch [(0, leaf 7686), (1, leaf 7687)],
  branch [(0, leaf 7688), (1, leaf 7689)],
  branch [(0, leaf 7684), (1, leaf 7685)],
  branch [(0, leaf 7686), (1, leaf 7687)],
  branch [(0, leaf 7688), (1, leaf 7689)],
  branch [(0, leaf 7686), (1, leaf 7687)],
  branch [(0, leaf 7688), (1, leaf 7689)],
  branch [(0, leaf 7688), (1, leaf 7696)],
  branch [(0, leaf 7690), (1, leaf 7691)],
  branch [(0, leaf 7684), (1, leaf 7685)],
  branch [(0, leaf 7686), (1, leaf 7687)],
  branch [(0, leaf 7688), (1, leaf 7689)],
  branch [(0, leaf 7686), (1, leaf 7687)],
  branch [(0, leaf 7688), (1, leaf 7689)],
  branch [(0, leaf 7688), (1, leaf 7696)],
  branch [(0, leaf 7690), (1, leaf 7691)],
  branch [(0, leaf 7686), (1, leaf 7687)],
  branch [(0, leaf 7688), (1, leaf 7689)],
  branch [(0, leaf 7688), (1, leaf 7696)],
  branch [(0, leaf 7690), (1, leaf 7691)],
  branch [(0, leaf 7688), (1, leaf 7692)],
  branch [(0, leaf 7690), (1, leaf 7691)],
  branch [(0, leaf 7690), (1, leaf 7693)],
  branch [(0, leaf 7697), (1, leaf 7698)],
  branch [(0, leaf 7694), (1, leaf 7695)],
  branch [(0, leaf 7684), (1, leaf 7685)],
  branch [(0, leaf 7686), (1, leaf 7687)],
  branch [(0, leaf 7688), (1, leaf 7689)],
  branch [(0, leaf 7694), (1, leaf 7695)],
  branch [(0, leaf 7684), (1, leaf 7685)],
  branch [(0, leaf 7686), (1, leaf 7687)],
  branch [(0, leaf 7688), (1, leaf 7689)],
  branch [(0, leaf 7684), (1, leaf 7685)],
  branch [(0, leaf 7686), (1, leaf 7687)],
  branch [(0, leaf 7688), (1, leaf 7689)],
  branch [(0, leaf 7686), (1, leaf 7687)],
  branch [(0, leaf 7688), (1, leaf 7689)],
  branch [(0, leaf 7688), (1, leaf 7696)],
  branch [(0, leaf 7690), (1, leaf 7691)],
  branch [(0, leaf 7699), (1, leaf 7700)],
  branch [(0, leaf 7697), (1, leaf 7698)],
  branch [(0, leaf 7694), (1, leaf 7695)],
  branch [(0, leaf 7684), (1, leaf 7685)],
  branch [(0, leaf 7686), (1, leaf 7687)],
  branch [(0, leaf 7688), (1, leaf 7689)],
  branch [(0, leaf 7701), (128, leaf 7702), (129, leaf 7703), (131, leaf 7704)],
  branch [(0, leaf 7705), (1, leaf 7706)],
  branch [(0, leaf 7707), (1, leaf 7708)],
  branch [(0, leaf 7709), (1, leaf 7710)],
  branch [(0, leaf 7711), (1, leaf 7712)],
  branch [(0, leaf 7713), (1, leaf 7714), (3, leaf 7715), (7, leaf 7716)],
  branch [(0, leaf 7705), (1, leaf 7706)],
  branch [(0, leaf 7711), (1, leaf 7712)],
  branch [(0, leaf 7705), (1, leaf 7706)],
  branch [(0, leaf 7705), (1, leaf 7706)],
  branch [(0, leaf 7717), (1, leaf 7718)],
  branch [(0, leaf 7707), (1, leaf 7708)],
  branch [(0, leaf 7709), (1, leaf 7710)],
  branch [(0, leaf 7711), (1, leaf 7712)],
  branch [(0, leaf 7711), (1, leaf 7712)],
  branch [(0, leaf 7711), (1, leaf 7712)],
  branch [(0, leaf 7705), (1, leaf 7706)],
  branch [(0, leaf 7719), (1, leaf 7720)],
  branch [(0, leaf 7711), (1, leaf 7712)],
  branch [(0, leaf 7721), (1, leaf 7722)],
  branch [(0, leaf 7723), (1, leaf 7724)],
  branch [(0, leaf 7725), (1, leaf 7726)],
  branch [(0, leaf 7727), (1, leaf 7728)],
  branch [(0, leaf 7721), (1, leaf 7722)],
  branch [(0, leaf 7729), (1, leaf 7730)],
  branch [(0, leaf 7727), (1, leaf 7728)],
  branch [(0, leaf 7721), (1, leaf 7722)],
  branch [(0, leaf 7731), (1, leaf 7724)],
  branch [(0, leaf 7721), (1, leaf 7732)],
  branch [(0, leaf 7723), (1, leaf 7724)],
  branch [(0, leaf 7721), (1, leaf 7722)],
  branch [(0, leaf 7733), (1, leaf 7724)],
  branch [(0, leaf 7721), (1, leaf 7732)],
  branch [(0, leaf 7723), (1, leaf 7724)],
  branch [(0, leaf 7734), (1, leaf 7735)],
  branch [(0, leaf 7721), (1, leaf 7722)],
  branch [(0, leaf 7733), (1, leaf 7724)],
  branch [(0, leaf 7723), (1, leaf 7724)],
  branch [(0, leaf 7734), (1, leaf 7735)],
  branch [(0, leaf 7736), (1, leaf 7737)],
  branch [(0, leaf 7725), (1, leaf 7726)],
  branch [(0, leaf 7729), (1, leaf 7730)],
  branch [(0, leaf 7727), (1, leaf 7728)],
  branch [(0, leaf 7721), (1, leaf 7722)],
  branch [(0, leaf 7738), (1, leaf 7724)],
  branch [(0, leaf 7725), (1, leaf 7726)],
  branch [(0, leaf 7729), (1, leaf 7730)],
  branch [(0, leaf 7727), (1, leaf 7728)],
  branch [(0, leaf 7721), (1, leaf 7722)],
  branch [(0, leaf 7739), (1, leaf 7724)],
  branch [(0, leaf 7729), (1, leaf 7730)],
  branch [(0, leaf 7727), (1, leaf 7728)],
  branch [(0, leaf 7721), (1, leaf 7722)],
  branch [(0, leaf 7731), (1, leaf 7724)],
  branch [(0, leaf 7727), (1, leaf 7728)],
  branch [(0, leaf 7721), (1, leaf 7722)],
  branch [(0, leaf 7733), (1, leaf 7724)],
  branch [(0, leaf 7721), (1, leaf 7732)],
  branch [(0, leaf 7723), (1, leaf 7724)],
  branch [(0, leaf 7734), (1, leaf 7735)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 3712) (leaf 0))

private theorem checked3712_3716 (i : Nat) (hl : 3712 ≤ i) (hh : i < 3716) :
    checkRoot i = true :=
  checkBlock_sound (start := 3712) (count := 4) rfl i hl hh
private theorem checked3716_3720 (i : Nat) (hl : 3716 ≤ i) (hh : i < 3720) :
    checkRoot i = true :=
  checkBlock_sound (start := 3716) (count := 4) rfl i hl hh
private theorem checked3712_3720 (i : Nat) (hl : 3712 ≤ i) (hh : i < 3720) :
    checkRoot i = true :=
  replay_split checked3712_3716 checked3716_3720 i hl hh
private theorem checked3720_3724 (i : Nat) (hl : 3720 ≤ i) (hh : i < 3724) :
    checkRoot i = true :=
  checkBlock_sound (start := 3720) (count := 4) rfl i hl hh
private theorem checked3724_3728 (i : Nat) (hl : 3724 ≤ i) (hh : i < 3728) :
    checkRoot i = true :=
  checkBlock_sound (start := 3724) (count := 4) rfl i hl hh
private theorem checked3720_3728 (i : Nat) (hl : 3720 ≤ i) (hh : i < 3728) :
    checkRoot i = true :=
  replay_split checked3720_3724 checked3724_3728 i hl hh
private theorem checked3712_3728 (i : Nat) (hl : 3712 ≤ i) (hh : i < 3728) :
    checkRoot i = true :=
  replay_split checked3712_3720 checked3720_3728 i hl hh
private theorem checked3728_3732 (i : Nat) (hl : 3728 ≤ i) (hh : i < 3732) :
    checkRoot i = true :=
  checkBlock_sound (start := 3728) (count := 4) rfl i hl hh
private theorem checked3732_3736 (i : Nat) (hl : 3732 ≤ i) (hh : i < 3736) :
    checkRoot i = true :=
  checkBlock_sound (start := 3732) (count := 4) rfl i hl hh
private theorem checked3728_3736 (i : Nat) (hl : 3728 ≤ i) (hh : i < 3736) :
    checkRoot i = true :=
  replay_split checked3728_3732 checked3732_3736 i hl hh
private theorem checked3736_3740 (i : Nat) (hl : 3736 ≤ i) (hh : i < 3740) :
    checkRoot i = true :=
  checkBlock_sound (start := 3736) (count := 4) rfl i hl hh
private theorem checked3740_3744 (i : Nat) (hl : 3740 ≤ i) (hh : i < 3744) :
    checkRoot i = true :=
  checkBlock_sound (start := 3740) (count := 4) rfl i hl hh
private theorem checked3736_3744 (i : Nat) (hl : 3736 ≤ i) (hh : i < 3744) :
    checkRoot i = true :=
  replay_split checked3736_3740 checked3740_3744 i hl hh
private theorem checked3728_3744 (i : Nat) (hl : 3728 ≤ i) (hh : i < 3744) :
    checkRoot i = true :=
  replay_split checked3728_3736 checked3736_3744 i hl hh
private theorem checked3712_3744 (i : Nat) (hl : 3712 ≤ i) (hh : i < 3744) :
    checkRoot i = true :=
  replay_split checked3712_3728 checked3728_3744 i hl hh
private theorem checked3744_3748 (i : Nat) (hl : 3744 ≤ i) (hh : i < 3748) :
    checkRoot i = true :=
  checkBlock_sound (start := 3744) (count := 4) rfl i hl hh
private theorem checked3748_3752 (i : Nat) (hl : 3748 ≤ i) (hh : i < 3752) :
    checkRoot i = true :=
  checkBlock_sound (start := 3748) (count := 4) rfl i hl hh
private theorem checked3744_3752 (i : Nat) (hl : 3744 ≤ i) (hh : i < 3752) :
    checkRoot i = true :=
  replay_split checked3744_3748 checked3748_3752 i hl hh
private theorem checked3752_3756 (i : Nat) (hl : 3752 ≤ i) (hh : i < 3756) :
    checkRoot i = true :=
  checkBlock_sound (start := 3752) (count := 4) rfl i hl hh
private theorem checked3756_3760 (i : Nat) (hl : 3756 ≤ i) (hh : i < 3760) :
    checkRoot i = true :=
  checkBlock_sound (start := 3756) (count := 4) rfl i hl hh
private theorem checked3752_3760 (i : Nat) (hl : 3752 ≤ i) (hh : i < 3760) :
    checkRoot i = true :=
  replay_split checked3752_3756 checked3756_3760 i hl hh
private theorem checked3744_3760 (i : Nat) (hl : 3744 ≤ i) (hh : i < 3760) :
    checkRoot i = true :=
  replay_split checked3744_3752 checked3752_3760 i hl hh
private theorem checked3760_3764 (i : Nat) (hl : 3760 ≤ i) (hh : i < 3764) :
    checkRoot i = true :=
  checkBlock_sound (start := 3760) (count := 4) rfl i hl hh
private theorem checked3764_3768 (i : Nat) (hl : 3764 ≤ i) (hh : i < 3768) :
    checkRoot i = true :=
  checkBlock_sound (start := 3764) (count := 4) rfl i hl hh
private theorem checked3760_3768 (i : Nat) (hl : 3760 ≤ i) (hh : i < 3768) :
    checkRoot i = true :=
  replay_split checked3760_3764 checked3764_3768 i hl hh
private theorem checked3768_3772 (i : Nat) (hl : 3768 ≤ i) (hh : i < 3772) :
    checkRoot i = true :=
  checkBlock_sound (start := 3768) (count := 4) rfl i hl hh
private theorem checked3772_3776 (i : Nat) (hl : 3772 ≤ i) (hh : i < 3776) :
    checkRoot i = true :=
  checkBlock_sound (start := 3772) (count := 4) rfl i hl hh
private theorem checked3768_3776 (i : Nat) (hl : 3768 ≤ i) (hh : i < 3776) :
    checkRoot i = true :=
  replay_split checked3768_3772 checked3772_3776 i hl hh
private theorem checked3760_3776 (i : Nat) (hl : 3760 ≤ i) (hh : i < 3776) :
    checkRoot i = true :=
  replay_split checked3760_3768 checked3768_3776 i hl hh
private theorem checked3744_3776 (i : Nat) (hl : 3744 ≤ i) (hh : i < 3776) :
    checkRoot i = true :=
  replay_split checked3744_3760 checked3760_3776 i hl hh
private theorem checked3712_3776 (i : Nat) (hl : 3712 ≤ i) (hh : i < 3776) :
    checkRoot i = true :=
  replay_split checked3712_3744 checked3744_3776 i hl hh
private theorem checked3776_3780 (i : Nat) (hl : 3776 ≤ i) (hh : i < 3780) :
    checkRoot i = true :=
  checkBlock_sound (start := 3776) (count := 4) rfl i hl hh
private theorem checked3780_3784 (i : Nat) (hl : 3780 ≤ i) (hh : i < 3784) :
    checkRoot i = true :=
  checkBlock_sound (start := 3780) (count := 4) rfl i hl hh
private theorem checked3776_3784 (i : Nat) (hl : 3776 ≤ i) (hh : i < 3784) :
    checkRoot i = true :=
  replay_split checked3776_3780 checked3780_3784 i hl hh
private theorem checked3784_3788 (i : Nat) (hl : 3784 ≤ i) (hh : i < 3788) :
    checkRoot i = true :=
  checkBlock_sound (start := 3784) (count := 4) rfl i hl hh
private theorem checked3788_3792 (i : Nat) (hl : 3788 ≤ i) (hh : i < 3792) :
    checkRoot i = true :=
  checkBlock_sound (start := 3788) (count := 4) rfl i hl hh
private theorem checked3784_3792 (i : Nat) (hl : 3784 ≤ i) (hh : i < 3792) :
    checkRoot i = true :=
  replay_split checked3784_3788 checked3788_3792 i hl hh
private theorem checked3776_3792 (i : Nat) (hl : 3776 ≤ i) (hh : i < 3792) :
    checkRoot i = true :=
  replay_split checked3776_3784 checked3784_3792 i hl hh
private theorem checked3792_3796 (i : Nat) (hl : 3792 ≤ i) (hh : i < 3796) :
    checkRoot i = true :=
  checkBlock_sound (start := 3792) (count := 4) rfl i hl hh
private theorem checked3796_3800 (i : Nat) (hl : 3796 ≤ i) (hh : i < 3800) :
    checkRoot i = true :=
  checkBlock_sound (start := 3796) (count := 4) rfl i hl hh
private theorem checked3792_3800 (i : Nat) (hl : 3792 ≤ i) (hh : i < 3800) :
    checkRoot i = true :=
  replay_split checked3792_3796 checked3796_3800 i hl hh
private theorem checked3800_3804 (i : Nat) (hl : 3800 ≤ i) (hh : i < 3804) :
    checkRoot i = true :=
  checkBlock_sound (start := 3800) (count := 4) rfl i hl hh
private theorem checked3804_3808 (i : Nat) (hl : 3804 ≤ i) (hh : i < 3808) :
    checkRoot i = true :=
  checkBlock_sound (start := 3804) (count := 4) rfl i hl hh
private theorem checked3800_3808 (i : Nat) (hl : 3800 ≤ i) (hh : i < 3808) :
    checkRoot i = true :=
  replay_split checked3800_3804 checked3804_3808 i hl hh
private theorem checked3792_3808 (i : Nat) (hl : 3792 ≤ i) (hh : i < 3808) :
    checkRoot i = true :=
  replay_split checked3792_3800 checked3800_3808 i hl hh
private theorem checked3776_3808 (i : Nat) (hl : 3776 ≤ i) (hh : i < 3808) :
    checkRoot i = true :=
  replay_split checked3776_3792 checked3792_3808 i hl hh
private theorem checked3808_3812 (i : Nat) (hl : 3808 ≤ i) (hh : i < 3812) :
    checkRoot i = true :=
  checkBlock_sound (start := 3808) (count := 4) rfl i hl hh
private theorem checked3812_3816 (i : Nat) (hl : 3812 ≤ i) (hh : i < 3816) :
    checkRoot i = true :=
  checkBlock_sound (start := 3812) (count := 4) rfl i hl hh
private theorem checked3808_3816 (i : Nat) (hl : 3808 ≤ i) (hh : i < 3816) :
    checkRoot i = true :=
  replay_split checked3808_3812 checked3812_3816 i hl hh
private theorem checked3816_3820 (i : Nat) (hl : 3816 ≤ i) (hh : i < 3820) :
    checkRoot i = true :=
  checkBlock_sound (start := 3816) (count := 4) rfl i hl hh
private theorem checked3820_3824 (i : Nat) (hl : 3820 ≤ i) (hh : i < 3824) :
    checkRoot i = true :=
  checkBlock_sound (start := 3820) (count := 4) rfl i hl hh
private theorem checked3816_3824 (i : Nat) (hl : 3816 ≤ i) (hh : i < 3824) :
    checkRoot i = true :=
  replay_split checked3816_3820 checked3820_3824 i hl hh
private theorem checked3808_3824 (i : Nat) (hl : 3808 ≤ i) (hh : i < 3824) :
    checkRoot i = true :=
  replay_split checked3808_3816 checked3816_3824 i hl hh
private theorem checked3824_3828 (i : Nat) (hl : 3824 ≤ i) (hh : i < 3828) :
    checkRoot i = true :=
  checkBlock_sound (start := 3824) (count := 4) rfl i hl hh
private theorem checked3828_3832 (i : Nat) (hl : 3828 ≤ i) (hh : i < 3832) :
    checkRoot i = true :=
  checkBlock_sound (start := 3828) (count := 4) rfl i hl hh
private theorem checked3824_3832 (i : Nat) (hl : 3824 ≤ i) (hh : i < 3832) :
    checkRoot i = true :=
  replay_split checked3824_3828 checked3828_3832 i hl hh
private theorem checked3832_3836 (i : Nat) (hl : 3832 ≤ i) (hh : i < 3836) :
    checkRoot i = true :=
  checkBlock_sound (start := 3832) (count := 4) rfl i hl hh
private theorem checked3836_3840 (i : Nat) (hl : 3836 ≤ i) (hh : i < 3840) :
    checkRoot i = true :=
  checkBlock_sound (start := 3836) (count := 4) rfl i hl hh
private theorem checked3832_3840 (i : Nat) (hl : 3832 ≤ i) (hh : i < 3840) :
    checkRoot i = true :=
  replay_split checked3832_3836 checked3836_3840 i hl hh
private theorem checked3824_3840 (i : Nat) (hl : 3824 ≤ i) (hh : i < 3840) :
    checkRoot i = true :=
  replay_split checked3824_3832 checked3832_3840 i hl hh
private theorem checked3808_3840 (i : Nat) (hl : 3808 ≤ i) (hh : i < 3840) :
    checkRoot i = true :=
  replay_split checked3808_3824 checked3824_3840 i hl hh
private theorem checked3776_3840 (i : Nat) (hl : 3776 ≤ i) (hh : i < 3840) :
    checkRoot i = true :=
  replay_split checked3776_3808 checked3808_3840 i hl hh
private theorem checked3712_3840 (i : Nat) (hl : 3712 ≤ i) (hh : i < 3840) :
    checkRoot i = true :=
  replay_split checked3712_3776 checked3776_3840 i hl hh

theorem covered (i : Nat) (hl : 3712 ≤ i)
    (hh : i < 3840) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked3712_3840 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots3712
