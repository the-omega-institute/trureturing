/- GID: D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion/SingleSupport
   generality: G
   mirror-B: none(waiver:covered-by-knor-order-ten-exclusion-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion.survivor_fin14_colorable; instance=D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion/SingleSupport.one_support_coefficient_cover
   digest: Cover small exterior supports by coefficient rules. -/

import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.Support
import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.SupportTables

/-! Cover small exterior supports by coefficient rules. -/

namespace D5.S3.Combinatorics.Graph.Coloring.Knor.Support
def oneResidual0 : Fin 13 → V := ![8, 6, 14, 7, 1, 9, 0, 13, 10, 4, 12, 11, 3]
private def oneResidual0Bits : Fin 13 → Nat := ![6798, 3469, 6027, 7383, 7016, 6096, 4024, 7535, 7926, 7541, 7150, 6107, 4029]
def oneResidual0Graph := matrixGraph oneResidual0Bits (by decide) (by decide)
instance : DecidableRel oneResidual0Graph.Adj := inferInstanceAs (DecidableRel (matrixGraph ..).Adj)
def one0 : Rule := ⟨36, 0, 7176, 25555⟩
def one0Exp : Fin 13 → Nat := ![4, 4, 4, 4, 4, 4, 4, 4, 5, 4, 5, 5, 5]
def one1 : Rule := ⟨36, 0, 16451, 16280⟩
def one1Exp : Fin 13 → Nat := ![4, 5, 5, 4, 5, 4, 5, 4, 4, 4, 4, 4, 4]
def one2 : Rule := ⟨36, 0, 771, 31960⟩
def one2Exp : Fin 13 → Nat := ![5, 4, 4, 4, 5, 5, 5, 4, 4, 4, 4, 4, 4]
def one3 : Rule := ⟨36, 0, 16515, 16216⟩
def one3Exp : Fin 13 → Nat := ![4, 4, 5, 5, 5, 4, 5, 4, 4, 4, 4, 4, 4]
def one4 : Rule := ⟨36, 0, 8707, 24024⟩
def one4Exp : Fin 13 → Nat := ![4, 4, 4, 4, 5, 5, 5, 5, 4, 4, 4, 4, 4]
def one5 : Rule := ⟨36, 0, 10250, 22481⟩
def one5Exp : Fin 13 → Nat := ![4, 4, 4, 4, 5, 4, 4, 5, 4, 4, 4, 5, 5]
def one6 : Rule := ⟨36, 0, 2880, 29851⟩
def one6Exp : Fin 13 → Nat := ![5, 5, 4, 4, 4, 5, 4, 4, 4, 4, 4, 5, 4]
def one7 : Rule := ⟨36, 0, 20560, 12171⟩
def one7Exp : Fin 13 → Nat := ![4, 5, 5, 4, 4, 4, 4, 4, 4, 5, 5, 4, 4]
def one8 : Rule := ⟨36, 0, 3138, 29593⟩
def one8Exp : Fin 13 → Nat := ![4, 5, 4, 4, 5, 4, 4, 4, 5, 4, 4, 5, 4]
def one9 : Rule := ⟨36, 0, 20616, 12115⟩
def one9Exp : Fin 13 → Nat := ![4, 4, 5, 5, 4, 4, 4, 4, 4, 4, 5, 4, 5]
def one10 : Rule := ⟨36, 0, 4674, 28057⟩
def one10Exp : Fin 13 → Nat := ![4, 5, 4, 4, 5, 5, 4, 4, 4, 4, 5, 4, 4]
def one11 : Rule := ⟨36, 0, 4611, 28120⟩
def one11Exp : Fin 13 → Nat := ![4, 4, 4, 4, 5, 5, 5, 4, 4, 4, 5, 4, 4]
def one12 : Rule := ⟨36, 0, 21000, 11731⟩
def one12Exp : Fin 13 → Nat := ![4, 4, 5, 4, 4, 5, 4, 4, 4, 4, 5, 4, 5]
def one13 : Rule := ⟨36, 0, 21056, 11675⟩
def one13Exp : Fin 13 → Nat := ![4, 5, 5, 4, 4, 5, 4, 4, 4, 4, 5, 4, 4]
def one14 : Rule := ⟨36, 0, 12808, 19923⟩
def one14Exp : Fin 13 → Nat := ![4, 4, 4, 4, 4, 5, 4, 5, 4, 4, 5, 4, 5]
def one15 : Rule := ⟨36, 0, 2179, 30552⟩
def one15Exp : Fin 13 → Nat := ![4, 4, 4, 5, 5, 4, 5, 4, 4, 4, 4, 5, 4]
def one16 : Rule := ⟨36, 0, 22529, 10202⟩
def one16Exp : Fin 13 → Nat := ![4, 4, 5, 4, 4, 4, 5, 4, 4, 4, 5, 5, 4]
def one17 : Rule := ⟨36, 0, 6664, 26067⟩
def one17Exp : Fin 13 → Nat := ![4, 4, 4, 4, 4, 5, 4, 4, 4, 4, 5, 5, 5]
def one18 : Rule := ⟨36, 0, 22592, 10139⟩
def one18Exp : Fin 13 → Nat := ![4, 5, 5, 4, 4, 4, 4, 4, 4, 4, 5, 5, 4]
def one19 : Rule := ⟨36, 0, 1856, 30875⟩
def one19Exp : Fin 13 → Nat := ![5, 5, 4, 4, 4, 5, 4, 4, 5, 4, 4, 4, 4]
def one20 : Rule := ⟨36, 0, 24586, 8145⟩
def one20Exp : Fin 13 → Nat := ![4, 4, 5, 4, 5, 4, 4, 5, 4, 4, 4, 4, 5]
def one21 : Rule := ⟨36, 0, 24642, 8089⟩
def one21Exp : Fin 13 → Nat := ![4, 5, 5, 4, 5, 4, 4, 5, 4, 4, 4, 4, 4]
def one22 : Rule := ⟨36, 0, 16769, 15962⟩
def one22Exp : Fin 13 → Nat := ![5, 4, 5, 5, 4, 4, 5, 4, 4, 4, 4, 4, 4]
def one23 : Rule := ⟨36, 0, 1546, 31185⟩
def one23Exp : Fin 13 → Nat := ![4, 4, 4, 4, 5, 5, 4, 4, 5, 4, 4, 4, 5]
def one24 : Rule := ⟨36, 0, 1539, 31192⟩
def one24Exp : Fin 13 → Nat := ![4, 4, 4, 4, 5, 5, 5, 4, 5, 4, 4, 4, 4]
def one25 : Rule := ⟨36, 0, 5696, 27035⟩
def one25Exp : Fin 13 → Nat := ![4, 5, 4, 4, 4, 5, 4, 4, 5, 4, 5, 4, 4]
def one26 : Rule := ⟨36, 0, 5640, 27091⟩
def one26Exp : Fin 13 → Nat := ![4, 4, 4, 4, 4, 5, 4, 4, 5, 4, 5, 4, 5]
def one27 : Rule := ⟨36, 0, 5633, 27098⟩
def one27Exp : Fin 13 → Nat := ![4, 4, 4, 4, 4, 5, 5, 4, 5, 4, 5, 4, 4]
def one28 : Rule := ⟨36, 0, 3344, 29387⟩
def one28Exp : Fin 13 → Nat := ![5, 4, 4, 4, 4, 4, 4, 4, 5, 5, 4, 5, 4]
def one29 : Rule := ⟨36, 0, 20497, 12234⟩
def one29Exp : Fin 13 → Nat := ![4, 4, 5, 4, 4, 4, 5, 4, 4, 5, 5, 4, 4]
def one30 : Rule := ⟨36, 0, 20504, 12227⟩
def one30Exp : Fin 13 → Nat := ![4, 4, 5, 4, 4, 4, 4, 4, 4, 5, 5, 4, 5]
def one31 : Rule := ⟨36, 0, 1416, 31315⟩
def one31Exp : Fin 13 → Nat := ![5, 4, 4, 5, 4, 4, 4, 4, 5, 4, 4, 4, 5]
def one32 : Rule := ⟨36, 0, 24712, 8019⟩
def one32Exp : Fin 13 → Nat := ![4, 4, 5, 5, 4, 4, 4, 5, 4, 4, 4, 4, 5]
def oneRules : List Rule := [one0, one1, one2, one3, one4, one5, one6, one7, one8, one9, one10, one11, one12, one13, one14, one15, one16, one17, one18, one19, one20, one21, one22, one23, one24, one25, one26, one27, one28, one29, one30, one31, one32]
end D5.S3.Combinatorics.Graph.Coloring.Knor.Support

namespace D5.S3.Combinatorics.Graph.Coloring.Knor.Support
set_option maxHeartbeats 0
set_option maxRecDepth 32768
theorem oneResidual0_injective : Function.Injective oneResidual0 := by decide +kernel
theorem oneResidual0_adj : ∀ i j, oneResidual0Graph.Adj i j ↔ G.Adj (oneResidual0 i) (oneResidual0 j) := by decide +kernel
end D5.S3.Combinatorics.Graph.Coloring.Knor.Support

namespace D5.S3.Combinatorics.Graph.Coloring.Knor.Support

set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem oneRules_bounded : ∀ r ∈ oneRules, Rule.Bounded r := by
  intro r hr
  simp only [oneRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals unfold Rule.Bounded; decide

private theorem oneCoverage :
    oneInputTable &&& maskedNot (unionTables (orbit oneRules) oneRuleTable) = 0 :=
  by decide +kernel

/-- Every small triangle-free support containing a cycle edge retains an eligible
precolored pair in the orbit of the recorded single-color coefficient witnesses. -/
theorem one_support_coefficient_cover {s : Nat} (hs : s < 32768)
    (htri : TriangleFree s) (he : HasExteriorEdge s) (hc : (decode s).card ≤ 11) :
    ∃ r ∈ orbit oneRules, r.fits s 0 = true :=
  coverage_one _ (orbit_bounded _) oneCoverage hs htri he hc

/-- Single-color extension from the separately replayed base witnesses.
The second color is absent from the entire palette. -/
theorem survivor_color_small_exterior_support
    (valid : ∀ r ∈ oneRules, Rule.Valid r) (L : V → Finset ℚ) (c dummy : ℚ)
    (hL : ∀ v, (L v).card = 6) (hne : c ≠ dummy) (hdummy : ∀ v, dummy ∉ L v)
    (htri : TriangleFree (encode (supportOfColor L c)))
    (he : HasExteriorEdge (encode (supportOfColor L c)))
    (hc : (supportOfColor L c).card ≤ 11) : Coloring L := by
  let s := encode (supportOfColor L c)
  have hzero : supportOfColor L dummy = ∅ := by
    ext v
    simp [supportOfColor, hdummy]
  have henc : encode (supportOfColor L dummy) = 0 := by rw [hzero]; decide
  obtain ⟨r, hr, hf⟩ := one_support_coefficient_cover (encode_lt _) htri he
    (by simpa only [s, decode_encode] using hc)
  exact orbit_valid _ oneRules_bounded valid r hr L c dummy hL hne (henc.symm ▸ hf)


end D5.S3.Combinatorics.Graph.Coloring.Knor.Support
