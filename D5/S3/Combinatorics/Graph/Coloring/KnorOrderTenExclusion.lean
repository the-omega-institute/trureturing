/- GID: D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exclude a strong list gap at order ten. -/

import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.Coefficients.Residues00And01
import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.Coefficients.Residues02And03
import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.Coefficients.Residues04And06
import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.Coefficients.Residues05And07
import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.Coefficients.Residues08
import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.Coefficients.Residues09And13
import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.Coefficients.Residues10
import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.Coefficients.Residues11
import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.Coefficients.Residues12
import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.Coefficients.Residues14And15
import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.Coefficients.Residues16
import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.Coefficients.Residues17
import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.Coefficients.Residues18
import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.Coefficients.Residues19
import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.Coefficients.Residues20
import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.Coefficients.Residues21
import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.Coefficients.Residues22
import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.Coefficients.Residues23
import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.Coefficients.Residues24
import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.Coefficients.Residues25
import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.Coefficients.Residues26
import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.Coefficients.Residues27And28
import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.Coefficients.Residues29And30
import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.Coefficients.Residues31
import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.Coefficients.Residues32
import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.CommonTriangle
import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.DisjointExterior
import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.MixedSupports
import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.SingleSupport
import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.TwoLargeSupports

/-! Exclude a strong list gap at order ten. -/

namespace D5.S3.Combinatorics.Graph.Coloring.Knor.Support
open Finset
open DisjointCycleLists (triangleVertex exteriorCycleEdge survivor_fin14_of_disjoint_exterior_cycle)

set_option maxHeartbeats 0
set_option maxRecDepth 32768

private def triangleMask : Fin 3 → Nat := ![73,4354,18944]
private def cycleMask : Fin 6 → Nat := ![36,1056,1152,144,8208,8196]

private theorem triangleMask_enum (t : Nat) (ht : t ∈ triangles) : ∃ i, triangleMask i = t := by
  simp [triangles] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

private theorem triangleMask_spec :
    ∀ t v, v ∈ decode (triangleMask t) ↔ ∃ i, triangleVertex t i = v := by decide +kernel

private theorem triangleMask_bound : ∀ t, triangleMask t < 32768 := by decide

private theorem cycleMask_spec :
    ∀ i v, v ∈ decode (cycleMask i) ↔
      v = exteriorCycleEdge i ∨ v = exteriorCycleEdge (i+1) := by decide +kernel

private theorem cycleMask_mem : ∀ i, cycleMask i ∈ cyclePairs := by decide
private theorem cycleMask_bound : ∀ i, cycleMask i < 32768 := by decide

private theorem support_triangle_free {L : V → Finset ℚ}
    (h : ∀ t c, ¬ ∀ i, c ∈ L (triangleVertex t i)) (c : ℚ) :
    TriangleFree (encode (supportOfColor L c)) := by
  intro t ht
  obtain ⟨i, rfl⟩ := triangleMask_enum t ht
  cases he : submask (triangleMask i) (encode (supportOfColor L c))
  · rfl
  · exact (h i c fun j => by
      have hsub := (submask_encode _ _ (triangleMask_bound i)).mp he
      simpa [supportOfColor] using hsub ((triangleMask_spec i _).mpr ⟨j, rfl⟩)).elim

private theorem support_exterior_edge {L : V → Finset ℚ}
    (i : Fin 6) (c : ℚ) (hc : c ∈ L (exteriorCycleEdge i))
    (hd : c ∈ L (exteriorCycleEdge (i+1))) :
    HasExteriorEdge (encode (supportOfColor L c)) := by
  refine ⟨cycleMask i, cycleMask_mem i, (submask_encode _ _ (cycleMask_bound i)).mpr ?_⟩
  intro v hv
  rcases (cycleMask_spec i v).mp hv with rfl | rfl
  · simpa [supportOfColor] using hc
  · simpa [supportOfColor] using hd

private theorem hshape_for_hall {L : V → Finset ℚ} {a : ℚ}
    (ha : AllowedShape (encode (supportOfColor L a))) :
    (a ∈ L 2 ∧ a ∈ L 4 ∧ a ∈ L 10 ∧ a ∉ L 5) ∨
    (a ∈ L 5 ∧ a ∈ L 7 ∧ a ∈ L 13 ∧ a ∉ L 2) ∨
    (∀ v, a ∈ L v ↔ v ∈ ({0, 1, 6, 8, 9, 14} : Finset V)) := by
  rcases ha with h | h | h
  · right; right
    have he := congrArg decode h
    simp only [decode_encode] at he
    have hcore : decode core = ({0, 1, 6, 8, 9, 14} : Finset V) := by decide
    intro v
    simpa only [hcore, supportOfColor, mem_filter, mem_univ, true_and] using congrArg (v ∈ ·) he |>.to_iff
  · left
    have he := congrArg decode h
    simp only [decode_land, decode_encode] at he
    have yes (v : V) (hv : v ∈ decode leftPart) : a ∈ L v :=
      by
        have hm : v ∈ supportOfColor L a ∩ decode exterior := he.symm ▸ hv
        exact (mem_filter.mp (mem_inter.mp hm).1).2
    have no : a ∉ L 5 := by
      intro hx
      have hm : (5 : V) ∈ supportOfColor L a ∩ decode exterior :=
        mem_inter.mpr ⟨by simpa [supportOfColor] using hx, by decide⟩
      exact (by decide : (5 : V) ∉ decode leftPart) (he ▸ hm)
    exact ⟨yes 2 (by decide), yes 4 (by decide), yes 10 (by decide), no⟩
  · right; left
    have he := congrArg decode h
    simp only [decode_land, decode_encode] at he
    have yes (v : V) (hv : v ∈ decode rightPart) : a ∈ L v :=
      by
        have hm : v ∈ supportOfColor L a ∩ decode exterior := he.symm ▸ hv
        exact (mem_filter.mp (mem_inter.mp hm).1).2
    have no : a ∉ L 2 := by
      intro hx
      have hm : (2 : V) ∈ supportOfColor L a ∩ decode exterior :=
        mem_inter.mpr ⟨by simpa [supportOfColor] using hx, by decide⟩
      exact (by decide : (2 : V) ∉ decode rightPart) (he ▸ hm)
    exact ⟨yes 5 (by decide), yes 7 (by decide), yes 13 (by decide), no⟩

private theorem rational_survivor_shared
    (valid : ∀ r ∈ oneRules, Rule.Valid r)
    (L : V → Finset ℚ) (hL : ∀ v, (L v).card = 6)
    (hpot : (univ.biUnion L).card ≤ 14) (dummy : ℚ) (hdummy : ∀ v, dummy ∉ L v)
    (htri : ∀ t c, ¬ ∀ i, c ∈ L (triangleVertex t i))
    (i : Fin 6) (c : ℚ) (hic : c ∈ L (exteriorCycleEdge i))
    (hid : c ∈ L (exteriorCycleEdge (i+1))) : Coloring L := by
  by_contra hbad
  have htri' := support_triangle_free htri
  have hhigh (a : ℚ) (ha : HasExteriorEdge (encode (supportOfColor L a))) :
      High (encode (supportOfColor L a)) := by
    have hupper := high_at_most (encode_lt (supportOfColor L a)) (htri' a)
    rw [decode_encode] at hupper
    have hlo : ¬ (supportOfColor L a).card ≤ 11 := fun hc => by
      have hne : a ≠ dummy := by
        intro hab
        subst a
        obtain ⟨e, he, hf⟩ := ha
        have hsub := decode_subset hf
        rw [decode_encode] at hsub
        have hm : ∃ v : V, v ∈ decode e := by
          simp [cyclePairs] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨2, by decide⟩
          · exact ⟨5, by decide⟩
          · exact ⟨7, by decide⟩
          · exact ⟨4, by decide⟩
          · exact ⟨4, by decide⟩
          · exact ⟨2, by decide⟩
        obtain ⟨v, hv⟩ := hm
        exact hdummy v (mem_filter.mp (hsub hv)).2
      exact hbad (survivor_color_small_exterior_support valid L a dummy hL hne hdummy (htri' a) ha hc)
    refine ⟨htri' a, ?_⟩
    rw [decode_encode]
    omega
  have hC := hhigh c (support_exterior_edge i c hic hid)
  have hlo (a : ℚ) (ha : a ≠ c) :
      (supportOfColor L a).card ≤ 6 ∧
        ((supportOfColor L a).card = 6 → AllowedShape (encode (supportOfColor L a))) := by
    have he : ¬ HasExteriorEdge (encode (supportOfColor L a)) := fun h =>
      hbad (survivor_color_two_large_supports L c a hL ha.symm hC (hhigh a h))
    exact (survivor_color_or_small_support_shape L c a hL ha.symm hC (htri' a) he).resolve_left hbad
  have hcontains := high_has_exterior (encode_lt (supportOfColor L c)) hC
  rw [decode_encode] at hcontains
  have hc₂ : c ∈ L 2 := mem_filter.mp (hcontains (by decide : (2 : V) ∈ decode exterior)) |>.2
  have hc₅ : c ∈ L 5 := mem_filter.mp (hcontains (by decide : (5 : V) ∈ decode exterior)) |>.2
  have hcard : (supportOfColor L c).card ≤ 12 := by
    have hc := hC.2
    rw [decode_encode] at hc
    exact hc.le
  obtain ⟨x, hx, _, _, hp⟩ := survivor_color_of_support_shapes L c hL hpot ⟨hc₂,hc₅⟩ hcard
    (fun a ha => (hlo a ha).1) (fun a ha hsize => hshape_for_hall ((hlo a ha).2 hsize))
  exact hbad ⟨x,hx,hp⟩

private def rationalLabel : Fin 14 ↪ ℚ :=
  ⟨fun a => (a.val : ℚ), fun a b h => Fin.ext (by
    change (a.val : ℚ) = (b.val : ℚ) at h
    exact_mod_cast h)⟩

private theorem survivor_fin14_of_shared_exterior
    (valid : ∀ r ∈ oneRules, Rule.Valid r)
    (L : Fin 15 → Finset (Fin 14)) (hL : ∀ v, (L v).card = 6)
    (hno : ∀ t, ¬ ∃ c, ∀ i, c ∈ L (triangleVertex t i))
    (hshared : ∃ i c, c ∈ L (exteriorCycleEdge i) ∧ c ∈ L (exteriorCycleEdge (i + 1))) :
    Coloring L := by
  obtain ⟨i, c, hic, hid⟩ := hshared
  let M (v : V) := (L v).map rationalLabel
  have hM (v : V) : (M v).card = 6 := by simp [M,hL]
  have hpot : (univ.biUnion M).card ≤ 14 := by
    have hs : univ.biUnion M ⊆ (univ : Finset (Fin 14)).map rationalLabel := by
      intro q hq
      obtain ⟨v, _, hv⟩ := mem_biUnion.mp hq
      obtain ⟨a, _, rfl⟩ := mem_map.mp hv
      exact mem_map.mpr ⟨a,mem_univ _,rfl⟩
    exact (card_le_card hs).trans (by simp)
  have hdm (v : V) : (14 : ℚ) ∉ M v := by
    intro h
    obtain ⟨a, _, ha⟩ := mem_map.mp h
    have ha' : a.val = 14 := by
      change (a.val : ℚ) = 14 at ha
      exact_mod_cast ha
    exact (Nat.ne_of_lt a.isLt) ha'
  have hn (t : Fin 3) (q : ℚ) : ¬ ∀ j, q ∈ M (triangleVertex t j) := by
    intro hj
    obtain ⟨a, _, rfl⟩ := mem_map.mp (hj 0)
    refine hno t ⟨a, fun j => ?_⟩
    obtain ⟨b, hb, hba⟩ := mem_map.mp (hj j)
    exact rationalLabel.injective hba ▸ hb
  obtain ⟨y, hy, hp⟩ := rational_survivor_shared valid M hM hpot 14 hdm hn i (rationalLabel c)
    (mem_map.mpr ⟨c, hic, rfl⟩) (mem_map.mpr ⟨c, hid, rfl⟩)
  have hchoose (v : V) : ∃ a, a ∈ L v ∧ rationalLabel a = y v := mem_map.mp (hy v)
  choose x hx using hchoose
  exact ⟨x, fun v => (hx v).1, fun u v huv he => hp u v huv
    ((hx u).2.symm.trans ((congrArg rationalLabel he).trans (hx v).2))⟩

private theorem oneRules_valid : ∀ r ∈ oneRules, Rule.Valid r := by
  intro r hr
  simp only [oneRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one0_valid
  · exact one1_valid
  · exact one2_valid
  · exact one3_valid
  · exact one4_valid
  · exact one5_valid
  · exact one6_valid
  · exact one7_valid
  · exact one8_valid
  · exact one9_valid
  · exact one10_valid
  · exact one11_valid
  · exact one12_valid
  · exact one13_valid
  · exact one14_valid
  · exact one15_valid
  · exact one16_valid
  · exact one17_valid
  · exact one18_valid
  · exact one19_valid
  · exact one20_valid
  · exact one21_valid
  · exact one22_valid
  · exact one23_valid
  · exact one24_valid
  · exact one25_valid
  · exact one26_valid
  · exact one27_valid
  · exact one28_valid
  · exact one29_valid
  · exact one30_valid
  · exact one31_valid
  · exact one32_valid

private theorem same_triangles : ∀ t v,
    v ∈ survivorTriangle t ↔ ∃ i, triangleVertex t i = v := by decide +kernel

/-- Every assignment of six-element lists from a fourteen-color palette admits a
proper coloring of the survivor conflict graph. -/
theorem survivor_fin14_colorable (L : Fin 15 → Finset (Fin 14)) (hL : ∀ v, (L v).card = 6) :
    ∃ x : Fin 15 → Fin 14, (∀ v, x v ∈ L v) ∧
      ∀ u v, (representativeConflict 7).Adj u v → x u ≠ x v := by
  by_cases htri : ∃ t c, ∀ i, c ∈ L (triangleVertex t i)
  · obtain ⟨t, c, hc⟩ := htri
    apply survivor_color_of_common_triangle L (fun v => (hL v).ge) t c
    intro v hv
    obtain ⟨i, rfl⟩ := (same_triangles t v).mp hv
    exact hc i
  have hno (t : Fin 3) : ¬ ∃ c, ∀ i, c ∈ L (triangleVertex t i) :=
    fun ⟨c, hc⟩ => htri ⟨t, c, hc⟩
  by_cases hc : ∃ i c, c ∈ L (exteriorCycleEdge i) ∧ c ∈ L (exteriorCycleEdge (i + 1))
  · exact survivor_fin14_of_shared_exterior oneRules_valid L hL hno hc
  apply survivor_fin14_of_disjoint_exterior_cycle L hL
  · intro t
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro c hc
    obtain ⟨hc₀₁, hc₂⟩ := Finset.mem_inter.mp hc
    obtain ⟨hc₀, hc₁⟩ := Finset.mem_inter.mp hc₀₁
    apply hno t
    refine ⟨c, ?_⟩
    intro i
    fin_cases i
    · exact hc₀
    · exact hc₁
    · exact hc₂
  · intro i
    exact Finset.disjoint_left.mpr (fun c ha hb => hc ⟨i, c, ha, hb⟩)

/-- No connected simple cubic graph of order ten has ordinary strong index six
and fails strong six-list edge-colorability. -/
theorem orderTen_exclusion : ¬ StrongListGapAt 10 :=
  orderTen_exclusion_iff_fin14.mpr survivor_fin14_colorable

end D5.S3.Combinatorics.Graph.Coloring.Knor.Support
