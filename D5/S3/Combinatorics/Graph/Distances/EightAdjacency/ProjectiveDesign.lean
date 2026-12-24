/- GID: D5/S3/Combinatorics/Graph/Distances/EightAdjacency/ProjectiveDesign
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/EightAdjacency/ProjectiveDesign
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Projective sublines partition the triples of the projective line. -/

module

public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Projective subline designs -/

@[expose] public section

set_option autoImplicit false

open Matrix OnePoint

namespace D5.S3.Combinatorics.Graph.Distances.EightAdjacency

variable {K : Type*} [Field K] [DecidableEq K]

private theorem normalizeTriple {x y z : OnePoint K}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ g : GL (Fin 2) K, g • x = ∞ ∧ g • y = ((0 : K) : OnePoint K) ∧
      g • z = ((1 : K) : OnePoint K) := by
  have moveInfinity (x : OnePoint K) : ∃ g : GL (Fin 2) K, g • x = ∞ := by
    cases x with
    | infty => exact ⟨1, one_smul _ _⟩
    | coe a =>
      let g : GL (Fin 2) K := GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, -a]
        (by simp [det_fin_two])
      refine ⟨g, ?_⟩
      rw [smul_some_eq_ite]
      have he : g 1 0 * a + g 1 1 = 0 := by change 1 * a + -a = 0; simp
      simp [he]
  obtain ⟨g, hg⟩ := moveInfinity x
  have finitePoint (p : OnePoint K) (hp : p ≠ x) : ∃ a : K, g • p = (a : OnePoint K) := by
    cases e : g • p with
    | infty => exact (hp ((MulAction.toPerm g).injective (e.trans hg.symm))).elim
    | coe a => exact ⟨a, rfl⟩
  obtain ⟨b, hb⟩ := finitePoint y hxy.symm
  obtain ⟨c, hc⟩ := finitePoint z hxz.symm
  have hbc : c - b ≠ 0 := sub_ne_zero.mpr fun e =>
    hyz ((MulAction.toPerm g).injective (hb.trans (e.symm ▸ hc.symm)))
  let h : GL (Fin 2) K := GeneralLinearGroup.mkOfDetNeZero !![1, -b; 0, c - b]
    (by simpa [det_fin_two] using hbc)
  refine ⟨h * g, ?_, ?_, ?_⟩
  · rw [mul_smul, hg, smul_infty_eq_self_iff]
    rfl
  · rw [mul_smul, hb, smul_some_eq_ite]
    change (if 0 * b + (c - b) = 0 then ∞ else
      ((1 * b + -b) / (0 * b + (c - b)) : K)) = ((0 : K) : OnePoint K)
    simp [hbc]
  · rw [mul_smul, hc, smul_some_eq_ite]
    change (if 0 * c + (c - b) = 0 then ∞ else
      ((1 * c + -b) / (0 * c + (c - b)) : K)) = ((1 : K) : OnePoint K)
    simp [← sub_eq_add_neg, hbc]

private theorem moveTriple {x y z : OnePoint K}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ g : GL (Fin 2) K, g • (∞ : OnePoint K) = x ∧
      g • ((0 : K) : OnePoint K) = y ∧ g • ((1 : K) : OnePoint K) = z := by
  obtain ⟨g, hx, hy, hz⟩ := normalizeTriple hxy hxz hyz
  exact ⟨g⁻¹, by rw [← hx, inv_smul_smul], by rw [← hy, inv_smul_smul],
    by rw [← hz, inv_smul_smul]⟩

private theorem fixedTriple {g : GL (Fin 2) K}
    (hinf : g • (∞ : OnePoint K) = ∞)
    (hzero : g • ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K))
    (hone : g • ((1 : K) : OnePoint K) = ((1 : K) : OnePoint K))
    (p : OnePoint K) : g • p = p := by
  have hlo := smul_infty_eq_self_iff.mp hinf
  have hdiag : g 0 0 * g 1 1 ≠ 0 := by
    simpa [det_fin_two, hlo] using g.det_ne_zero
  have hn := right_ne_zero_of_mul hdiag
  have hhi : g 0 1 = 0 := by
    simpa [smul_some_eq_ite, hlo, hn, div_eq_zero_iff] using hzero
  have he : g 0 0 = g 1 1 := by
    have h := hone
    rw [smul_some_eq_ite] at h
    simpa [hlo, hhi, hn, div_eq_iff hn] using h
  cases p with
  | infty => exact hinf
  | coe a =>
    rw [smul_some_eq_ite]
    simp [hlo, hhi, hn, he, mul_div_cancel_left₀]

private theorem agreeOfTriple {g h : GL (Fin 2) K}
    (hinf : g • (∞ : OnePoint K) = h • (∞ : OnePoint K))
    (hzero : g • ((0 : K) : OnePoint K) = h • ((0 : K) : OnePoint K))
    (hone : g • ((1 : K) : OnePoint K) = h • ((1 : K) : OnePoint K))
    (p : OnePoint K) : g • p = h • p := by
  have fix {t : OnePoint K} (ht : g • t = h • t) : (h⁻¹ * g) • t = t := by
    rw [mul_smul, ht, inv_smul_smul]
  have hp := fixedTriple (fix hinf) (fix hzero) (fix hone) p
  rw [mul_smul] at hp
  exact (MulAction.toPerm h⁻¹).injective (hp.trans (inv_smul_smul h p).symm)

variable {F : Type*} [Field F] [DecidableEq F] [Fintype F] [Fintype K]

local instance : DecidableEq (OnePoint K) := inferInstanceAs (DecidableEq (Option K))

private def subline (f : F →+* K) (g : GL (Fin 2) K) : Finset (OnePoint K) :=
  Finset.univ.image fun p : OnePoint F => g • p.map f

omit [DecidableEq F] [Fintype K] in
private theorem card_subline (f : F →+* K) (g : GL (Fin 2) K) :
    (subline f g).card = Fintype.card F + 1 := by
  rw [subline, Finset.card_image_of_injective]
  · exact Fintype.card_option
  · intro x y h
    have e := (MulAction.toPerm g).injective h
    cases x <;> cases y <;> simp_all [f.injective.eq_iff]

omit [Fintype K] [DecidableEq F] in
private theorem subline_eq_of_triple (f : F →+* K) {g h : GL (Fin 2) K}
    {x y z : OnePoint K} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hg : g • (∞ : OnePoint K) = x ∧ g • ((0 : K) : OnePoint K) = y ∧
      g • ((1 : K) : OnePoint K) = z)
    (hx : x ∈ subline f h) (hy : y ∈ subline f h) (hz : z ∈ subline f h) :
    subline f h = subline f g := by
  classical
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hy
  obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hz
  have distinct {s t : OnePoint F} {u v : OnePoint K}
      (hs : h • s.map f = u) (ht : h • t.map f = v) (hne : u ≠ v) : s ≠ t := by
    rintro rfl
    exact hne (hs.symm.trans ht)
  obtain ⟨j, hja, hjb, hjc⟩ := moveTriple (distinct ha hb hxy) (distinct ha hc hxz)
    (distinct hb hc hyz)
  have action (p : OnePoint F) : (h * j.map f) • p.map f = h • (j • p).map f := by
    rw [mul_smul, OnePoint.map_smul]
  have agree (p : OnePoint K) : (h * j.map f) • p = g • p := by
    apply agreeOfTriple
    · simpa [hja, ha, hg.1] using action ∞
    · simpa [hjb, hb, hg.2.1] using action ((0 : F) : OnePoint F)
    · simpa [hjc, hc, hg.2.2] using action ((1 : F) : OnePoint F)
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hp
    refine Finset.mem_image.mpr ⟨j⁻¹ • t, Finset.mem_univ _, ?_⟩
    rw [← agree, action, smul_inv_smul, ht]
  · rw [card_subline, card_subline]

omit [DecidableEq F] [DecidableEq K] in
/-- The projective sublines attached to a finite subfield partition the triples of the
ambient projective line. -/
theorem exists_projective_design (f : F →+* K) :
    ∃ B : Finset (Finset (OnePoint K)),
      (∀ b ∈ B, b.card = Fintype.card F + 1) ∧
      (∀ t : Finset (OnePoint K), t.card = 3 → ∃! b, b ∈ B ∧ t ⊆ b) ∧
      (Fintype.card F + 1).choose 3 * B.card = (Fintype.card K + 1).choose 3 := by
  classical
  let B : Finset (Finset (OnePoint K)) := Finset.univ.filter (fun b => ∃ g, subline f g = b)
  have hB {b : Finset (OnePoint K)} : b ∈ B ↔ ∃ g, subline f g = b := by simp [B]
  have cardB (b : Finset (OnePoint K)) (hb : b ∈ B) : b.card = Fintype.card F + 1 := by
    obtain ⟨g, rfl⟩ := hB.mp hb
    exact card_subline f g
  have cover (t : Finset (OnePoint K)) (ht : t.card = 3) :
      ∃! b, b ∈ B ∧ t ⊆ b := by
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp ht
    obtain ⟨g, hg⟩ := moveTriple hxy hxz hyz
    have mem (p : OnePoint F) : g • p.map f ∈ subline f g :=
      Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
    have hx : x ∈ subline f g := by simpa [hg.1] using mem ∞
    have hy : y ∈ subline f g := by simpa [hg.2.1] using mem ((0 : F) : OnePoint F)
    have hz : z ∈ subline f g := by simpa [hg.2.2] using mem ((1 : F) : OnePoint F)
    refine ⟨subline f g, ⟨hB.mpr ⟨g, rfl⟩, by simp [Finset.insert_subset_iff, hx, hy, hz]⟩, ?_⟩
    rintro b ⟨hb, ht⟩
    obtain ⟨h, rfl⟩ := hB.mp hb
    exact subline_eq_of_triple f hxy hxz hyz hg
      (ht (by simp)) (ht (by simp)) (ht (by simp))
  refine ⟨B, cardB, cover, ?_⟩
  let T := (Finset.univ : Finset (OnePoint K)).powersetCard 3
  have hcount : (B.sigma fun b => b.powersetCard 3).card = T.card := by
    apply Finset.card_bij (fun p _ => p.2)
    · intro p hp
      have ht := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp).2).2
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ht⟩
    · rintro ⟨b, t⟩ hb ⟨c, u⟩ hc e
      change t = u at e
      subst u
      obtain ⟨hb, htt⟩ := Finset.mem_sigma.mp hb
      obtain ⟨hc, htc⟩ := Finset.mem_sigma.mp hc
      obtain ⟨_, _, unique⟩ := cover t (Finset.mem_powersetCard.mp htt).2
      have e := (unique b ⟨hb, (Finset.mem_powersetCard.mp htt).1⟩).trans
        (unique c ⟨hc, (Finset.mem_powersetCard.mp htc).1⟩).symm
      subst c
      rfl
    · intro t ht
      obtain ⟨b, ⟨hb, hsub⟩, _⟩ := cover t (Finset.mem_powersetCard.mp ht).2
      refine ⟨⟨b, t⟩, Finset.mem_sigma.mpr ⟨hb, ?_⟩, rfl⟩
      exact Finset.mem_powersetCard.mpr ⟨hsub, (Finset.mem_powersetCard.mp ht).2⟩
  rw [Finset.card_sigma, Finset.sum_const_nat (fun b hb => by
    rw [Finset.card_powersetCard, cardB b hb])] at hcount
  rw [show Fintype.card K + 1 = Fintype.card (OnePoint K) from Fintype.card_option.symm]
  simpa [T, Finset.card_powersetCard, Nat.mul_comm] using hcount

end D5.S3.Combinatorics.Graph.Distances.EightAdjacency
