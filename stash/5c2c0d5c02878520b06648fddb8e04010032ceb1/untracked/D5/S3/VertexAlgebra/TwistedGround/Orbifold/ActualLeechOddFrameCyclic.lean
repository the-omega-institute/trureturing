/- GID: D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameCyclic
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameCyclic
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Irreducibility of actual Leech odd cyclic representations of the signed frame. -/

import D5.S3.VertexAlgebra.TwistedGround.Orbifold.ActualLeechOddFramePrimaries

/-! The negative descendants of a nonzero joint highest vector form an
irreducible representation of the 48 signed frame axes on the actual odd
Leech twisted sector. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace D5.S3.VertexAlgebra.TwistedGround.Orbifold.ActualLeechOddFrameCyclic

open scoped InnerProductSpace
open ActualLeechHyperbolic (leechData leech_spec)
open ActualLeechIsingFrame (AxisIndex sign)
open ActualLeechNormFourFrame (charge charge_norm)
open ActualLeechOddFrameGeneration
open ActualLeechOddFramePrimaries
  (negativeAxisWord negativeAxisWordSpan exists_oddGrade_sum exists_finite_joint_primaries)
open FixedSourceIsing (odd_virasoro)
open LatticeHalfFockTensorHermitian (tensorForm)
open Module.End (mem_eigenspace_iff)

attribute [local instance] ActualLeechOddFrameGeneration.instAddCommGroupOdd
  ActualLeechOddFrameGeneration.instModuleComplexOdd

local instance : NormedAddCommGroup Odd := oddInnerCore.toNormedAddCommGroup
local instance : InnerProductSpace ℂ Odd := InnerProductSpace.ofCore oddInnerCore.toCore

/-- The span of the actual negative-axis words on one seed, including the empty word. -/
def cyclicSpan (u : Odd) : Submodule ℂ Odd :=
  Submodule.span ℂ (Set.range fun w => negativeAxisWord w u)

private theorem seed_mem_cyclicSpan (u : Odd) : u ∈ cyclicSpan u :=
  Submodule.subset_span ⟨[], rfl⟩

private theorem negative_preserves_cyclicSpan (u : Odd) (p : AxisIndex) (n : ℕ+)
    {x : Odd} (hx : x ∈ cyclicSpan u) : oddMode p (-(n.val : ℤ)) x ∈ cyclicSpan u := by
  have h : cyclicSpan u ≤ (cyclicSpan u).comap (oddMode p (-(n.val : ℤ))) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    exact Submodule.subset_span ⟨(p, n) :: w, rfl⟩
  exact h hx

private theorem virasoro_apply (p : AxisIndex) (m n : ℤ) (x : Odd) :
    oddMode p m (oddMode p n x) - oddMode p n (oddMode p m x) =
      ((m : ℂ) - (n : ℂ)) • oddMode p (m + n) x +
        (if m + n = 0 then (((m : ℂ)^3 - (m : ℂ)) / 24) • x else 0) := by
  have h := LinearMap.congr_fun (odd_virasoro _ _ (charge p.1) (sign p.2)
    (charge_norm p.1) (sign_sq p.2) m n) x
  by_cases hzero : m + n = 0 <;>
    simpa only [oddMode, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      Module.End.mul_apply, Module.End.one_apply, LinearMap.zero_apply,
      hzero, ite_true, ite_false] using h

/-- All integer signed frame modes preserve the cyclic span of a joint highest vector. -/
theorem oddMode_mem_cyclicSpan {u : Odd} {h : AxisIndex → ℂ}
    (hzero : ∀ p, oddMode p 0 u = h p • u)
    (hpos : ∀ (p : AxisIndex) (n : ℤ), 0 < n → oddMode p n u = 0)
    (p : AxisIndex) (m : ℤ) {x : Odd} (hx : x ∈ cyclicSpan u) :
    oddMode p m x ∈ cyclicSpan u := by
  have neg (q : AxisIndex) (k : ℤ) (hk : k < 0) {y : Odd} (hy : y ∈ cyclicSpan u) :
      oddMode q k y ∈ cyclicSpan u := by
    let n : ℕ+ := ⟨(-k).toNat, by omega⟩
    have heq : -(n.val : ℤ) = k := by dsimp [n]; omega
    rw [← heq]
    exact negative_preserves_cyclicSpan u q n hy
  by_cases hm : m < 0
  · exact neg p m hm hx
  have onWord (w : List (AxisIndex × ℕ+)) (q : AxisIndex) (k : ℤ) (hk : 0 ≤ k) :
      oddMode q k (negativeAxisWord w u) ∈ cyclicSpan u := by
    induction w generalizing q k with
    | nil =>
      change oddMode q k u ∈ cyclicSpan u
      rcases eq_or_lt_of_le hk with rfl | hk
      · rw [hzero]
        exact (cyclicSpan u).smul_mem _ (seed_mem_cyclicSpan u)
      · rw [hpos q k hk]
        exact (cyclicSpan u).zero_mem
    | cons letter w ih =>
      obtain ⟨r, n⟩ := letter
      let j : ℤ := -(n.val : ℤ)
      let y := negativeAxisWord w u
      change oddMode q k (oddMode r j y) ∈ cyclicSpan u
      by_cases hqr : q = r
      · subst r
        have hy : y ∈ cyclicSpan u := Submodule.subset_span ⟨w, rfl⟩
        have hshift : oddMode q (k + j) y ∈ cyclicSpan u := by
          by_cases hkj : k + j < 0
          · exact neg q _ hkj hy
          · exact ih q (k + j) (le_of_not_gt hkj)
        have hcentral :
            (if k + j = 0 then (((k : ℂ)^3 - (k : ℂ)) / 24) • y else 0) ∈
              cyclicSpan u := by
          split_ifs
          · exact (cyclicSpan u).smul_mem _ hy
          · exact (cyclicSpan u).zero_mem
        rw [sub_eq_iff_eq_add.mp (virasoro_apply q k j y)]
        exact (cyclicSpan u).add_mem
          ((cyclicSpan u).add_mem ((cyclicSpan u).smul_mem _ hshift) hcentral)
          (negative_preserves_cyclicSpan u q n (ih q k hk))
      · rw [oddMode_commute hqr]
        exact negative_preserves_cyclicSpan u r n (ih q k hk)
  have h : cyclicSpan u ≤ (cyclicSpan u).comap (oddMode p m) :=
    Submodule.span_le.mpr (by rintro _ ⟨w, rfl⟩; exact onWord w p m (le_of_not_gt hm))
  exact h hx

/-- The actual signed frame mode acting on the cyclic representation. -/
def cyclicMode {u : Odd} {h : AxisIndex → ℂ}
    (hzero : ∀ p, oddMode p 0 u = h p • u)
    (hpos : ∀ (p : AxisIndex) (n : ℤ), 0 < n → oddMode p n u = 0)
    (p : AxisIndex) (m : ℤ) : Module.End ℂ (cyclicSpan u) :=
  ((oddMode p m).domRestrict (cyclicSpan u)).codRestrict (cyclicSpan u) fun x =>
    oddMode_mem_cyclicSpan hzero hpos p m x.property

private def frameEnergy : Module.End ℂ Odd := ∑ p : AxisIndex, oddMode p 0

private def gradeEnergy (N : ℕ) : ℂ := 3 / 2 + (N : ℂ) / 2

private theorem gradeEnergy_injective : Function.Injective gradeEnergy := by
  intro N M heq
  have hc : (N : ℂ) = (M : ℂ) := by
    unfold gradeEnergy at heq
    linear_combination 2 * heq
  exact_mod_cast hc

private theorem grade_energy {N : ℕ} {x : Odd} (hx : x ∈ oddGrade N) :
    frameEnergy x = gradeEnergy N • x := by
  change (∑ p : AxisIndex, oddMode p 0) x = _
  rw [LinearMap.sum_apply]
  exact Subtype.ext ((odd_zero_sum x).trans (mem_oddGrade.mp hx))

-- The quotient by a zero-mode invariant subspace still has distinct energy
-- eigenspaces. A finite grade sum in the subspace therefore has each term in it.
private theorem grade_components_mem (W : Submodule ℂ Odd)
    (hstable : ∀ p (x : Odd), x ∈ W → oddMode p 0 x ∈ W)
    (grades : Finset ℕ) (component : ℕ → Odd)
    (hgrade : ∀ N, component N ∈ oddGrade N)
    (hsum : (∑ N ∈ grades, component N) ∈ W) :
    ∀ N ∈ grades, component N ∈ W := by
  have henergy : W ≤ W.comap frameEnergy := by
    intro x hx
    change (∑ p : AxisIndex, oddMode p 0) x ∈ W
    rw [LinearMap.sum_apply]
    exact W.sum_mem fun p _ => hstable p x hx
  let induced : Module.End ℂ (Odd ⧸ W) := W.mapQ W frameEnergy henergy
  have heigen (N : ℕ) :
      W.mkQ (component N) ∈ induced.eigenspace (gradeEnergy N) := by
    apply mem_eigenspace_iff.mpr
    change W.mkQ (frameEnergy (component N)) = _
    rw [grade_energy (hgrade N), map_smul]
  have hsum_zero : (∑ N ∈ grades, W.mkQ (component N)) = 0 := by
    rw [← map_sum, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact hsum
  have hind := induced.eigenspaces_iSupIndep.comp gradeEnergy_injective
  have hcomponents := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hind
    grades (fun N => W.mkQ (component N)) (fun N _ => heigen N) hsum_zero
  intro N hN
  rw [← Submodule.ker_mkQ W, LinearMap.mem_ker]
  exact hcomponents N hN

private theorem exists_lowest_highest (W : Submodule ℂ Odd) {u : Odd}
    (hu : u ∈ W) (hne : u ≠ 0)
    (hstable : ∀ (p : AxisIndex) (n : ℤ) (x : Odd), x ∈ W → oddMode p n x ∈ W) :
    ∃ (N : ℕ) (v : Odd), v ∈ W ∧ v ∈ highestGrade N ∧ v ≠ 0 := by
  classical
  obtain ⟨grades, component, hgrade, hsum⟩ := exists_oddGrade_sum u
  have hW := grade_components_mem W (fun p => hstable p 0) grades component hgrade
    (hsum ▸ hu)
  let P (N : ℕ) := ∃ v ∈ W, v ∈ oddGrade N ∧ v ≠ 0
  have hP : ∃ N, P N := by
    have hnonzero : ∃ N ∈ grades, component N ≠ 0 := by
      by_contra! hz
      apply hne
      rw [← hsum]
      exact Finset.sum_eq_zero hz
    obtain ⟨N, hN, hz⟩ := hnonzero
    exact ⟨N, component N, hW N hN, hgrade N, hz⟩
  obtain ⟨v, hvW, hvG, hv⟩ := Nat.find_spec hP
  refine ⟨Nat.find hP, v, hvW, mem_highestGrade.mpr ⟨hvG, ?_⟩, hv⟩
  intro p n hn
  let k : ℕ := n.toNat
  have hk : (k : ℤ) = n := Int.toNat_of_nonneg hn.le
  rw [← hk]
  by_cases hle : 2 * k ≤ Nat.find hP
  · by_contra hz
    have hlower := oddMode_lower p k _ v hvG hle
    have hmin := Nat.find_min' hP ⟨_, hstable p k v hvW, hlower, hz⟩
    omega
  · exact oddMode_lower_eq_zero p k _ v hvG (lt_of_not_ge hle)

private theorem inner_negative_eq_zero {v : Odd}
    (hv : ∀ (p : AxisIndex) (n : ℤ), 0 < n → oddMode p n v = 0)
    (p : AxisIndex) (n : ℕ+) (y : Odd) :
    ⟪v, oddMode p (-(n.val : ℤ)) y⟫_ℂ = 0 := by
  rw [← oddMode_adjoint, hv p n (by exact_mod_cast n.property), inner_zero_left]

private theorem sup_cyclicSpan_eq_wordSpan (S : Finset Odd) :
    S.sup cyclicSpan = negativeAxisWordSpan S := by
  apply le_antisymm
  · apply Finset.sup_le_iff.mpr
    intro u hu
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    exact Submodule.subset_span ⟨u, hu, w, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, w, rfl⟩
    exact (Finset.le_sup (f := cyclicSpan) hu : cyclicSpan u ≤ S.sup cyclicSpan)
      (Submodule.subset_span ⟨w, rfl⟩)

private theorem highest_mem_seedSpan (S : Finset Odd) {v : Odd}
    (hS : ∀ u ∈ S, ∀ (p : AxisIndex) (n : ℤ), 0 < n → oddMode p n u = 0)
    (hv : v ∈ negativeAxisWordSpan S)
    (hvpos : ∀ (p : AxisIndex) (n : ℤ), 0 < n → oddMode p n v = 0) :
    v ∈ Submodule.span ℂ (S : Set Odd) := by
  let seeds := Submodule.span ℂ (S : Set Odd)
  let desc : Submodule ℂ Odd := Submodule.span ℂ
    {x | ∃ u ∈ S, ∃ (p : AxisIndex) (n : ℕ+) (w : List (AxisIndex × ℕ+)),
      negativeAxisWord ((p, n) :: w) u = x}
  have hle : negativeAxisWordSpan S ≤ seeds ⊔ desc := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, w, rfl⟩
    cases w with
    | nil => exact Submodule.mem_sup_left (Submodule.subset_span hu)
    | cons letter w =>
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨u, hu, letter.1, letter.2, w, rfl⟩)
  obtain ⟨a, ha, d, hd, had⟩ := Submodule.mem_sup.mp (hle hv)
  have hdpos (p : AxisIndex) (n : ℤ) (hn : 0 < n) : oddMode p n d = 0 := by
    have hker : seeds ≤ (oddMode p n).ker := Submodule.span_le.mpr
      (fun u hu => LinearMap.mem_ker.mpr (hS u hu p n hn))
    have h := congrArg (oddMode p n) had
    simpa only [map_add, LinearMap.mem_ker.mp (hker ha), hvpos p n hn, zero_add] using h
  have horth : desc ≤ (Submodule.span ℂ {d})ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, p, n, w, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (inner_negative_eq_zero hdpos p n _)
  have hself := Submodule.inner_right_of_mem_orthogonal
    (Submodule.mem_span_singleton_self d) (horth hd)
  rw [inner_self_eq_zero.mp hself, add_zero] at had
  exact had ▸ ha

/-- In a negative-mode cyclic span, the simultaneous positive-mode kernel is the seed line. -/
theorem highest_mem_seedLine {u v : Odd}
    (hu : ∀ (p : AxisIndex) (n : ℤ), 0 < n → oddMode p n u = 0)
    (hv : v ∈ cyclicSpan u)
    (hvpos : ∀ (p : AxisIndex) (n : ℤ), 0 < n → oddMode p n v = 0) :
    v ∈ Submodule.span ℂ {u} := by
  have hspan : negativeAxisWordSpan {u} = cyclicSpan u :=
    (sup_cyclicSpan_eq_wordSpan {u}).symm.trans Finset.sup_singleton
  have hv' : v ∈ negativeAxisWordSpan {u} := by rw [hspan]; exact hv
  simpa only [Finset.coe_singleton] using highest_mem_seedSpan {u}
    (fun w hw => (Finset.mem_singleton.mp hw).symm ▸ hu) hv' hvpos

private theorem stable_eq_bot_or_eq_cyclicSpan {u : Odd}
    (hpos : ∀ (p : AxisIndex) (n : ℤ), 0 < n → oddMode p n u = 0)
    (W : Submodule ℂ Odd) (hW : W ≤ cyclicSpan u)
    (hmode : ∀ (p : AxisIndex) (n : ℤ) (x : Odd), x ∈ W → oddMode p n x ∈ W) :
    W = ⊥ ∨ W = cyclicSpan u := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨x, hx, hxne⟩ := W.ne_bot_iff.mp hbot
  obtain ⟨_, v, hvW, hvhigh, hvne⟩ := exists_lowest_highest W hx hxne hmode
  have hvline := highest_mem_seedLine hpos (hW hvW) (mem_highestGrade.mp hvhigh).2
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hvline
  have hcn : c ≠ 0 := by
    intro hz
    exact hvne (by rw [← hc, hz, zero_smul])
  have huW : u ∈ W := by
    have hm := W.smul_mem c⁻¹ hvW
    rwa [← hc, smul_smul, inv_mul_cancel₀ hcn, one_smul] at hm
  refine le_antisymm hW (Submodule.span_le.mpr ?_)
  rintro _ ⟨w, rfl⟩
  induction w with
  | nil => exact huW
  | cons letter w ih => exact hmode letter.1 (-(letter.2.val : ℤ)) _ ih

/-- The actual cyclic representation of a nonzero joint highest vector is
nontrivial and has no proper nonzero subspace invariant under the signed frame modes. -/
theorem cyclic_irreducible {u : Odd} {h : AxisIndex → ℂ}
    (hne : u ≠ 0)
    (hzero : ∀ p, oddMode p 0 u = h p • u)
    (hpos : ∀ (p : AxisIndex) (n : ℤ), 0 < n → oddMode p n u = 0) :
    Nontrivial (cyclicSpan u) ∧
      ∀ U : Submodule ℂ (cyclicSpan u),
        (∀ (p : AxisIndex) (n : ℤ) (x : cyclicSpan u), x ∈ U →
          cyclicMode hzero hpos p n x ∈ U) → U = ⊥ ∨ U = ⊤ := by
  refine ⟨⟨⟨⟨u, seed_mem_cyclicSpan u⟩, 0, fun hz => hne (congrArg Subtype.val hz)⟩⟩, ?_⟩
  intro U hstable
  let W : Submodule ℂ Odd := U.map (cyclicSpan u).subtype
  have hW : W ≤ cyclicSpan u := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hmode (p : AxisIndex) (n : ℤ) (x : Odd) (hx : x ∈ W) : oddMode p n x ∈ W := by
    obtain ⟨x, hx, rfl⟩ := hx
    exact ⟨cyclicMode hzero hpos p n x, hstable p n x hx, rfl⟩
  rcases stable_eq_bot_or_eq_cyclicSpan hpos W hW hmode with hbot | htop
  · left
    rw [Submodule.eq_bot_iff]
    intro x hx
    apply Subtype.ext
    change x.val = (0 : Odd)
    have hxW : x.val ∈ W := ⟨x, hx, rfl⟩
    simpa only [hbot, Submodule.mem_bot] using hxW
  · right
    apply top_unique
    intro x _
    have hxW : x.val ∈ W := by rw [htop]; exact x.property
    obtain ⟨y, hy, heq⟩ := hxW
    exact (Subtype.ext heq : y = x) ▸ hy

/-- Orthogonal highest seeds generate orthogonal cyclic representations for the
actual positive tensor Hermitian form. -/
theorem cyclicSpans_orthogonal {u v : Odd} {h : AxisIndex → ℂ}
    (hupos : ∀ (p : AxisIndex) (n : ℤ), 0 < n → oddMode p n u = 0)
    (hvzero : ∀ p, oddMode p 0 v = h p • v)
    (hvpos : ∀ (p : AxisIndex) (n : ℤ), 0 < n → oddMode p n v = 0)
    (huv : tensorForm leechData leech_spec.2.1 u.val v.val = 0)
    {x y : Odd} (hx : x ∈ cyclicSpan u) (hy : y ∈ cyclicSpan v) :
    tensorForm leechData leech_spec.2.1 x.val y.val = 0 := by
  have hseed : cyclicSpan v ≤ (Submodule.span ℂ {u})ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    cases w with
    | nil => exact huv
    | cons letter w => exact inner_negative_eq_zero hupos letter.1 letter.2 _
  have hspan : cyclicSpan u ≤ (cyclicSpan v)ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    apply (Submodule.mem_orthogonal' _ _).mpr
    induction w with
    | nil =>
      intro z hz
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hseed hz)
    | cons letter w ih =>
      intro z hz
      change ⟪oddMode letter.1 (-(letter.2.val : ℤ)) (negativeAxisWord w u), z⟫_ℂ = 0
      rw [oddMode_adjoint, neg_neg]
      exact ih _ (oddMode_mem_cyclicSpan hvzero hvpos letter.1 _ hz)
  exact Submodule.inner_left_of_mem_orthogonal hy (hspan hx)

/-- The actual odd twisted sector is the internal direct sum of the cyclic
representations generated by a finite basis of joint Ising primaries. -/
theorem exists_finite_primary_cyclic_decomposition :
    ∃ (S : Finset Odd) (weight : ↥(S : Set Odd) → AxisIndex → ℂ),
      LinearIndepOn ℂ id (S : Set Odd) ∧
      Submodule.span ℂ (S : Set Odd) = (⨆ N : Fin 46, highestGrade N) ∧
      (∀ x : ↥(S : Set Odd), ∃ N : Fin 46, x.val ∈ oddGrade N ∧
        (∀ p : AxisIndex, oddMode p 0 x.val = weight x p • x.val ∧
          (weight x p = 0 ∨ weight x p = 1 / 2 ∨ weight x p = 1 / 16)) ∧
        (∀ (p : AxisIndex) (n : ℤ), 0 < n → oddMode p n x.val = 0)) ∧
      iSupIndep (fun x : ↥(S : Set Odd) => cyclicSpan x.val) ∧
      (⨆ x : ↥(S : Set Odd), cyclicSpan x.val) = ⊤ := by
  classical
  obtain ⟨S, weight, hli, hspan, hprimary, htop⟩ := exists_finite_joint_primaries
  have hzero (u : Odd) (hu : u ∈ S) (p : AxisIndex) :
      oddMode p 0 u = weight ⟨u, hu⟩ p • u := by
    obtain ⟨_, _, hz, _⟩ := hprimary ⟨u, hu⟩
    exact (hz p).1
  have hpos (u : Odd) (hu : u ∈ S) (p : AxisIndex) (n : ℤ) (hn : 0 < n) :
      oddMode p n u = 0 := by
    obtain ⟨_, _, _, hp⟩ := hprimary ⟨u, hu⟩
    exact hp p n hn
  have hstable (T : Finset Odd) (hT : T ⊆ S) (p : AxisIndex) (n : ℤ) :
      T.sup cyclicSpan ≤ (T.sup cyclicSpan).comap (oddMode p n) := by
    apply Finset.sup_le_iff.mpr
    intro u hu x hx
    exact (Finset.le_sup (f := cyclicSpan) hu : cyclicSpan u ≤ T.sup cyclicSpan)
      (oddMode_mem_cyclicSpan (hzero u (hT hu)) (hpos u (hT hu)) p n hx)
  have hIndep : S.SupIndep cyclicSpan := by
    apply Finset.supIndep_iff_disjoint_erase.mpr
    intro u hu
    let T := S.erase u
    let W := cyclicSpan u ⊓ T.sup cyclicSpan
    have hT : T ⊆ S := Finset.erase_subset _ _
    change Disjoint (cyclicSpan u) (T.sup cyclicSpan)
    rw [disjoint_iff]
    change W = ⊥
    have hWstable (p : AxisIndex) (n : ℤ) (x : Odd) (hx : x ∈ W) : oddMode p n x ∈ W :=
      ⟨oddMode_mem_cyclicSpan (hzero u hu) (hpos u hu) p n hx.1,
        hstable T hT p n hx.2⟩
    rcases stable_eq_bot_or_eq_cyclicSpan (hpos u hu) W inf_le_left hWstable with hbot | hfull
    · exact hbot
    · have huW : u ∈ W := hfull ▸ seed_mem_cyclicSpan u
      have huSpan : u ∈ negativeAxisWordSpan T := sup_cyclicSpan_eq_wordSpan T ▸ huW.2
      have hbad := highest_mem_seedSpan T (fun v hv => hpos v (hT hv)) huSpan (hpos u hu)
      exact (hli.notMem_span hu
        (by simpa only [T, Finset.coe_erase, id_eq, Set.image_id'] using hbad)).elim
  refine ⟨S, weight, hli, hspan, hprimary, hIndep.independent, ?_⟩
  rw [iSup_subtype]
  change (⨆ (u : Odd) (_ : u ∈ S), cyclicSpan u) = ⊤
  rw [← Finset.sup_eq_iSup, sup_cyclicSpan_eq_wordSpan, htop]

#print axioms oddMode_mem_cyclicSpan
#print axioms highest_mem_seedLine
#print axioms cyclic_irreducible
#print axioms cyclicSpans_orthogonal
#print axioms exists_finite_primary_cyclic_decomposition

end D5.S3.VertexAlgebra.TwistedGround.Orbifold.ActualLeechOddFrameCyclic
