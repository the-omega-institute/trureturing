/- GID: D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SignCharacters
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/VisibleDimension/SignCharacters
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Transitive symmetry on 2^r m points bounds the visible dimension by 2^(r-1) (m+1). -/

import Batteries.Tactic.OpenPrivate
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.Tactic
import D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition

/-!
# Sign characters and the bound on the visible dimension

Let a group `G` act transitively on a finite set `X` and let `K` be a real symmetric matrix that is
invariant under `G`.  The eigenspace of a simple eigenvalue is a line, `G` acts on it by signs, and
the signs form a homomorphism `G → {1,-1}` that is trivial on every point stabiliser.  Different
simple eigenvalues give different homomorphisms.  These homomorphisms form an elementary abelian
`2`-group whose order `2^k` is the index of their common kernel, so `2^k` divides `|X|`.

All other eigenvalues have multiplicity at least two.  Counting dimensions bounds the number of
distinct eigenvalues, which is the visible dimension of every vertex, by `(|X| + 2^k) / 2`.
-/

set_option autoImplicit false

open scoped Matrix InnerProductSpace
open Module

namespace D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SignCharacters

open SpectralDecomposition

open private mem_spectrum_iff mem_spectrum_iff_mult finite_spectrum toPerm_mem permOp_mem
  permOp_apply sum_mult from
  D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The set of simple eigenvalues. -/
def simpleEigenvalues (K : Matrix X X ℝ) : Set ℝ := {μ | mult K μ = 1}

private theorem units_cast_inj {a b : ℤˣ} (h : ((a : ℤ) : ℝ) = ((b : ℤ) : ℝ)) : a = b :=
  Units.ext (Int.cast_injective h)

private theorem units_cast_ne_zero (a : ℤˣ) : ((a : ℤ) : ℝ) ≠ 0 := by
  rcases Int.units_eq_one_or a with h | h <;> simp [h]

section SignChars

variable (G : Type*) [Group G] (Y : Type*) [MulAction G Y]

/-- The homomorphisms `G → {1,-1}` that are trivial on every point stabiliser. -/
def signChars : Subgroup (G →* ℤˣ) where
  carrier := {χ | ∀ (y : Y) (g : G), g • y = y → χ g = 1}
  mul_mem' {a b} ha hb y g h := by simp [ha y g h, hb y g h]
  one_mem' y g _ := rfl
  inv_mem' {a} ha y g h := by simp [ha y g h]

/-- The common kernel of all sign characters. -/
def signKernel : Subgroup G where
  carrier := {g | ∀ χ ∈ signChars G Y, χ g = 1}
  mul_mem' {a b} ha hb χ h := by simp [ha χ h, hb χ h]
  one_mem' := fun χ _ => map_one χ
  inv_mem' {a} ha χ h := by simp [ha χ h]

private instance signKernel_normal : (signKernel G Y).Normal where
  conj_mem n hn g := fun χ hχ => by simp [hn χ hχ]

private theorem stabilizer_le_signKernel (y : Y) : MulAction.stabilizer G y ≤ signKernel G Y :=
  fun g hg _ hχ => hχ y g hg

private theorem hasEnough_int {n : ℕ} (hn : n ∣ 2) : HasEnoughRootsOfUnity ℤ n := by
  have : HasEnoughRootsOfUnity ℤ 2 :=
    ⟨⟨-1, IsPrimitiveRoot.neg_one 0 (by decide)⟩, inferInstance⟩
  exact HasEnoughRootsOfUnity.of_dvd ℤ hn

private theorem finiteIndex_signKernel [Finite Y] [Nonempty Y] :
    (signKernel G Y).FiniteIndex := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  have : (MulAction.stabilizer G y).FiniteIndex := ⟨by
    rw [MulAction.index_stabilizer]
    exact ((Set.ncard_pos (Set.toFinite _)).2 (MulAction.nonempty_orbit y)).ne'⟩
  exact Subgroup.finiteIndex_of_le (stabilizer_le_signKernel G Y y)

private theorem sq_mem_signKernel (g : G) : g ^ 2 ∈ signKernel G Y := fun χ _ => by
  rw [map_pow]; exact Int.units_sq _

/-- **The number of sign characters.**  Suppose that the common kernel of the homomorphisms
`G → {1,-1}` that are trivial on all point stabilisers has finite index, for example because some
orbit is finite.  The number of these homomorphisms is this index.  It is a power of two and divides
the size of every orbit, where an infinite orbit is given the size `0`. -/
theorem card_signChars [(signKernel G Y).FiniteIndex] :
    Nat.card (signChars G Y) = (signKernel G Y).index ∧
      (∃ k, Nat.card (signChars G Y) = 2 ^ k) ∧
      ∀ y : Y, Nat.card (signChars G Y) ∣ (MulAction.orbit G y).ncard := by
  classical
  set H := signKernel G Y
  have hf : H.FiniteIndex := inferInstance
  have hsq : ∀ q : G ⧸ H, q ^ 2 = 1 := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g => rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact sq_mem_signKernel G Y g
  let _ : CommGroup (G ⧸ H) :=
    { (inferInstance : Group (G ⧸ H)) with
      mul_comm := fun a b =>
        Commute.of_orderOf_dvd_two (fun g => orderOf_dvd_of_pow_eq_one (hsq g)) a b }
  have hfin : Finite (G ⧸ H) := inferInstance
  have hexp : Monoid.exponent (G ⧸ H) ∣ 2 := Monoid.exponent_dvd_of_forall_pow_eq_one hsq
  have := hasEnough_int hexp
  have e : signChars G Y ≃ (G ⧸ H →* ℤˣ) :=
    { toFun := fun χ => QuotientGroup.lift H χ.1 fun g hg => hg χ.1 χ.2
      invFun := fun ψ => ⟨ψ.comp (QuotientGroup.mk' H), fun y g hg => by
        have : (g : G ⧸ H) = 1 := (QuotientGroup.eq_one_iff g).2 (stabilizer_le_signKernel G Y y hg)
        simp [this]⟩
      left_inv := fun χ => by ext g; rfl
      right_inv := fun ψ => by
        apply QuotientGroup.monoidHom_ext; ext g; rfl }
  have hcard : Nat.card (signChars G Y) = Nat.card (G ⧸ H) := by
    rw [Nat.card_congr e]
    exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (G ⧸ H) ℤ
  refine ⟨hcard, ?_, ?_⟩
  · have hp : IsPGroup 2 (G ⧸ H) := fun q => ⟨1, by simpa using hsq q⟩
    obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := 2)).1 hp
    exact ⟨k, hcard.trans hk⟩
  · intro y
    rw [hcard, ← MulAction.index_stabilizer]
    exact Subgroup.index_dvd_of_le (stabilizer_le_signKernel G Y y)

private theorem finite_signChars [(signKernel G Y).FiniteIndex] : Finite (signChars G Y) := by
  apply Nat.finite_of_card_ne_zero
  rw [(card_signChars G Y).1]
  exact Subgroup.FiniteIndex.index_ne_zero

end SignChars

section Bound

variable {G : Type*} [Group G] [MulAction G X] [MulAction.IsPretransitive G X]

/-- A nonzero eigenvector of a simple eigenvalue is multiplied by signs, and the signs form a
homomorphism that is trivial on point stabilisers. -/
private theorem exists_signChar {K : Matrix X X ℝ}
    (hG : ∀ (g : G) (x y : X), K (g • x) (g • y) = K x y) {μ : ℝ} (hμ : mult K μ = 1)
    {f : EuclideanSpace ℝ X} (hf : f ∈ eigSpace K μ) (hf0 : f ≠ 0) :
    ∃ χ ∈ signChars G X, ∀ (g : G) (x : X), f (g • x) = ((χ g : ℤ) : ℝ) * f x := by
  have hgen : ∀ w ∈ eigSpace K μ, ∃ c : ℝ, c • f = w := by
    intro w hw
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨f, hf⟩ : eigSpace K μ)
      (by simpa [Subtype.ext_iff] using hf0)).1 hμ ⟨w, hw⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  have hsgn : ∀ g : G, ∃ s : ℤˣ, ∀ x, f (g • x) = ((s : ℤ) : ℝ) * f x := by
    intro g
    obtain ⟨c, hc⟩ := hgen _ (permOp_mem (toPerm_mem hG g⁻¹) hf)
    have hn : ‖c • f‖ = ‖f‖ := by rw [hc, LinearIsometryEquiv.norm_map]
    rw [norm_smul, mul_eq_right₀ (norm_ne_zero_iff.2 hf0), Real.norm_eq_abs] at hn
    have hc' : ∀ x, f (g • x) = c * f x := by
      intro x
      have := congrArg (fun w : EuclideanSpace ℝ X => w x) hc
      simp only [PiLp.smul_apply, smul_eq_mul] at this
      have h2 : (MulAction.toPerm g⁻¹ : Equiv.Perm X)⁻¹ x = g • x := by
        change (MulAction.toPerm g⁻¹ : Equiv.Perm X).symm x = g • x
        simp
      rw [this, permOp_apply, h2]
    rcases eq_or_eq_neg_of_abs_eq hn with h | h
    · exact ⟨1, by simpa [h] using hc'⟩
    · exact ⟨-1, by simpa [h] using hc'⟩
  choose s hs using hsgn
  have hx0 : ∃ x, f x ≠ 0 := by
    by_contra h; push Not at h; exact hf0 (by ext x; simpa using h x)
  obtain ⟨x₀, hx₀⟩ := hx0
  have hne : ∀ x, f x ≠ 0 := by
    intro x
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x₀ x
    rw [hs]
    exact mul_ne_zero (units_cast_ne_zero _) hx₀
  have hinj : ∀ a b : ℤˣ, ((a : ℤ) : ℝ) * f x₀ = ((b : ℤ) : ℝ) * f x₀ → a = b := by
    intro a b h
    exact units_cast_inj (mul_right_cancel₀ hx₀ h)
  refine ⟨MonoidHom.mk' s fun a b => ?_, ?_, hs⟩
  · apply hinj
    rw [← hs, mul_smul, hs, hs]
    push_cast
    ring
  · intro y g hg
    have h := hs g y
    rw [hg] at h
    have h2 : ((s g : ℤ) : ℝ) = 1 := by
      have := hne y
      field_simp at h
      linarith
    exact units_cast_inj (by simpa using h2)

/-- **At most `|A|` simple eigenvalues**, `A` the group of sign characters of `G` that are trivial
on point stabilisers. -/
private theorem exists_simple_signChar [Nonempty X] {K : Matrix X X ℝ}
    (hG : ∀ (g : G) (x y : X), K (g • x) (g • y) = K x y) :
    ∃ χ : simpleEigenvalues K → signChars G X, Function.Injective χ ∧
      ∀ μ : simpleEigenvalues K, ∃ f ∈ eigSpace K μ, f ≠ 0 ∧
        ∀ (g : G) (x : X), f (g • x) = (((χ μ).1 g : ℤ) : ℝ) * f x := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hex : ∀ μ : simpleEigenvalues K, ∃ f ∈ eigSpace K μ, f ≠ 0 := by
    intro μ
    have : eigSpace K μ ≠ ⊥ := by
      rw [← mem_spectrum_iff, mem_spectrum_iff_mult, μ.2]; exact one_pos
    exact Submodule.exists_mem_ne_zero_of_ne_bot this
  choose f hf hf0 using hex
  choose χ hχ hχf using fun μ => exists_signChar hG μ.2 (hf μ) (hf0 μ)
  refine ⟨fun μ => (⟨χ μ, hχ μ⟩ : signChars G X), ?_, fun μ => ⟨f μ, hf μ, hf0 μ, hχf μ⟩⟩
  intro μ ν h
  have h : χ μ = χ ν := congrArg Subtype.val h
  have hfx : ∀ μ, f μ x₀ ≠ 0 := by
    intro μ h0
    apply hf0 μ
    ext x
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x₀ x
    rw [hχf, h0]; simp
  have hprop : f μ = (f μ x₀ / f ν x₀) • f ν := by
    ext x
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x₀ x
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [hχf, hχf, h]
    have := hfx ν
    field_simp
  by_contra hne
  have hd : Disjoint (eigSpace K μ) (eigSpace K ν) :=
    (End.eigenspaces_iSupIndep (Matrix.toEuclideanLin K)).pairwiseDisjoint
      fun h => hne (Subtype.ext h)
  exact hf0 μ ((Submodule.disjoint_def.1 hd) _ (hf μ) (hprop ▸ Submodule.smul_mem _ _ (hf ν)))

private theorem card_simpleEigenvalues_le [Nonempty X] {K : Matrix X X ℝ}
    (hG : ∀ (g : G) (x y : X), K (g • x) (g • y) = K x y) :
    (simpleEigenvalues K).ncard ≤ Nat.card (signChars G X) := by
  have := finiteIndex_signKernel G X
  have := finite_signChars G X
  obtain ⟨χ, hχ, -⟩ := exists_simple_signChar hG
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective χ hχ

end Bound

private theorem two_mul_spectrum_le {K : Matrix X X ℝ} (hK : K.IsSymm) :
    2 * (spectrum ℝ K).ncard ≤ Fintype.card X + (simpleEigenvalues K).ncard ∧
    (2 * (spectrum ℝ K).ncard = Fintype.card X + (simpleEigenvalues K).ncard ↔
      ∀ μ ∈ spectrum ℝ K, mult K μ = 1 ∨ mult K μ = 2) := by
  classical
  set S := (finite_spectrum K).toFinset
  have h1 : (spectrum ℝ K).ncard = S.card := Set.ncard_eq_toFinset_card _ _
  have h2 : (simpleEigenvalues K).ncard = (S.filter fun μ => mult K μ = 1).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext μ
    simp only [simpleEigenvalues, Set.mem_ofPred_eq, Finset.coe_filter, S, Set.Finite.mem_toFinset,
      mem_spectrum_iff_mult]
    omega
  have h3 : ∑ μ ∈ S, mult K μ + ∑ μ ∈ S, (if mult K μ = 1 then 1 else 0)
      = Fintype.card X + (simpleEigenvalues K).ncard := by
    rw [sum_mult hK, h2, Finset.card_filter]
  have h4 : 2 * (spectrum ℝ K).ncard = ∑ _μ ∈ S, 2 := by rw [h1]; simp [mul_comm]
  have h5 : ∀ μ ∈ S, 2 ≤ mult K μ + (if mult K μ = 1 then 1 else 0) := by
    intro μ hμ
    have : 0 < mult K μ := mem_spectrum_iff_mult.1 (by simpa [S] using hμ)
    split_ifs <;> omega
  rw [← h3, h4, ← Finset.sum_add_distrib]
  refine ⟨Finset.sum_le_sum h5, ?_⟩
  rw [Finset.sum_eq_sum_iff_of_le h5]
  refine forall_congr' fun μ => ?_
  simp only [S, Set.Finite.mem_toFinset]
  refine imp_congr_right fun hμ => ?_
  have : 0 < mult K μ := mem_spectrum_iff_mult.1 hμ
  split_ifs <;> omega

section Extremal

variable {G : Type*} [Group G] [MulAction G X] [MulAction.IsPretransitive G X]

/-- **The bound.** Let `K` be real symmetric and invariant under a transitive action of `G` on
`|X| = 2^r m` points, `m` odd.  The group `A` of homomorphisms `G → {±1}` that are trivial on point
stabilisers has order `2^k` with `2^k ∣ |X|`, `K` has at most `2^k` simple eigenvalues, and
`2 v(K) ≤ |X| + 2^k ≤ 2^r (m + 1)`. -/
theorem visibleDim_bound {K : Matrix X X ℝ} (hK : K.IsSymm)
    (hG : ∀ (g : G) (x y : X), K (g • x) (g • y) = K x y) {r m : ℕ} (hm : Odd m)
    (hN : Fintype.card X = 2 ^ r * m) (x : X) :
    ∃ k, k ≤ r ∧ Nat.card (signChars G X) = 2 ^ k ∧ 2 ^ k ∣ Fintype.card X ∧
      (simpleEigenvalues K).ncard ≤ 2 ^ k ∧
      2 * visibleDim K x ≤ Fintype.card X + 2 ^ k ∧
      2 * visibleDim K x ≤ 2 ^ r * (m + 1) := by
  have : Nonempty X := ⟨x⟩
  have := finiteIndex_signKernel G X
  obtain ⟨k, hk⟩ := (card_signChars G X).2.1
  have hd : 2 ^ k ∣ Fintype.card X := by
    have h := (card_signChars G X).2.2 x
    rwa [hk, MulAction.orbit_eq_univ, Set.ncard_univ, Nat.card_eq_fintype_card] at h
  have hkr : k ≤ r := by
    rw [hN] at hd
    have h1 : Nat.Coprime (2 ^ k) m := Nat.Coprime.pow_left k (Nat.coprime_two_left.2 hm)
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 (h1.dvd_of_dvd_mul_right hd)
  have h1 : (simpleEigenvalues K).ncard ≤ 2 ^ k := hk ▸ card_simpleEigenvalues_le hG
  have h2 := (two_mul_spectrum_le hK).1
  rw [← visibleDim_eq_card_spectrum hK hG x] at h2
  have h3 : 2 ^ k ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hkr
  refine ⟨k, hkr, hk, hd, h1, by omega, ?_⟩
  rw [mul_add, mul_one, ← hN]; omega

/-- **Equality in the bound.**  For a real symmetric matrix `K` with a transitive symmetry group on
`2^r m` points, `m` odd, `2 v(K) = 2^r (m + 1)` holds exactly when `K` has `2^r` simple eigenvalues
and all others are double. -/
theorem visibleDim_eq_max_iff {K : Matrix X X ℝ} (hK : K.IsSymm)
    (hG : ∀ (g : G) (x y : X), K (g • x) (g • y) = K x y) {r m : ℕ} (hm : Odd m)
    (hN : Fintype.card X = 2 ^ r * m) (x : X) :
    2 * visibleDim K x = 2 ^ r * (m + 1) ↔
      (simpleEigenvalues K).ncard = 2 ^ r ∧ ∀ μ ∈ spectrum ℝ K, mult K μ = 1 ∨ mult K μ = 2 := by
  obtain ⟨k, hkr, -, -, h1, -, -⟩ := visibleDim_bound hK hG hm hN x
  have h2 := two_mul_spectrum_le hK
  rw [← visibleDim_eq_card_spectrum hK hG x] at h2
  have h3 : 2 ^ k ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hkr
  rw [mul_add, mul_one, ← hN]
  constructor
  · intro h
    have h4 : (simpleEigenvalues K).ncard = 2 ^ r := by omega
    exact ⟨h4, h2.2.1 (by omega)⟩
  · rintro ⟨h4, h5⟩
    rw [← h4]; exact h2.2.2 h5

end Extremal

end D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SignCharacters
