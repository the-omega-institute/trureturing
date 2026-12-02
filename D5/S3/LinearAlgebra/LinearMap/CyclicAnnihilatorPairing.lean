/- GID: D5/S3/LinearAlgebra/LinearMap/CyclicAnnihilatorPairing
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/LinearMap/CyclicAnnihilatorPairing
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Complementary annihilators detect nonzero pairings in cyclic representations. -/

module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Annihilating coefficient subspaces and nonzero pairings in algebraic cyclic representations. -/

@[expose] public section

noncomputable section

namespace D5.S3.LinearAlgebra.LinearMap.CyclicAnnihilatorPairing

universe u v w

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {W : Type w} [AddCommGroup W] [Module K W]

/-- Apply an ordered word of coefficient-labelled operators, including the empty word. -/
def wordVector (Γ : V →ₗ[K] Module.End K W) (r : W) (l : List V) : W :=
  ((l.map Γ).prod) r

private def aWord (Γ : V →ₗ[K] Module.End K W) (A : Submodule K V) (r : W)
    (l : List A) : W :=
  ((l.map fun (a : A) => Γ a.val).prod) r

private def wordSpan (Γ : V →ₗ[K] Module.End K W) (A : Submodule K V) (r : W) :
    Submodule K W :=
  Submodule.span K (Set.range (aWord Γ A r))

private theorem word_mem (Γ : V →ₗ[K] Module.End K W) (A : Submodule K V) (r : W)
    (l : List A) : aWord Γ A r l ∈ wordSpan Γ A r :=
  Submodule.subset_span ⟨l, rfl⟩

private theorem map_word_span (Γ : V →ₗ[K] Module.End K W) (A : Submodule K V)
    (r : W) (T : Module.End K W)
    (hT : ∀ l : List A, T (aWord Γ A r l) ∈ wordSpan Γ A r)
    {z : W} (hz : z ∈ wordSpan Γ A r) : T z ∈ wordSpan Γ A r := by
  have hle : wordSpan Γ A r ≤ (wordSpan Γ A r).comap T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, rfl⟩
    exact hT l
  exact hle hz

private theorem left_word_span (Γ : V →ₗ[K] Module.End K W) (A : Submodule K V)
    (r : W) (a : A) {z : W} (hz : z ∈ wordSpan Γ A r) :
    Γ (a : V) z ∈ wordSpan Γ A r := by
  apply map_word_span Γ A r (Γ (a : V)) (fun l => ?_) hz
  simpa only [aWord, List.map_cons, List.prod_cons, Module.End.mul_apply] using
    word_mem Γ A r (a :: l)

private theorem right_word_span (Γ : V →ₗ[K] Module.End K W) (κ : V → V → K)
    (q : K)
    (hc : ∀ a b z, Γ a (Γ b z) + q • Γ b (Γ a z) = κ a b • z)
    (A B : Submodule K V) (r : W) (hB : ∀ b ∈ B, Γ b r = 0)
    (b : V) (hb : b ∈ B) {z : W} (hz : z ∈ wordSpan Γ A r) :
    Γ b z ∈ wordSpan Γ A r := by
  apply map_word_span Γ A r (Γ b) (fun l => ?_) hz
  induction l with
  | nil => simpa only [aWord, List.map_nil, List.prod_nil, Module.End.one_apply, hB b hb]
      using (wordSpan Γ A r).zero_mem
  | cons a l ih =>
      have he : Γ b (Γ (a : V) (aWord Γ A r l)) =
          κ b (a : V) • aWord Γ A r l - q • Γ (a : V) (Γ b (aWord Γ A r l)) :=
        eq_sub_iff_add_eq.mpr (hc b (a : V) (aWord Γ A r l))
      have hm := (wordSpan Γ A r).sub_mem
        ((wordSpan Γ A r).smul_mem (κ b (a : V)) (word_mem Γ A r l))
        ((wordSpan Γ A r).smul_mem q (left_word_span Γ A r a ih))
      change Γ b (Γ (a : V) (aWord Γ A r l)) ∈ wordSpan Γ A r
      rw [he]
      exact hm

private theorem word_span_eq_top (Γ : V →ₗ[K] Module.End K W) (κ : V → V → K)
    (q : K)
    (hc : ∀ a b z, Γ a (Γ b z) + q • Γ b (Γ a z) = κ a b • z)
    (A B : Submodule K V) (r : W) (hB : ∀ b ∈ B, Γ b r = 0)
    (hcyc : Submodule.span K (Set.range (wordVector Γ r)) = ⊤)
    (hs : A ⊔ B = ⊤) : wordSpan Γ A r = ⊤ := by
  have stable : ∀ a z, z ∈ wordSpan Γ A r → Γ a z ∈ wordSpan Γ A r := by
    intro a z hz
    have ha : a ∈ A ⊔ B := hs.symm ▸ Submodule.mem_top
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp ha
    rw [← hxy, map_add, LinearMap.add_apply]
    exact (wordSpan Γ A r).add_mem
      (left_word_span Γ A r ⟨x, hx⟩ hz)
      (right_word_span Γ κ q hc A B r hB y hy hz)
  apply top_unique
  rw [← hcyc]
  apply Submodule.span_le.mpr
  rintro _ ⟨l, rfl⟩
  change wordVector Γ r l ∈ wordSpan Γ A r
  induction l with
  | nil => simpa only [wordVector, aWord, List.map_nil, List.prod_nil,
      Module.End.one_apply] using word_mem Γ A r []
  | cons a l ih =>
      simpa only [wordVector, List.map_cons, List.prod_cons, Module.End.mul_apply] using
        stable a (wordVector Γ r l) ih

private theorem pairing_ne_zero (Γ : V →ₗ[K] Module.End K W) (κ : V → V → K)
    (q : K)
    (hc : ∀ a b z, Γ a (Γ b z) + q • Γ b (Γ a z) = κ a b • z)
    (A B : Submodule K V) (r : W) (ℓ : W →ₗ[K] K) (hℓ : ℓ ≠ 0)
    (hA : ∀ a ∈ A, ∀ z, ℓ (Γ a z) = 0) (hB : ∀ b ∈ B, Γ b r = 0)
    (hcyc : Submodule.span K (Set.range (wordVector Γ r)) = ⊤)
    (hs : A ⊔ B = ⊤) : ℓ r ≠ 0 := by
  intro hzero
  have hkill : wordSpan Γ A r ≤ LinearMap.ker ℓ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, rfl⟩
    change ℓ (aWord Γ A r l) = 0
    cases l with
    | nil => simpa only [aWord, List.map_nil, List.prod_nil, Module.End.one_apply] using hzero
    | cons a l =>
        simpa only [aWord, List.map_cons, List.prod_cons, Module.End.mul_apply] using
          hA (a : V) a.property (aWord Γ A r l)
  have htop := word_span_eq_top Γ κ q hc A B r hB hcyc hs
  apply hℓ
  ext z
  exact hkill (htop.symm ▸ Submodule.mem_top)

private theorem annihilating_disjoint (Γ : V →ₗ[K] Module.End K W) (κ : V → V → K)
    (q : K)
    (hc : ∀ a b z, Γ a (Γ b z) + q • Γ b (Γ a z) = κ a b • z)
    (hκ : ∀ a, (∀ b, κ a b = 0) → a = 0)
    (A B : Submodule K V) (r : W) (ℓ : W →ₗ[K] K)
    (hA : ∀ a ∈ A, ∀ z, ℓ (Γ a z) = 0) (hB : ∀ b ∈ B, Γ b r = 0)
    (hp : ℓ r ≠ 0) : Disjoint A B := by
  apply Submodule.disjoint_def.mpr
  intro a ha hb
  apply hκ a
  intro b
  have he := congrArg ℓ (hc a b r)
  have hm : κ a b * ℓ r = 0 := by
    simpa only [map_add, map_smul, hA a ha, hB a hb, map_zero, smul_zero,
      zero_add, smul_eq_mul] using he.symm
  exact (mul_eq_zero.mp hm).resolve_right hp

/-- For a scalar-commuting cyclic family, two annihilating coefficient subspaces are
complementary exactly when the functional-vector pairing is nonzero and their dimensions
sum to the coefficient-space dimension. The state space need not be finite-dimensional. -/
theorem annihilator_complement_iff [FiniteDimensional K V]
    (Γ : V →ₗ[K] Module.End K W) (κ : V → V → K) (q : K)
    (hc : ∀ a b z, Γ a (Γ b z) + q • Γ b (Γ a z) = κ a b • z)
    (hκ : ∀ a, (∀ b, κ a b = 0) → a = 0)
    (A B : Submodule K V) (r : W) (ℓ : W →ₗ[K] K) (hℓ : ℓ ≠ 0)
    (hA : ∀ a ∈ A, ∀ z, ℓ (Γ a z) = 0) (hB : ∀ b ∈ B, Γ b r = 0)
    (hcyc : Submodule.span K (Set.range (wordVector Γ r)) = ⊤) :
    IsCompl A B ↔ ℓ r ≠ 0 ∧ Module.finrank K A + Module.finrank K B = Module.finrank K V := by
  constructor
  · intro h
    exact ⟨pairing_ne_zero Γ κ q hc A B r ℓ hℓ hA hB hcyc h.codisjoint.eq_top,
      Submodule.finrank_add_eq_of_isCompl h⟩
  · rintro ⟨hp, hd⟩
    have hdis := annihilating_disjoint Γ κ q hc hκ A B r ℓ hA hB hp
    exact ⟨hdis, codisjoint_iff.mpr (Submodule.eq_top_of_disjoint A B hd.ge hdis)⟩

end D5.S3.LinearAlgebra.LinearMap.CyclicAnnihilatorPairing
