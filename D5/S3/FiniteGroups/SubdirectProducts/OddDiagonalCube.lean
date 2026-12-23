/- GID: D5/S3/FiniteGroups/SubdirectProducts/OddDiagonalCube
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/SubdirectProducts/OddDiagonalCube
   mirror-E: none(waiver:pure-group-theory)
   anchors: []
   utility: none
   digest: Singleton and diagonal witnesses detect invariant coefficients in a simple cube. -/

import D5.S3.FiniteGroups.NikolovSegal.SubdirectSimpleFactorization
import Mathlib.GroupTheory.Goursat

/-! A subdirect subgroup of a simple cube cannot cancel an invariant readout at
every tuple when a value and its triple are both nonzero. -/

set_option autoImplicit false

namespace D5.S3.FiniteGroups.SubdirectProducts.OddDiagonalCube

variable {S : Type*} [Group S] [IsSimpleGroup S]

/-- The two alternatives in Goursat's lemma for simple factors. -/
private theorem pair_onto_or_graph {G : Type*} [Group G]
    (p q : G →* S) (hp : Function.Surjective p) (hq : Function.Surjective q) :
    Function.Surjective (p.prod q) ∨
      ∃ e : S ≃* S, ∀ g, q g = e (p g) := by
  let I := (p.prod q).range
  have hI₁ : Function.Surjective (Prod.fst ∘ I.subtype) := by
    intro a
    obtain ⟨g, rfl⟩ := hp a
    exact ⟨⟨(p g, q g), ⟨g, rfl⟩⟩, rfl⟩
  have hI₂ : Function.Surjective (Prod.snd ∘ I.subtype) := by
    intro a
    obtain ⟨g, rfl⟩ := hq a
    exact ⟨⟨(p g, q g), ⟨g, rfl⟩⟩, rfl⟩
  have := Subgroup.normal_goursatFst hI₁
  have := Subgroup.normal_goursatSnd hI₂
  have hfst : I.goursatFst = ⊤ → Function.Surjective (p.prod q) := by
    intro h ⟨a, b⟩
    obtain ⟨y, hy⟩ := hq b
    have hx : (a * (p y)⁻¹, 1) ∈ I :=
      Subgroup.mem_goursatFst.mp (h ▸ Subgroup.mem_top _)
    have hmem := I.mul_mem hx (show (p y, q y) ∈ I from ⟨y, rfl⟩)
    change (a, b) ∈ I
    simpa [Prod.mul_def, hy] using hmem
  have hsnd : I.goursatSnd = ⊤ → Function.Surjective (p.prod q) := by
    intro h ⟨a, b⟩
    obtain ⟨y, hy⟩ := hp a
    have hx : (1, (q y)⁻¹ * b) ∈ I :=
      Subgroup.mem_goursatSnd.mp (h ▸ Subgroup.mem_top _)
    have hmem := I.mul_mem (show (p y, q y) ∈ I from ⟨y, rfl⟩) hx
    change (a, b) ∈ I
    simpa [Prod.mul_def, hy] using hmem
  rcases Subgroup.Normal.eq_bot_or_eq_top I.goursatFst with hf | hf
  · rcases Subgroup.Normal.eq_bot_or_eq_top I.goursatSnd with hs | hs
    · right
      have hinj₁ : Function.Injective (Prod.fst ∘ I.subtype) := by
        intro x y hxy
        change x.val.1 = y.val.1 at hxy
        have hmem : (1, x.val.2 / y.val.2) ∈ I := by
          simpa [Prod.div_def, hxy] using I.div_mem x.property y.property
        have he := Subgroup.mem_goursatSnd.mpr hmem
        rw [hs, Subgroup.mem_bot, div_eq_one] at he
        exact Subtype.ext (Prod.ext hxy he)
      have hinj₂ : Function.Injective (Prod.snd ∘ I.subtype) := by
        intro x y hxy
        change x.val.2 = y.val.2 at hxy
        have hmem : (x.val.1 / y.val.1, 1) ∈ I := by
          simpa [Prod.div_def, hxy] using I.div_mem x.property y.property
        have he := Subgroup.mem_goursatFst.mpr hmem
        rw [hf, Subgroup.mem_bot, div_eq_one] at he
        exact Subtype.ext (Prod.ext he hxy)
      obtain ⟨e, he⟩ := Subgroup.exists_mulEquiv_eq_graph ⟨hinj₁, hI₁⟩ ⟨hinj₂, hI₂⟩
      refine ⟨e, fun g => ?_⟩
      have hm : (p g, q g) ∈ I := ⟨g, rfl⟩
      rw [he, MonoidHom.mem_graph] at hm
      exact hm.symm
    · exact Or.inl (hsnd hs)
  · exact Or.inl (hfst hf)

/-- An onto pair leaves a singleton on some axis. The third supported image is
normal; if trivial, the third homomorphism descends to the pair and the simple
factorization theorem makes it ignore one of the two coordinates. -/
private theorem singleton_of_pair_onto {G : Type*} [Group G]
    (noncomm : ¬ ∀ x y : S, x * y = y * x)
    (p q r : G →* S) (hpq : Function.Surjective (p.prod q))
    (hr : Function.Surjective r) (a : S) :
    ∃ g, (p g = a ∧ q g = 1 ∧ r g = 1) ∨
      (p g = 1 ∧ q g = a ∧ r g = 1) ∨
      (p g = 1 ∧ q g = 1 ∧ r g = a) := by
  classical
  let N := p.ker ⊓ q.ker
  have : (N.map r).Normal := Subgroup.Normal.map inferInstance r hr
  rcases Subgroup.Normal.eq_bot_or_eq_top (N.map r) with hN | hN
  · let P : G →* (Bool → S) :=
      { toFun := fun g i => if i then q g else p g
        map_one' := by funext i; cases i <;> simp
        map_mul' := by intro x y; funext i; cases i <;> simp }
    have hP : Function.Surjective P := by
      intro x
      obtain ⟨g, hg⟩ := hpq (x false, x true)
      refine ⟨g, ?_⟩
      funext i
      cases i
      · exact congrArg Prod.fst hg
      · exact congrArg Prod.snd hg
    have hker : P.ker ≤ r.ker := by
      intro g hg
      have hg' : P g = 1 := MonoidHom.mem_ker.mp hg
      have hp : p g = 1 := congrFun hg' false
      have hq : q g = 1 := congrFun hg' true
      have hm : r g ∈ N.map r :=
        Subgroup.mem_map.mpr ⟨g, ⟨hp, hq⟩, rfl⟩
      exact MonoidHom.mem_ker.mpr (by simpa only [hN, Subgroup.mem_bot] using hm)
    let phi : (Bool → S) →* S := P.liftOfSurjective hP ⟨r, hker⟩
    have hphi : ∀ g, phi (P g) = r g := by
      intro g
      change (P.liftOfRightInverse (Function.surjInv hP)
        (Function.rightInverse_surjInv hP) ⟨r, hker⟩) (P g) = r g
      rw [MonoidHom.liftOfRightInverse_comp_apply]
    let B : Subgroup (Bool → S) := ⊤
    let theta : B →* S := phi.comp B.subtype
    have ht : Function.Surjective theta := by
      intro x
      obtain ⟨g, hg⟩ := hr x
      exact ⟨⟨P g, Subgroup.mem_top _⟩, (hphi g).trans hg⟩
    have honto : ∀ i, Function.Surjective
        ((Pi.evalMonoidHom (fun _ : Bool => S) i).comp B.subtype) := by
      intro i x
      exact ⟨⟨fun _ => x, Subgroup.mem_top _⟩, rfl⟩
    obtain ⟨i, psi, hpsi⟩ := NikolovSegal.subdirect_simple_factorization
      (fun _ : Bool => S) noncomm B honto theta ht
    have hfactor : ∀ g, r g = psi (P g i) := by
      intro g
      exact (hphi g).symm.trans (hpsi ⟨P g, Subgroup.mem_top _⟩)
    cases i
    · obtain ⟨g, hg⟩ := hpq (1, a)
      have hp : p g = 1 := congrArg Prod.fst hg
      have hq : q g = a := congrArg Prod.snd hg
      refine ⟨g, Or.inr (Or.inl ⟨hp, hq, ?_⟩)⟩
      simpa [P, hp] using hfactor g
    · obtain ⟨g, hg⟩ := hpq (a, 1)
      have hp : p g = a := congrArg Prod.fst hg
      have hq : q g = 1 := congrArg Prod.snd hg
      refine ⟨g, Or.inl ⟨hp, hq, ?_⟩⟩
      simpa [P, hq] using hfactor g
  · have ha : a ∈ N.map r := hN ▸ Subgroup.mem_top a
    obtain ⟨g, hg, hga⟩ := Subgroup.mem_map.mp ha
    exact ⟨g, Or.inr (Or.inr ⟨hg.1, hg.2, hga⟩)⟩

/-- Every subdirect cube of a nonabelian simple group contains either a tuple
supported on one axis with value `a`, or an automorphic diagonal through `a`.
The automorphisms are part of the witness, so every invariant readout is
preserved exactly, rather than merely remaining nonzero. -/
theorem singleton_or_automorphic_diagonal
    (noncomm : ¬ ∀ x y : S, x * y = y * x)
    (T : Subgroup (S × S × S))
    (h₁ : Function.Surjective (fun t : T => t.val.1))
    (h₂ : Function.Surjective (fun t : T => t.val.2.1))
    (h₃ : Function.Surjective (fun t : T => t.val.2.2)) (a : S) :
    (a, 1, 1) ∈ T ∨ (1, a, 1) ∈ T ∨ (1, 1, a) ∈ T ∨
      ∃ e₂ e₃ : S ≃* S, (a, e₂ a, e₃ a) ∈ T := by
  let p : T →* S := (MonoidHom.fst S (S × S)).comp T.subtype
  let q : T →* S := ((MonoidHom.fst S S).comp
    (MonoidHom.snd S (S × S))).comp T.subtype
  let r : T →* S := ((MonoidHom.snd S S).comp
    (MonoidHom.snd S (S × S))).comp T.subtype
  have hs : ∀ t : T,
      ((p t = a ∧ q t = 1 ∧ r t = 1) ∨
        (p t = 1 ∧ q t = a ∧ r t = 1) ∨
        (p t = 1 ∧ q t = 1 ∧ r t = a)) →
      (a, 1, 1) ∈ T ∨ (1, a, 1) ∈ T ∨ (1, 1, a) ∈ T := by
    intro t ht
    rcases ht with ⟨hp, hq, hr⟩ | ⟨hp, hq, hr⟩ | ⟨hp, hq, hr⟩
    · have he : t.val = (a, 1, 1) := Prod.ext hp (Prod.ext hq hr)
      exact Or.inl (he ▸ t.property)
    · have he : t.val = (1, a, 1) := Prod.ext hp (Prod.ext hq hr)
      exact Or.inr (Or.inl (he ▸ t.property))
    · have he : t.val = (1, 1, a) := Prod.ext hp (Prod.ext hq hr)
      exact Or.inr (Or.inr (he ▸ t.property))
  rcases pair_onto_or_graph p q h₁ h₂ with hpq | ⟨e₂, he₂⟩
  · obtain ⟨t, ht⟩ := singleton_of_pair_onto noncomm p q r hpq h₃ a
    rcases hs t ht with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · rcases pair_onto_or_graph p r h₁ h₃ with hpr | ⟨e₃, he₃⟩
    · obtain ⟨t, ht⟩ := singleton_of_pair_onto noncomm p r q hpr h₂ a
      have ht' : (p t = a ∧ q t = 1 ∧ r t = 1) ∨
          (p t = 1 ∧ q t = a ∧ r t = 1) ∨
          (p t = 1 ∧ q t = 1 ∧ r t = a) := by
        rcases ht with ⟨hp, hr, hq⟩ | ⟨hp, hr, hq⟩ | ⟨hp, hr, hq⟩
        · exact Or.inl ⟨hp, hq, hr⟩
        · exact Or.inr (Or.inr ⟨hp, hq, hr⟩)
        · exact Or.inr (Or.inl ⟨hp, hq, hr⟩)
      rcases hs t ht' with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · obtain ⟨t, ht⟩ := h₁ a
      have ht₂ : t.val.2.1 = e₂ a := (he₂ t).trans (congrArg e₂ ht)
      have ht₃ : t.val.2.2 = e₃ a := (he₃ t).trans (congrArg e₃ ht)
      have he : t.val = (a, e₂ a, e₃ a) := Prod.ext ht (Prod.ext ht₂ ht₃)
      exact Or.inr (Or.inr (Or.inr ⟨e₂, e₃, he ▸ t.property⟩))

/-- An automorphism-invariant subset supplies a singleton or three entries in
that subset. A chosen member is sufficient; the identity need not belong. -/
theorem singleton_or_all_mem
    (noncomm : ¬ ∀ x y : S, x * y = y * x)
    (T : Subgroup (S × S × S))
    (h₁ : Function.Surjective (fun t : T => t.val.1))
    (h₂ : Function.Surjective (fun t : T => t.val.2.1))
    (h₃ : Function.Surjective (fun t : T => t.val.2.2))
    (A : Set S) (hA : ∀ e : S ≃* S, ∀ x ∈ A, e x ∈ A)
    {a : S} (ha : a ∈ A) :
    (a, 1, 1) ∈ T ∨ (1, a, 1) ∈ T ∨ (1, 1, a) ∈ T ∨
      ∃ t ∈ T, t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2 ∈ A := by
  rcases singleton_or_automorphic_diagonal noncomm T h₁ h₂ h₃ a with
    h | h | h | ⟨e₂, e₃, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr
      ⟨(a, e₂ a, e₃ a), h, ha, hA e₂ a ha, hA e₃ a ha⟩))

/-- For any additive group of coefficients, an invariant readout nonzero at
`a` and at `3 • f a` detects a tuple in every subdirect simple cube. In the
singleton cases the sum is exactly `f a`; in the diagonal case it is exactly
`3 • f a`. This applies in particular to coefficients modulo four and eight. -/
theorem exists_nonzero_sum {C : Type*} [AddGroup C]
    (noncomm : ¬ ∀ x y : S, x * y = y * x)
    (T : Subgroup (S × S × S))
    (h₁ : Function.Surjective (fun t : T => t.val.1))
    (h₂ : Function.Surjective (fun t : T => t.val.2.1))
    (h₃ : Function.Surjective (fun t : T => t.val.2.2))
    (f : S → C) (hf : ∀ (e : S ≃* S) x, f (e x) = f x)
    (hunit : f 1 = 0) (a : S) (ha : f a ≠ 0) (hthree : 3 • f a ≠ 0) :
    ∃ t ∈ T, f t.1 + f t.2.1 + f t.2.2 ≠ 0 := by
  have hA : ∀ (e : S ≃* S) x, f x = f a → f (e x) = f a := by
    intro e x hx
    exact (hf e x).trans hx
  rcases singleton_or_all_mem noncomm T h₁ h₂ h₃
      {x | f x = f a} hA (a := a) rfl with
    h | h | h | ⟨t, ht, ht₁, ht₂, ht₃⟩
  · exact ⟨(a, 1, 1), h, by simpa [hunit] using ha⟩
  · exact ⟨(1, a, 1), h, by simpa [hunit] using ha⟩
  · exact ⟨(1, 1, a), h, by simpa [hunit] using ha⟩
  · refine ⟨t, ht, ?_⟩
    change f t.1 = f a at ht₁
    change f t.2.1 = f a at ht₂
    change f t.2.2 = f a at ht₃
    rw [ht₁, ht₂, ht₃]
    simpa only [three_nsmul, add_assoc] using hthree

end D5.S3.FiniteGroups.SubdirectProducts.OddDiagonalCube
