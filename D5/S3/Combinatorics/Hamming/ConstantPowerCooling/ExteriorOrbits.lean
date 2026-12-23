/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ExteriorOrbits
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/ExteriorOrbits
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Moving pencils are regular orbits with prescribed incidence weights. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.FixedTraces

/-! The moving part of a fixed trace, before labeling the seven fixed objects. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane.FixedTraces

open Finset

noncomputable section

variable {G P B : Type} [Group G] [Fintype G] [Fintype P] [Fintype B]
  [MulAction G P] [MulAction G B]

open Classical in
def moving (G : Type) [Group G] [MulAction G B] (R : P → B → Prop) (x : P) :=
  pencil R x \ fixed G B

open Classical in
def chart (G : Type) [Group G] [Fintype G] [MulAction G B] (b : B) :=
  univ.image fun g : G => g • b

open Classical in
def partitioned (G : Type) [Group G] [Fintype G] [MulAction G P] [MulAction G B]
    (R : P → B → Prop) : Prop :=
  (∀ b : B, b ∉ fixed G B → ∃! x, x ∈ fixed G P ∧ b ∈ moving G R x) ∧
  ∀ x ∈ fixed G P, (moving G R x).card = 7 ∧
    ∀ b ∈ moving G R x, chart G b = moving G R x ∧
      Function.Injective (fun g : G => g • b)

open Classical in
private theorem fixEq {H X : Type} [Group H] [Fintype X] [MulAction H X]
    {x : X} (hx : x ∈ fixed H X) (g : H) : g • x = x := (mem_filter.mp hx).2 g

private theorem charts (ng : Fintype.card G = 7) (nb : Fintype.card B = 56)
    (R : P → B → Prop) (r : regular R)
    (h : trace R (fixed G P) (fixed G B)) (np : (fixed G P).card = 7)
    (n : (fixed G B).card = 7)
    (a : ∀ (g : G) x b, R x b → R (g • x) (g • b)) : partitioned G R := by
  classical
  have sz : ∀ x ∈ fixed G P, (moving G R x).card = 7 := by
    intro x hx
    rw [moving,card_sdiff,inter_comm,r.1 x,h.1 x hx]
  have dis : (↑(fixed G P) : Set P).PairwiseDisjoint (moving G R) := by
    intro x hx y hy ne
    refine disjoint_left.mpr fun b bx by' => ?_
    have sub : pencil R x ∩ pencil R y ⊆ fixed G B :=
      inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left
        (by rw [r.2 x y ne,h.2 x hx y hy ne]))
    exact (mem_sdiff.mp bx).2 (sub (mem_inter.mpr
      ⟨(mem_sdiff.mp bx).1,(mem_sdiff.mp by').1⟩))
  constructor
  · have eq : (fixed G P).biUnion (moving G R) = univ \ fixed G B := by
      apply eq_of_subset_of_card_le
      · intro b hb
        obtain ⟨x,_,hx⟩ := mem_biUnion.mp hb
        exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩
      rw [card_biUnion dis,sum_congr rfl sz,sum_const,smul_eq_mul,np,
        card_sdiff_of_subset (subset_univ _),card_univ,nb,n]
    intro b hb
    have u : b ∈ (fixed G P).biUnion (moving G R) := by
      rw [eq]; exact mem_sdiff.mpr ⟨mem_univ _,hb⟩
    obtain ⟨x,hx,bx⟩ := mem_biUnion.mp u
    refine ⟨x,⟨hx,bx⟩,?_⟩
    intro y hy
    by_contra ne
    exact disjoint_left.mp (dis hy.1 hx ne) hy.2 bx
  · intro x hx
    refine ⟨sz x hx,?_⟩
    intro b hb
    have sub : chart G b ⊆ moving G R x := by
      intro z hz
      obtain ⟨g,_,rfl⟩ := mem_image.mp hz
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · simpa only [fixEq hx g] using a g x b
          (mem_filter.mp (mem_sdiff.mp hb).1).2
      · intro fix
        have e := fixEq fix g⁻¹
        rw [inv_smul_smul] at e
        exact (mem_sdiff.mp hb).2 (e.symm ▸ fix)
    have pg : IsPGroup 7 G := IsPGroup.of_card (n := 1) (by
      rw [Nat.card_eq_fintype_card,ng,pow_one])
    have z := (fixed_traces (P := B) pg).1 (chart G b) (by
      intro g u hu
      obtain ⟨k,_,rfl⟩ := mem_image.mp hu
      exact mem_image.mpr ⟨g*k,mem_univ _,mul_smul g k b⟩)
    have d : Disjoint (chart G b) (fixed G B) :=
      disjoint_left.mpr fun _ t => (mem_sdiff.mp (sub t)).2
    rw [disjoint_iff_inter_eq_empty.mp d,card_empty] at z
    have pos : 0 < (chart G b).card :=
      card_pos.mpr ⟨b,mem_image.mpr ⟨1,mem_univ _,one_smul G b⟩⟩
    unfold Nat.ModEq at z
    have le := card_le_card sub
    have size := sz x hx
    have num : (chart G b).card = 7 := by omega
    refine ⟨eq_of_subset_of_card_le sub (by omega),?_⟩
    have inj := card_image_iff.mp (show (univ.image fun g : G => g • b).card =
        (univ : Finset G).card by rw [card_univ,ng]; exact num)
    exact fun _ _ e => inj (mem_univ _) (mem_univ _) e

open Classical in
def offsets (G : Type) [Group G] [Fintype G] [MulAction G P]
    (R : P → B → Prop) (y : P) (b : B) : Finset G :=
  univ.filter fun g => R (g • y) b

open Classical in
def weights (G : Type) [Group G] [Fintype G] [MulAction G P] [MulAction G B]
    (R : P → B → Prop) : Prop :=
  ∀ x ∈ fixed G P, ∀ f ∈ fixed G B, ∀ b ∈ moving G R x, ∀ y ∈ moving G (flip R) f,
    (offsets G R y b).card + (if R x f then 1 else 0) = 2

private theorem weight (R : P → B → Prop) (s : regular (flip R))
    (u : partitioned G R) (v : partitioned G (flip R)) : weights G R := by
  classical
  intro x hx f hf b hb y hy
  obtain ⟨eq,inj⟩ := (v.2 f hf).2 y hy
  let T := pencil (flip R) f ∩ pencil (flip R) b
  have ne : f ≠ b := by rintro rfl; exact (mem_sdiff.mp hb).2 hf
  have t : T.card = 2 := s.2 f b ne
  have img : (offsets G R y b).image (fun g => g • y) = T \ fixed G P := by
    ext z
    constructor
    · intro hz
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hz
      have zz : g • y ∈ moving G (flip R) f := by
        rw [← eq]; exact mem_image.mpr ⟨g,mem_univ _,rfl⟩
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_sdiff.mp zz).1,
        mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hg).2⟩⟩,(mem_sdiff.mp zz).2⟩
    · intro hz
      obtain ⟨ht,hn⟩ := mem_sdiff.mp hz
      have zz : z ∈ chart G y := by
        rw [eq]; exact mem_sdiff.mpr ⟨(mem_inter.mp ht).1,hn⟩
      obtain ⟨g,_,rfl⟩ := mem_image.mp zz
      exact mem_image.mpr ⟨g,mem_filter.mpr ⟨mem_univ _,
        (mem_filter.mp (mem_inter.mp ht).2).2⟩,rfl⟩
  have rest : T ∩ fixed G P = if R x f then {x} else ∅ := by
    ext z
    have hziff : z ∈ T ∩ fixed G P ↔ R x f ∧ z = x := by
      constructor
      · intro hz
        obtain ⟨ht,fix⟩ := mem_inter.mp hz
        have bz : b ∈ moving G R z := mem_sdiff.mpr
          ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_inter.mp ht).2).2⟩,
            (mem_sdiff.mp hb).2⟩
        have zx := (u.1 b (mem_sdiff.mp hb).2).unique ⟨fix,bz⟩ ⟨hx,hb⟩
        subst z
        exact ⟨(mem_filter.mp (mem_inter.mp ht).1).2,rfl⟩
      · rintro ⟨h,rfl⟩
        exact mem_inter.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,
          mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_sdiff.mp hb).1).2⟩⟩,hx⟩
    rw [hziff]
    by_cases h : R x f <;> simp [h]
  have h := card_sdiff_add_card_inter T (fixed G P)
  rw [← img,card_image_of_injective _ inj,rest,t] at h
  by_cases z : R x f <;> simpa [z] using h

theorem exterior_orbits {G P B : Type} [Group G] [Fintype G] [Fintype P] [Fintype B]
    [MulAction G P] [MulAction G B] (R : P → B → Prop)
    (a : ∀ (g : G) x b, R x b → R (g • x) (g • b)) :
    (∀ y b (h k : G), R (h • y) (k • b) ↔ k⁻¹ * h ∈ offsets G R y b) ∧
    (Fintype.card G = 7 → Fintype.card P = 56 → Fintype.card B = 56 →
      regular R → regular (flip R) →
      trace R (fixed G P) (fixed G B) → trace (flip R) (fixed G B) (fixed G P) →
      (fixed G P).card = 7 → (fixed G B).card = 7 →
      partitioned G R ∧ partitioned G (flip R) ∧ weights G R) := by
  constructor
  · intro y b h k
    classical
    rw [offsets,mem_filter]
    constructor
    · intro hit
      exact ⟨mem_univ _,by simpa only [mul_smul,inv_smul_smul] using a k⁻¹ _ _ hit⟩
    · intro hit
      simpa only [mul_smul,smul_inv_smul] using a k _ _ hit.2
  · intro ng np nb r s t w cp cb
    have u := charts ng nb R r t cp cb a
    have v := charts ng np (flip R) s w cb cp (fun g x b => a g b x)
    exact ⟨u,v,weight R s u v⟩

end
end CPECCBridge.Biplane.FixedTraces
