/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OrbitDifferences
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/OrbitDifferences
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Count moving intersections in additive orbit coordinates. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ExteriorOrbits

/-! Additive difference counts for moving blocks, including coincident translates. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane.FixedTraces

open Finset

noncomputable section

variable {G P B : Type} [Group G] [Fintype G] [Fintype P] [Fintype B]
  [MulAction G P] [MulAction G B]

open Classical in
def shifts (φ : Fin 7 ≃ G) (R : P → B → Prop) (y : P) (b : B) : Finset (Fin 7) :=
  univ.filter fun i => R (φ i • y) b

def multiplicity (φ : Fin 7 ≃ G) (R : P → B → Prop) (y : B → P)
    (b c : B) (t : Fin 7) : Nat :=
  ∑ f ∈ fixed G B, ((shifts φ R (y f) b).filter fun i => i - t ∈ shifts φ R (y f) c).card

omit [Fintype G] [Fintype P] [Fintype B] in
private theorem translate (φ : Fin 7 ≃ G) (add : ∀ i j, φ (i + j) = φ i * φ j)
    (R : P → B → Prop) (act : ∀ (g : G) x b, R x b → R (g • x) (g • b))
    (y : P) (c : B) (t i : Fin 7) :
    i - t ∈ shifts φ R y c ↔ R (φ i • y) (φ t • c) := by
  classical
  have e : φ t • (φ (i - t) • y) = φ i • y := by
    rw [← mul_smul,← add,show t + (i - t) = i from add_sub_cancel _ _]
  rw [shifts,mem_filter,← e]
  exact ⟨fun h => act _ _ _ h.2,fun h => ⟨mem_univ _,by
    simpa only [inv_smul_smul] using act (φ t)⁻¹ _ _ h⟩⟩

open Classical in
private theorem total (φ : Fin 7 ≃ G) (add : ∀ i j, φ (i + j) = φ i * φ j)
    (R : P → B → Prop) (act : ∀ (g : G) x b, R x b → R (g • x) (g • b))
    (v : partitioned G (flip R)) (y : B → P)
    (hy : ∀ f ∈ fixed G B, y f ∈ moving G (flip R) f) (b c : B) (t : Fin 7) :
    multiplicity φ R y b c t =
      ((pencil (flip R) b ∩ pencil (flip R) (φ t • c)) \ fixed G P).card := by
  classical
  let T := pencil (flip R) b ∩ pencil (flip R) (φ t • c)
  let U := fun f => moving G (flip R) f ∩ T
  have dis : (↑(fixed G B) : Set B).PairwiseDisjoint U := by
    intro f hf k hk ne
    refine disjoint_left.mpr fun z hz zk => ?_
    have h := (mem_inter.mp hz).1
    exact ne ((v.1 z (mem_sdiff.mp h).2).unique ⟨hf,h⟩ ⟨hk,(mem_inter.mp zk).1⟩)
  have eq : T \ fixed G P = (fixed G B).biUnion U := by
    ext z
    constructor
    · intro hz
      obtain ⟨f,⟨hf,h⟩,_⟩ := v.1 z (mem_sdiff.mp hz).2
      exact mem_biUnion.mpr ⟨f,hf,mem_inter.mpr ⟨h,(mem_sdiff.mp hz).1⟩⟩
    · intro hz
      obtain ⟨f,_,h⟩ := mem_biUnion.mp hz
      exact mem_sdiff.mpr ⟨(mem_inter.mp h).2,(mem_sdiff.mp (mem_inter.mp h).1).2⟩
  change _ = (T \ fixed G P).card
  rw [eq,card_biUnion dis]
  apply sum_congr rfl
  intro f hf
  obtain ⟨orbit,inj⟩ := (v.2 f hf).2 (y f) (hy f hf)
  apply card_bij (fun i _ => φ i • y f)
  · intro i hi
    obtain ⟨h,k⟩ := mem_filter.mp hi
    refine mem_inter.mpr ⟨?_,mem_inter.mpr ⟨?_,?_⟩⟩
    · rw [← orbit]; exact mem_image.mpr ⟨φ i,mem_univ _,rfl⟩
    · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    · exact mem_filter.mpr ⟨mem_univ _,(translate φ add R act _ _ _ _).mp k⟩
  · intro i _ j _ e
    exact φ.injective (inj e)
  · intro z hz
    obtain ⟨h,k⟩ := mem_inter.mp hz
    rw [← orbit] at h
    obtain ⟨g,_,rfl⟩ := mem_image.mp h
    obtain ⟨i,rfl⟩ := φ.surjective g
    refine ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩,rfl⟩
    · exact (mem_filter.mp (mem_inter.mp k).1).2
    · exact (translate φ add R act _ _ _ _).mpr (mem_filter.mp (mem_inter.mp k).2).2

open Classical in
private theorem balance (R : P → B → Prop) (r : regular (flip R)) (u : partitioned G R)
    (x z : P) (hx : x ∈ fixed G P) (hz : z ∈ fixed G P)
    (b d : B) (hb : b ∈ moving G R x) (hd : d ∈ moving G R z) :
    ((pencil (flip R) b ∩ pencil (flip R) d) \ fixed G P).card +
      (if x = z then 1 else 0) = if b = d then 11 else 2 := by
  let T := pencil (flip R) b ∩ pencil (flip R) d
  have fixedPart : T ∩ fixed G P = if x = z then {x} else ∅ := by
    ext w
    have e : w ∈ T ∩ fixed G P ↔ x = z ∧ w = x := by
      constructor
      · intro hw
        obtain ⟨ht,fw⟩ := mem_inter.mp hw
        have wb : b ∈ moving G R w := mem_sdiff.mpr
          ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_inter.mp ht).1).2⟩,
            (mem_sdiff.mp hb).2⟩
        have wd : d ∈ moving G R w := mem_sdiff.mpr
          ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_inter.mp ht).2).2⟩,
            (mem_sdiff.mp hd).2⟩
        have wx := (u.1 b (mem_sdiff.mp hb).2).unique ⟨fw,wb⟩ ⟨hx,hb⟩
        have wz := (u.1 d (mem_sdiff.mp hd).2).unique ⟨fw,wd⟩ ⟨hz,hd⟩
        exact ⟨wx.symm.trans wz,wx⟩
      · rintro ⟨rfl,rfl⟩
        exact mem_inter.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
          (mem_filter.mp (mem_sdiff.mp hb).1).2⟩,mem_filter.mpr ⟨mem_univ _,
          (mem_filter.mp (mem_sdiff.mp hd).1).2⟩⟩,hx⟩
    rw [e]
    by_cases h : x = z <;> simp [h]
  have size : T.card = if b = d then 11 else 2 := by
    split
    · subst d; simpa [T] using r.1 b
    · exact r.2 b d ‹b ≠ d›
  have k := card_sdiff_add_card_inter T (fixed G P)
  rw [fixedPart,size] at k
  by_cases e : x = z <;> simpa [T,e] using k

open Classical in
def counts (φ : Fin 7 ≃ G) (R : P → B → Prop) (y : B → P) : Prop :=
  ∀ x ∈ fixed G P, ∀ z ∈ fixed G P, ∀ b ∈ moving G R x, ∀ c ∈ moving G R z,
    ∀ t : Fin 7,
      (multiplicity φ R y b c t + (if x = z then 1 else 0) =
        if b = φ t • c then 11 else 2) ∧
      (x ≠ z → multiplicity φ R y b c t = 2) ∧
      (b = c → multiplicity φ R y b c t = if t = 0 then 10 else 1)

theorem orbit_differences {G P B : Type} [Group G] [Fintype G] [Fintype P] [Fintype B]
    [MulAction G P] [MulAction G B] (φ : Fin 7 ≃ G)
    (add : ∀ i j, φ (i + j) = φ i * φ j) (R : P → B → Prop)
    (act : ∀ (g : G) x b, R x b → R (g • x) (g • b)) :
    (∀ y c t i, i - t ∈ shifts φ R y c ↔ R (φ i • y) (φ t • c)) ∧
    (regular (flip R) → partitioned G R → partitioned G (flip R) →
      ∀ y : B → P, (∀ f ∈ fixed G B, y f ∈ moving G (flip R) f) → counts φ R y) := by
  classical
  refine ⟨translate φ add R act,?_⟩
  intro r u v y hy x hx z hz b hb c hc t
  obtain ⟨eq,inj⟩ := (u.2 z hz).2 c hc
  have hd : φ t • c ∈ moving G R z := by
    rw [← eq]; exact mem_image.mpr ⟨φ t,mem_univ _,rfl⟩
  have h := balance R r u x z hx hz b _ hb hd
  rw [← total φ add R act v y hy b c t] at h
  refine ⟨h,?_,?_⟩
  · intro ne
    have nd : b ≠ φ t • c := by
      intro e
      exact ne ((u.1 b (mem_sdiff.mp hb).2).unique ⟨hx,hb⟩ ⟨hz,e.symm ▸ hd⟩)
    simpa [ne,nd] using h
  · rintro rfl
    have e := (u.1 b (mem_sdiff.mp hb).2).unique ⟨hx,hb⟩ ⟨hz,hc⟩
    have zero : φ 0 = 1 := mul_left_cancel (a := φ 0) (by rw [← add,zero_add,mul_one])
    have iff0 : b = φ t • b ↔ t = 0 := by
      constructor
      · intro k
        exact φ.injective (inj (by change φ t • b = φ 0 • b; rw [zero,one_smul]; exact k.symm))
      · intro k; rw [k,zero,one_smul]
    simp only [e,ite_true,iff0] at h
    split <;> split at h <;> omega

end
end CPECCBridge.Biplane.FixedTraces
