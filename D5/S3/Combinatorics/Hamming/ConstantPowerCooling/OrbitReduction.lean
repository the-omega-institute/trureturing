/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OrbitReduction
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/OrbitReduction
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Construct the cyclic row system from a fixed point. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.OrbitDifferences

/-! Power coordinates and simultaneous representatives for exterior fibers. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane.FixedTraces

open Finset

noncomputable section

private theorem representatives {G P B : Type} [Group G] [Fintype G] [Fintype P] [Fintype B]
    [MulAction G P] [MulAction G B] (R : P → B → Prop) (u : partitioned G R)
    (m : ∃ b : B, b ∉ fixed G B) :
    ∃ b : P → B, ∀ x ∈ fixed G P, b x ∈ moving G R x := by
  classical
  obtain ⟨b, _⟩ := m
  have h : ∀ x : P, ∃ c : B, x ∈ fixed G P → c ∈ moving G R x := by
    intro x
    by_cases hx : x ∈ fixed G P
    · obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (moving G R x).card by
        rw [(u.2 x hx).1]; decide)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨b, fun e => (hx e).elim⟩
  exact Classical.axiomOfChoice h

open Classical in
theorem orbit_reduction {G : Type} [Group G] [Fintype G] (ng : Fintype.card G = 7)
    (g : G) (hg : g ≠ 1) :
    ∃ φ : Fin 7 ≃ G, (∀ i, φ i = g ^ i.val) ∧ (∀ i j, φ (i + j) = φ i * φ j) ∧
    ∀ {P B : Type} [Fintype P] [Fintype B] [MulAction G P] [MulAction G B]
      (R : P → B → Prop), Fintype.card P = 56 → Fintype.card B = 56 →
      regular R → regular (flip R) →
      (∀ (h : G) x b, R x b → R (h • x) (h • b)) →
      (∃ y : P, y ∉ fixed G P) → (∃ b : B, b ∉ fixed G B) → (fixed G P).Nonempty →
      trace R (fixed G P) (fixed G B) ∧ trace (flip R) (fixed G B) (fixed G P) ∧
      (fixed G P).card = 7 ∧ (fixed G B).card = 7 ∧
      partitioned G R ∧ partitioned G (flip R) ∧
      (∃ b : P → B, ∀ x ∈ fixed G P, b x ∈ moving G R x) ∧
      (∃ y : B → P, ∀ f ∈ fixed G B, y f ∈ moving G (flip R) f) ∧
      (∀ x ∈ fixed G P, ∀ f ∈ fixed G B, ∀ b ∈ moving G R x, ∀ y ∈ moving G (flip R) f,
        (shifts φ R y b).card + (if R x f then 1 else 0) = 2) ∧
      ∀ y : B → P, (∀ f ∈ fixed G B, y f ∈ moving G (flip R) f) → counts φ R y := by
  classical
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have o : orderOf g = 7 := orderOf_eq_prime (by rw [← ng]; exact pow_card_eq_one) hg
  have inj : Function.Injective (fun i : Fin 7 => g ^ i.val) := by
    intro i j e
    apply Fin.ext
    exact pow_injOn_Iio_orderOf (x := g)
      (show i.val < orderOf g by rw [o]; exact i.isLt)
      (show j.val < orderOf g by rw [o]; exact j.isLt) e
  let φ : Fin 7 ≃ G := Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj, by simp [ng]⟩)
  have add : ∀ i j, φ (i + j) = φ i * φ j := by
    intro i j
    change g ^ (i + j).val = g ^ i.val * g ^ j.val
    rw [Fin.val_add, ← pow_add]
    simpa only [o] using pow_mod_orderOf g (i.val + j.val)
  refine ⟨φ,fun _ => rfl,add,?_⟩
  intro P B _ _ _ _ R np nb r s a m n h
  have p : IsPGroup 7 G := IsPGroup.of_card (n := 1) (by
    rw [Nat.card_eq_fintype_card,ng,pow_one])
  obtain ⟨t,w,e⟩ := (fixed_traces p).2 R r s a m n
  obtain ⟨cp,cb⟩ := e.resolve_left (fun q => h.ne_empty q.1)
  obtain ⟨u,v,k⟩ := (exterior_orbits R a).2 ng np nb r s t w cp cb
  refine ⟨t,w,cp,cb,u,v,representatives R u n,representatives (flip R) v m,?_,
    (orbit_differences φ add R a).2 s u v⟩
  intro x hx f hf b hb y hy
  have eq : (shifts φ R y b).card = (offsets G R y b).card := by
    apply card_bij (fun i _ => φ i)
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    · exact fun _ _ _ _ e => φ.injective e
    · intro j hj
      obtain ⟨i,rfl⟩ := φ.surjective j
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩,rfl⟩
  rw [eq]
  exact k x hx f hf b hb y hy

end

end CPECCBridge.Biplane.FixedTraces
