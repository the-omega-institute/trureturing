/- GID: D5/S3/FiniteGroups/LeeSquareCompression
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/LeeSquareCompression
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Integral square lifting and residue compression for arbitrary Lee covers. -/

import D5.S3.FiniteGroups.BajnokBeattyCayleyNecessity

/-! Integer square representatives and relation-lattice compression. -/

set_option autoImplicit false

namespace D5.S3.FiniteGroups.LeeSquareCompression

open NearSquareLatticeRigidity BajnokBeattyCayleyNecessity

/-- Every coset has a representative in the centered integer square. -/
def SquareCovers (L : Submodule ℤ Plane) (s : ℤ) : Prop :=
  ∀ z : Plane, ∃ r : Plane, (|r 0| ≤ s ∧ |r 1| ≤ s) ∧ z - r ∈ L

private theorem lee_iff_square (x y s : ℤ) :
    |x| + |y| ≤ s ↔ |x+y| ≤ s ∧ |x-y| ≤ s := by
  simp only [abs_le]
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  all_goals simp only [abs_of_nonneg, abs_of_nonpos, hx, hy]
  all_goals omega

private theorem parity_preimage (z : Plane) (hz : 2 ∣ z 0 + z 1) :
    ∃ w : Plane, sumDiff w = z := by
  obtain ⟨a, ha⟩ := hz
  refine ⟨![a, z 0-a], ?_⟩
  ext i
  fin_cases i <;> simp [sumDiff] <;> omega

private theorem covered_range (K : Submodule ℤ Plane) {s : ℤ}
    (hcover : ∀ z : Plane, ∃ r : Plane, |r 0|+|r 1| ≤ s ∧ z-r ∈ K)
    {z : Plane} (hz : 2 ∣ z 0+z 1) :
    ∃ r : Plane, (|r 0| ≤ s ∧ |r 1| ≤ s) ∧ z-r ∈ K.map sumDiff := by
  obtain ⟨w, hw⟩ := parity_preimage z hz
  obtain ⟨r, hr, hm⟩ := hcover w
  refine ⟨sumDiff r, (lee_iff_square _ _ _).mp hr, ?_⟩
  exact ⟨w-r, hm, by rw [map_sub, hw]⟩

/-- A hole in the lifted square forces the radius plus one to be divisible by
any odd common coordinate divisor of the original relation lattice. -/
theorem square_hole_forces_radius_divisibility
    (K : Submodule ℤ Plane) {c s : ℤ} (hc : Odd c)
    (hdiv : ∀ z ∈ K, c ∣ z 0 ∧ c ∣ z 1)
    (hcover : ∀ z : Plane, ∃ r : Plane, |r 0|+|r 1| ≤ s ∧ z-r ∈ K)
    (hhole : ¬ SquareCovers (K.map sumDiff) s) : c ∣ s+1 := by
  classical
  obtain ⟨z, hz⟩ := not_forall.mp hhole
  have hzpar : ¬ 2 ∣ z 0+z 1 := by
    intro hp
    exact hz (covered_range K hcover hp)
  have hpminus : 2 ∣ (z-(![1,0] : Plane)) 0 + (z-(![1,0] : Plane)) 1 := by
    simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, sub_zero]
    omega
  have hpplus : 2 ∣ (z+(![1,0] : Plane)) 0 + (z+(![1,0] : Plane)) 1 := by
    simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, add_zero]
    omega
  obtain ⟨a, ha, hma⟩ := covered_range K hcover hpminus
  obtain ⟨b, hb, hmb⟩ := covered_range K hcover hpplus
  have hax : a 0 = s := by
    by_contra hn
    apply hz
    refine ⟨a+![1,0], ?_, ?_⟩
    · simpa only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, add_zero] using
        (show |a 0+1| ≤ s ∧ |a 1| ≤ s from ⟨by
          have := abs_le.mp ha.1
          apply abs_le.mpr
          omega, ha.2⟩)
    · convert hma using 1 <;> abel
  have hbx : b 0 = -s := by
    by_contra hn
    apply hz
    refine ⟨b-![1,0], ?_, ?_⟩
    · simpa only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, sub_zero] using
        (show |b 0-1| ≤ s ∧ |b 1| ≤ s from ⟨by
          have := abs_le.mp hb.1
          apply abs_le.mpr
          omega, hb.2⟩)
    · convert hmb using 1 <;> abel
  obtain ⟨u, hu, heu⟩ := hma
  obtain ⟨v, hv, hev⟩ := hmb
  have hdu : c ∣ (sumDiff u) 0 := (hdiv u hu).1.add (hdiv u hu).2
  have hdv : c ∣ (sumDiff v) 0 := (hdiv v hv).1.add (hdiv v hv).2
  have hcoordu := congrFun heu 0
  have hcoordv := congrFun hev 0
  have htwice : c ∣ 2*(s+1) := by
    convert hdv.sub hdu using 1
    simp only [Pi.sub_apply, Pi.add_apply, Matrix.cons_val_zero] at hcoordu hcoordv
    omega
  obtain ⟨d, hd⟩ := hc
  obtain ⟨e, he⟩ := htwice
  refine ⟨(s+1)-d*e, ?_⟩
  linear_combination -(s+1)*hd - d*he

/-- The invariant-factor target; both cyclic factors are multiples of `c`. -/
abbrev Target (c k : ℕ) := ZMod c × ZMod (c*k)

private def reduceTarget (c k : ℕ) : Target c k →+ (Fin 2 → ZMod c) where
  toFun g := ![g.1, ZMod.castHom (dvd_mul_right c k) (ZMod c) g.2]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' g h := by ext i; fin_cases i <;> simp

private theorem reduceTarget_surjective (c k : ℕ) :
    Function.Surjective (reduceTarget c k) := by
  intro z
  obtain ⟨a, ha⟩ := ZMod.castHom_surjective (dvd_mul_right c k) (z 1)
  refine ⟨(z 0, a), ?_⟩
  ext i
  fin_cases i
  · rfl
  · exact ha

/-- For every surjective coefficient map, relations are coordinatewise divisible
by the first invariant factor. No generator normal form is imposed. -/
theorem kernel_coordinates_dvd {c k : ℕ} (hc : 0 < c)
    (f : Plane →+ Target c k) (hf : Function.Surjective f)
    {z : Plane} (hz : f z = 0) : (c : ℤ) ∣ z 0 ∧ (c : ℤ) ∣ z 1 := by
  letI : NeZero c := ⟨by omega⟩
  let g := (reduceTarget c k).comp f
  let B := Pi.basisFun (ZMod c) (Fin 2)
  let A : (Fin 2 → ZMod c) →ₗ[ZMod c] (Fin 2 → ZMod c) :=
    B.constr (ZMod c) ![g ![1, 0], g ![0, 1]]
  have hA : ∀ w : Plane, A (fun i => (w i : ZMod c)) = g w := by
    intro w
    calc
      _ = (w 0 : ZMod c) • g ![1, 0] + (w 1 : ZMod c) • g ![0, 1] := by
        simp [A, B, Module.Basis.constr_apply_fintype, Fin.sum_univ_two]
      _ = w 0 • g ![1, 0] + w 1 • g ![0, 1] := by
        simp only [Int.cast_smul_eq_zsmul]
      _ = g (w 0 • ![1, 0] + w 1 • ![0, 1]) := by
        rw [map_add, map_zsmul, map_zsmul]
      _ = g w := by
        congr 1
        ext i
        fin_cases i <;> simp
  have hsurj : Function.Surjective A := by
    intro v
    obtain ⟨w, hw⟩ := (reduceTarget_surjective c k).comp hf v
    exact ⟨fun i => (w i : ZMod c), (hA w).trans hw⟩
  have hinj : Function.Injective A := Finite.injective_iff_surjective.mpr hsurj
  have he : (fun i => (z i : ZMod c)) = 0 := by
    apply hinj
    rw [hA]
    simp [g, hz]
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun he 0),
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun he 1)⟩

private theorem kernel_index {c k : ℕ} (f : Plane →+ Target c k)
    (hf : Function.Surjective f) : f.ker.index = c^2*k := by
  rw [AddSubgroup.index_ker, f.range_eq_top_of_surjective hf, AddSubgroup.card_top]
  simp [Target, Nat.card_prod, Nat.card_zmod]
  ring

private abbrev LeeCode (r : ℕ) :=
  (Fin (r+1) × Fin (r+1)) ⊕ (Fin r × Fin r)

private def decodeLee (r : ℕ) : LeeCode r → Plane
  | .inl (a,b) => ![(a : ℤ)+(b : ℤ)-r, (a : ℤ)-(b : ℤ)]
  | .inr (a,b) => ![(a : ℤ)+(b : ℤ)+1-r, (a : ℤ)-(b : ℤ)]

private theorem leeCode_complete {r : ℕ} {z : Plane}
    (hz : |z 0|+|z 1| ≤ (r : ℤ)) : ∃ a : LeeCode r, decodeLee r a = z := by
  have hs := (lee_iff_square _ _ _).mp hz
  have h0 := abs_le.mp hs.1
  have h1 := abs_le.mp hs.2
  let u := z 0+z 1+r
  let v := z 0-z 1+r
  have hu : 0 ≤ u ∧ u ≤ 2*r := by dsimp [u]; omega
  have hv : 0 ≤ v ∧ v ≤ 2*r := by dsimp [v]; omega
  by_cases hp : u % 2 = 0
  · have hvp : v % 2 = 0 := by dsimp [u,v] at *; omega
    let a : Fin (r+1) := ⟨(u/2).toNat, by omega⟩
    let b : Fin (r+1) := ⟨(v/2).toNat, by omega⟩
    refine ⟨.inl (a,b), ?_⟩
    ext i
    fin_cases i <;> simp [decodeLee, a, b] <;> dsimp [u,v] at * <;> omega
  · have hvp : v % 2 = 1 := by dsimp [u,v] at *; omega
    let a : Fin r := ⟨(u/2).toNat, by omega⟩
    let b : Fin r := ⟨(v/2).toNat, by omega⟩
    refine ⟨.inr (a,b), ?_⟩
    ext i
    fin_cases i <;> simp [decodeLee, a, b] <;> dsimp [u,v] at * <;> omega

private def dilation (c : ℤ) : Plane →ₗ[ℤ] Plane := c • LinearMap.id

private theorem scaled_cover (K : Submodule ℤ Plane) {c q : ℤ} (hc : 0 < c)
    (hdiv : ∀ z ∈ K, c ∣ z 0 ∧ c ∣ z 1)
    (hcover : ∀ z : Plane, ∃ r : Plane, |r 0|+|r 1| ≤ c*q-1 ∧ z-r ∈ K) :
    ∀ z : Plane, ∃ r : Plane, |r 0|+|r 1| ≤ q-1 ∧
      z-r ∈ K.comap (dilation c) := by
  intro z
  obtain ⟨w, hw, hm⟩ := hcover (c • z)
  obtain ⟨hx, hy⟩ := hdiv _ hm
  have hcx : c ∣ w 0 := by
    have ht : c ∣ (c • z) 0 := by exact dvd_mul_right c (z 0)
    have : c ∣ (c • z) 0 - w 0 := hx
    simpa using ht.sub this
  have hcy : c ∣ w 1 := by
    have ht : c ∣ (c • z) 1 := by exact dvd_mul_right c (z 1)
    have : c ∣ (c • z) 1 - w 1 := hy
    simpa using ht.sub this
  obtain ⟨x,hx⟩ := hcx
  obtain ⟨y,hy⟩ := hcy
  have he : w = c • (![x,y] : Plane) := by
    ext i
    fin_cases i <;> simp [hx,hy]
  refine ⟨![x,y], ?_, ?_⟩
  · change |x|+|y| ≤ q-1
    have hw' : c*(|x|+|y|) ≤ c*q-1 := by
      simpa [he, abs_mul, abs_of_pos hc, mul_add] using hw
    nlinarith
  · change c • (z-![x,y]) ∈ K
    rw [smul_sub, ← he]
    exact hm

private theorem lee_index_bound (K : Submodule ℤ Plane) {r : ℕ}
    (hcover : ∀ z : Plane, ∃ w : Plane, |w 0|+|w 1| ≤ (r : ℤ) ∧ z-w ∈ K) :
    K.toAddSubgroup.index ≤ (r+1)^2+r^2 := by
  let f : LeeCode r → Plane ⧸ K := fun a => Submodule.Quotient.mk (decodeLee r a)
  have hf : Function.Surjective f := by
    intro g
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective K g
    obtain ⟨w,hw,hm⟩ := hcover z
    obtain ⟨a,ha⟩ := leeCode_complete hw
    refine ⟨a, ?_⟩
    change Submodule.Quotient.mk (decodeLee r a) = Submodule.Quotient.mk z
    rw [ha]
    exact (Submodule.Quotient.eq K).mpr (by simpa only [neg_sub] using K.neg_mem hm)
  change Nat.card (Plane ⧸ K) ≤ _
  have hi := Nat.card_le_card_of_surjective f hf
  simpa [f, LeeCode, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_prod, pow_two] using hi

private theorem dilation_injective {c : ℤ} (hc : c ≠ 0) :
    Function.Injective (dilation c) := by
  intro x y h
  ext i
  have hi := congrFun h i
  change c*x i = c*y i at hi
  exact mul_left_cancel₀ hc hi

private theorem dilation_index (c : ℤ) (hc : c ≠ 0) :
    (dilation c).range.toAddSubgroup.index = c.natAbs^2 := by
  have h := Submodule.natAbs_det_equiv (dilation c).range
    (LinearEquiv.ofInjective (dilation c) (dilation_injective hc))
  change (LinearMap.det (dilation c)).natAbs =
    Nat.card (Plane ⧸ (dilation c).range) at h
  change Nat.card (Plane ⧸ (dilation c).range) = _
  simpa only [dilation, LinearMap.det_smul, LinearMap.det_id, Module.finrank_pi,
    Fintype.card_fin, mul_one, Int.natAbs_pow] using h.symm

private theorem scaled_index (K : Submodule ℤ Plane) {c : ℤ} (hc : c ≠ 0)
    (hdiv : ∀ z ∈ K, c ∣ z 0 ∧ c ∣ z 1) :
    K.toAddSubgroup.index =
      (K.comap (dilation c)).toAddSubgroup.index*c.natAbs^2 := by
  have hm : (K.comap (dilation c)).map (dilation c) = K := by
    apply le_antisymm
    · rintro z ⟨w,hw,rfl⟩
      exact hw
    · intro z hz
      obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := hdiv z hz
      have he : dilation c ![x,y] = z := by
        ext i
        fin_cases i <;> simp [dilation] <;> omega
      exact ⟨![x,y], by change dilation c ![x,y] ∈ K; rw [he]; exact hz, he⟩
  have hi := AddSubgroup.index_map_of_injective
    (H := (K.comap (dilation c)).toAddSubgroup)
    (f := (dilation c).toAddMonoidHom) (dilation_injective hc)
  change ((K.comap (dilation c)).map (dilation c)).toAddSubgroup.index =
    (K.comap (dilation c)).toAddSubgroup.index*
      (dilation c).range.toAddSubgroup.index at hi
  rwa [hm, dilation_index c hc] at hi

/-- Above the quadratic order threshold, every odd-divisible Lee relation lattice
lifts to a cover by the full integer square. The radius-two boundary is excluded. -/
theorem large_index_square_lift (K : Submodule ℤ Plane) {c s : ℤ}
    (hc : 3 ≤ c) (hcodd : Odd c) (hs : 3 ≤ s)
    (hdiv : ∀ z ∈ K, c ∣ z 0 ∧ c ∣ z 1)
    (hcover : ∀ z : Plane, ∃ r : Plane, |r 0|+|r 1| ≤ s ∧ z-r ∈ K)
    (hindex : 2*s^2 < (K.toAddSubgroup.index : ℤ)) :
    SquareCovers (K.map sumDiff) s := by
  by_contra hh
  obtain ⟨q,hq⟩ := square_hole_forces_radius_divisibility K hcodd hdiv hcover hh
  have hqpos : 1 ≤ q := by nlinarith
  let L := K.comap (dilation c)
  have hcovL : ∀ z : Plane, ∃ r : Plane, |r 0|+|r 1| ≤ q-1 ∧ z-r ∈ L := by
    apply scaled_cover K (by omega) hdiv
    intro z
    obtain ⟨r,hr,hm⟩ := hcover z
    exact ⟨r, by omega, hm⟩
  let r := (q-1).toNat
  have hr : (r : ℤ) = q-1 := by dsimp [r]; omega
  have hbound := lee_index_bound L (r := r) (by simpa [hr] using hcovL)
  have hboundZ : (L.toAddSubgroup.index : ℤ) ≤ 2*q^2-2*q+1 := by
    have hh := Int.ofNat_le.mpr hbound
    push_cast at hh
    rw [hr] at hh
    nlinarith
  have hi := scaled_index K (c := c) (by omega) hdiv
  have hiZ : (K.toAddSubgroup.index : ℤ) = (L.toAddSubgroup.index : ℤ)*c^2 := by
    have hh := congrArg (fun n : ℕ => (n : ℤ)) hi
    simpa [L, Int.natCast_natAbs, abs_of_pos (show 0 < c by omega)] using hh
  have hupper : (K.toAddSubgroup.index : ℤ) ≤ c^2*(2*q^2-2*q+1) := by
    nlinarith [mul_le_mul_of_nonneg_right hboundZ (sq_nonneg c)]
  have hstrict : c^2*(2*q^2-2*q+1) < 2*s^2 := by
    have hs' : s = c*q-1 := by omega
    rw [hs']
    by_cases hc3 : c = 3
    · subst c
      have hq2 : 2 ≤ q := by omega
      nlinarith
    · have hc4 : 4 ≤ c := by omega
      have hnonneg : 0 ≤ (q-1)*(2*c*(c-2)) :=
        mul_nonneg (by omega) (mul_nonneg (by omega) (by omega))
      have hsmall : 0 ≤ (c-4)*c := mul_nonneg (by omega) (by omega)
      nlinarith
  omega

end D5.S3.FiniteGroups.LeeSquareCompression
