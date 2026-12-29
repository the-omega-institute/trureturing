/- GID: D5/S3/Combinatorics/Probability/ShearObserverGroup
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/ShearObserverGroup
   mirror-E: none(waiver:finite-shear-group-double-coset-geometry)
   anchors: []
   utility: none
   digest: Explicit finite cyclic shear group, central commutator, and exact actual double-coset order and residue separation. -/
import D5.S3.Combinatorics.Probability.RepeatedRowDoubleCosets
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace D5.S3.Combinatorics.Probability.ShearObserverGroup

open Finset
open D5.S3.Combinatorics.Probability.GroupProductMarginal
open D5.S3.Combinatorics.Probability.BothOrderGroupMarginal
open D5.S3.Combinatorics.Probability.TwistedOrderCompletion
open D5.S3.Combinatorics.Probability.RepeatedRowOrderHoles
open D5.S3.Combinatorics.Probability.RepeatedRowDoubleCosets

noncomputable section

structure Shear (N : ℕ) where
  u : ZMod N
  v : ZMod N
  k : ZMod N
  deriving DecidableEq

@[ext] theorem Shear.ext {N : ℕ} {x y : Shear N}
    (hu : x.u=y.u) (hv : x.v=y.v) (hk : x.k=y.k) : x=y := by
  cases x; cases y; simp_all

variable {N : ℕ}

def tripleEquiv : Shear N ≃ ZMod N × ZMod N × ZMod N where
  toFun x := (x.u,x.v,x.k)
  invFun x := ⟨x.1,x.2.1,x.2.2⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

instance [NeZero N] : Fintype (Shear N) := Fintype.ofEquiv _ tripleEquiv.symm

def shearMul (x y : Shear N) : Shear N :=
  ⟨x.u+y.u,x.v+y.v+x.k*y.u,x.k+y.k⟩

def shearOne : Shear N := ⟨0,0,0⟩

def shearInv (x : Shear N) : Shear N :=
  ⟨-x.u,-x.v+x.k*x.u,-x.k⟩

instance : Group (Shear N) where
  mul := shearMul
  one := shearOne
  inv := shearInv
  mul_assoc x y z := by
    change shearMul (shearMul x y) z=shearMul x (shearMul y z)
    apply Shear.ext <;> dsimp [shearMul] <;> ring
  one_mul x := by
    change shearMul shearOne x=x
    apply Shear.ext <;> dsimp [shearMul,shearOne] <;> ring
  mul_one x := by
    change shearMul x shearOne=x
    apply Shear.ext <;> dsimp [shearMul,shearOne] <;> ring
  inv_mul_cancel x := by
    change shearMul (shearInv x) x=shearOne
    apply Shear.ext <;> dsimp [shearMul,shearOne,shearInv] <;> ring

@[simp] theorem mul_u (x y : Shear N) : (x*y).u=x.u+y.u := rfl
@[simp] theorem mul_v (x y : Shear N) : (x*y).v=x.v+y.v+x.k*y.u := rfl
@[simp] theorem mul_k (x y : Shear N) : (x*y).k=x.k+y.k := rfl
@[simp] theorem inv_u (x : Shear N) : x⁻¹.u = -x.u := rfl
@[simp] theorem inv_v (x : Shear N) : x⁻¹.v = -x.v+x.k*x.u := rfl
@[simp] theorem inv_k (x : Shear N) : x⁻¹.k = -x.k := rfl
@[simp] theorem one_u : (1 : Shear N).u=0 := rfl
@[simp] theorem one_v : (1 : Shear N).v=0 := rfl
@[simp] theorem one_k : (1 : Shear N).k=0 := rfl

theorem shear_card [NeZero N] : Fintype.card (Shear N)=N^3 := by
  rw [Fintype.card_congr (tripleEquiv (N:=N)),Fintype.card_prod,Fintype.card_prod,ZMod.card]
  ring

def central (a : ZMod N) : Shear N := ⟨0,a,0⟩

theorem central_commute (a : ZMod N) (x : Shear N) : Commute (central a) x := by
  change central a*x=x*central a
  apply Shear.ext
  · simp [central]
  · simp [central]; ring
  · simp [central]

theorem commutator_formula (x y : Shear N) :
    x*y*x⁻¹*y⁻¹=central (x.k*y.u-y.k*x.u) := by
  apply Shear.ext
  · simp [central]
  · simp [central]; ring
  · simp [central]

theorem all_commutators_central (x y z : Shear N) : Commute (x*y*x⁻¹*y⁻¹) z := by
  rw [commutator_formula]
  exact central_commute _ _

/-- The derived subgroup is central, hence the third lower commutator subgroup
is trivial. This is the concrete group-theoretic class-two condition. -/
theorem shear_derived_central :
    commutator (Shear N)≤Subgroup.center (Shear N) := by
  rw [_root_.commutator_def,Subgroup.commutator_le]
  intro x _ y _
  apply Subgroup.mem_center_iff.mpr
  intro z
  change z*(x*y*x⁻¹*y⁻¹)=(x*y*x⁻¹*y⁻¹)*z
  exact (all_commutators_central x y z).eq.symm

theorem shear_third_commutator_trivial :
    ⁅commutator (Shear N),(⊤ : Subgroup (Shear N))⁆=⊥ := by
  apply le_antisymm _ bot_le
  apply Subgroup.commutator_le.mpr
  intro x hx y _
  have hc := Subgroup.mem_center_iff.mp (shear_derived_central hx) y
  exact Subgroup.mem_bot.mpr (commutatorElement_eq_one_iff_mul_comm.mpr hc.symm)

def horizontal (a : ZMod N) : Shear N := ⟨a,0,0⟩

def rotor : Shear N := horizontal 1

def horizontalHom : Multiplicative (ZMod N) →* Shear N where
  toFun a := horizontal a.toAdd
  map_one' := rfl
  map_mul' a b := by
    apply Shear.ext <;> simp [horizontal]

theorem rotor_zpow (i : ℤ) : (rotor : Shear N)^i=horizontal (i:ZMod N) := by
  change (horizontalHom (Multiplicative.ofAdd 1))^i=_
  rw [←map_zpow]
  change horizontal (i • (1:ZMod N))=_
  simp

theorem horizontal_mem_zpowers [NeZero N] (a : ZMod N) :
    horizontal a∈Subgroup.zpowers (rotor : Shear N) := by
  apply Subgroup.mem_zpowers_iff.mpr
  refine ⟨(a.val:ℤ),?_⟩
  rw [rotor_zpow,Int.cast_natCast,ZMod.natCast_zmod_val]

theorem mem_rotor_zpowers_iff [NeZero N] (x : Shear N) :
    x∈Subgroup.zpowers (rotor : Shear N) ↔ x.v=0 ∧ x.k=0 := by
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp h
    rw [rotor_zpow]; exact ⟨rfl,rfl⟩
  · rintro ⟨hv,hk⟩
    have hx : x=horizontal x.u := by
      apply Shear.ext
      · rfl
      · exact hv
      · exact hk
    rw [hx]
    exact horizontal_mem_zpowers _

/-- The actual two-shift orbit is exactly the horizontal cyclic double coset. -/
theorem shear_shiftOrbit_iff [NeZero N] (y z : Shear N) :
    ShiftOrbit (rotor : Shear N) rotor y z ↔
      z.k=y.k ∧ z.v-y.v∈ AddSubgroup.zmultiples y.k := by
  rw [shiftOrbit_iff_doubleCoset]
  constructor
  · rintro ⟨a,b,rfl⟩
    have ha := (mem_rotor_zpowers_iff (a:Shear N)).mp a.property
    have hb := (mem_rotor_zpowers_iff (b:Shear N)).mp b.property
    have hha : (a:Shear N)=horizontal a.val.u := by
      apply Shear.ext
      · rfl
      · exact ha.1
      · exact ha.2
    have hhb : (b:Shear N)=horizontal b.val.u := by
      apply Shear.ext
      · rfl
      · exact hb.1
      · exact hb.2
    rw [hha,hhb]
    refine ⟨by simp [horizontal],?_⟩
    apply AddSubgroup.mem_zmultiples_iff.mpr
    refine ⟨(b.val.u.val:ℤ),?_⟩
    rw [zsmul_eq_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
    simp [horizontal]
    ring
  · rintro ⟨hk,hv⟩
    obtain ⟨i,hi⟩ := AddSubgroup.mem_zmultiples_iff.mp hv
    let b : ZMod N := i
    let a : ZMod N := z.u-y.u-b
    refine ⟨⟨horizontal a,horizontal_mem_zpowers a⟩,
      ⟨horizontal b,horizontal_mem_zpowers b⟩,?_⟩
    apply Shear.ext
    · simp [horizontal,a]; ring
    · simp [horizontal,b]
      rw [zsmul_eq_mul] at hi
      calc
        z.v = y.v+(z.v-y.v) := by ring
        _ = y.v+(i:ZMod N)*y.k := by rw [hi]
        _ = _ := by ring
    · simp [horizontal,hk]

/-- Actual orbit coordinates: one free horizontal entry and one element of the
cyclic additive residue subgroup. -/
def shearOrbitEquiv [NeZero N] (y : Shear N) :
    {z : Shear N // ShiftOrbit (rotor : Shear N) rotor y z} ≃
      ZMod N × AddSubgroup.zmultiples y.k where
  toFun z := (z.val.u,⟨z.val.v-y.v,(shear_shiftOrbit_iff y z.val).mp z.property |>.2⟩)
  invFun q := ⟨⟨q.1,y.v+q.2.val,y.k⟩,
    (shear_shiftOrbit_iff y _).mpr ⟨rfl,by simp [q.2.property]⟩⟩
  left_inv z := by
    apply Subtype.ext
    apply Shear.ext
    · rfl
    · dsimp; ring
    · exact ((shear_shiftOrbit_iff y z.val).mp z.property).1.symm
  right_inv q := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      dsimp
      ring

theorem shear_orbit_card [NeZero N] (y : Shear N) :
    Nat.card {z : Shear N // ShiftOrbit (rotor : Shear N) rotor y z}
      = N * addOrderOf y.k := by
  rw [Nat.card_congr (shearOrbitEquiv y),Nat.card_prod,Nat.card_zmod,Nat.card_zmultiples]

theorem shear_orbit_card_gcd [NeZero N] (y : Shear N) :
    Nat.card {z : Shear N // ShiftOrbit (rotor : Shear N) rotor y z}
      = N * (N / N.gcd y.k.val) := by
  rw [shear_orbit_card]
  congr 1
  calc
    addOrderOf y.k=addOrderOf (y.k.val:ZMod N) := congrArg addOrderOf (ZMod.natCast_zmod_val y.k).symm
    _ = _ := ZMod.addOrderOf_coe _ (NeZero.ne N)

theorem divisor_quotient_order [NeZero N] (d : ℕ) (hd : 0<d) (hdvd : d∣N) :
    addOrderOf ((N/d:ℕ):ZMod N)=d := by
  rw [ZMod.addOrderOf_coe _ (NeZero.ne N)]
  obtain ⟨m,hm⟩ := hdvd
  rw [hm,Nat.mul_div_cancel_left m hd,Nat.gcd_eq_right (dvd_mul_left m d)]
  have hm' : 0<m := by
    by_contra h
    have he : m=0 := by omega
    exact NeZero.ne N (by simp [hm,he])
  exact Nat.mul_div_cancel d hm'

def orbitAnchor (N d j : ℕ) : Shear N := ⟨0,j,(N/d:ℕ)⟩

theorem orbitAnchor_card [NeZero N] (d j : ℕ) (hd : 0<d) (hdvd : d∣N) :
    Nat.card {z : Shear N // ShiftOrbit (rotor : Shear N) rotor (orbitAnchor N d j) z}
      = N*d := by
  rw [shear_orbit_card]
  exact congrArg (N*·) (divisor_quotient_order d hd hdvd)

theorem distinct_denominations_no_orbit [NeZero N] {d e j l : ℕ}
    (hd : 0<d) (he : 0<e) (hdd : d∣N) (hed : e∣N) (hne : d≠e) :
    ¬ ShiftOrbit (rotor : Shear N) rotor (orbitAnchor N d j) (orbitAnchor N e l) := by
  intro h
  have hk := ((shear_shiftOrbit_iff _ _).mp h).1
  have hh := congrArg addOrderOf hk
  change addOrderOf ((N/e:ℕ):ZMod N)=addOrderOf ((N/d:ℕ):ZMod N) at hh
  rw [divisor_quotient_order e he hed,divisor_quotient_order d hd hdd] at hh
  exact hne hh.symm

/-- The horizontal subgroup has precisely N elements, hence the actual rotor
has order N, including the trivial N=1 case. -/
def horizontalEquiv [NeZero N] : ZMod N ≃ Subgroup.zpowers (rotor : Shear N) where
  toFun a := ⟨horizontal a,horizontal_mem_zpowers a⟩
  invFun x := x.val.u
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    apply Shear.ext
    · rfl
    · exact ((mem_rotor_zpowers_iff x.val).mp x.property).1.symm
    · exact ((mem_rotor_zpowers_iff x.val).mp x.property).2.symm

theorem rotor_order [NeZero N] : orderOf (rotor : Shear N)=N := by
  rw [←Nat.card_zpowers]
  exact (Nat.card_congr (horizontalEquiv (N:=N))).symm.trans (Nat.card_zmod N)

theorem orbitAnchor_residue_iff [NeZero N] (d j l : ℕ) (_hd : 0<d) (hdvd : d∣N) :
    ShiftOrbit (rotor : Shear N) rotor (orbitAnchor N d j) (orbitAnchor N d l) ↔
      l%(N/d)=j%(N/d) := by
  let m := N/d
  have hmd : m∣N := Nat.div_dvd_of_dvd hdvd
  rw [shear_shiftOrbit_iff]
  change ((m:ZMod N)=(m:ZMod N) ∧
    (l:ZMod N)-(j:ZMod N)∈AddSubgroup.zmultiples (m:ZMod N)) ↔ l%m=j%m
  simp only [true_and]
  constructor
  · intro h
    obtain ⟨i,hi⟩ := AddSubgroup.mem_zmultiples_iff.mp h
    let f : ZMod N →+* ZMod m := ZMod.castHom hmd (ZMod m)
    have hh := congrArg f hi
    simp only [map_zsmul,map_natCast,map_sub,ZMod.natCast_self,zsmul_zero] at hh
    have hc : (l:ZMod m)=(j:ZMod m) := sub_eq_zero.mp hh.symm
    exact (ZMod.natCast_eq_natCast_iff' l j m).mp hc
  · intro h
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨((l/m:ℕ):ℤ)-((j/m:ℕ):ℤ),?_⟩
    have hl : (l:ZMod N)=((l%m:ℕ):ZMod N)+(m:ZMod N)*(l/m:ℕ) := by
      have hh := congrArg (fun a : ℕ => (a:ZMod N)) (Nat.mod_add_div l m).symm
      push_cast at hh
      exact hh
    have hj : (j:ZMod N)=((j%m:ℕ):ZMod N)+(m:ZMod N)*(j/m:ℕ) := by
      have hh := congrArg (fun a : ℕ => (a:ZMod N)) (Nat.mod_add_div j m).symm
      push_cast at hh
      exact hh
    rw [zsmul_eq_mul,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,hl,hj,h]
    ring

theorem distinct_residues_no_orbit [NeZero N] {d j l : ℕ}
    (hd : 0<d) (hdvd : d∣N) (hj : j<N/d) (hl : l<N/d) (hne : j≠l) :
    ¬ ShiftOrbit (rotor : Shear N) rotor (orbitAnchor N d j) (orbitAnchor N d l) := by
  intro h
  have hh := (orbitAnchor_residue_iff d j l hd hdvd).mp h
  rw [Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hj] at hh
  exact hne hh.symm

/-- Actual supplier orbit support has the exact prescribed denomination times
the rotor order, with no unrestricted support assumption. -/
theorem orbitAnchor_support_card [NeZero N] (d j : ℕ) (hd : 0<d) (hdvd : d∣N) :
    (orbitSupport (rotor : Shear N) rotor (orbitAnchor N d j)).card=N*d := by
  have e : {z : Shear N // ShiftOrbit rotor rotor (orbitAnchor N d j) z} ≃
      {z : Shear N // z∈orbitSupport rotor rotor (orbitAnchor N d j)} := {
    toFun := fun z => ⟨z.val,(mem_orbitSupport _ _ _ _).mpr z.property⟩
    invFun := fun z => ⟨z.val,(mem_orbitSupport _ _ _ _).mp z.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have h := orbitAnchor_card (N:=N) d j hd hdvd
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe] at h
  exact h

theorem orbitAnchor_intersection_card [NeZero N] (d j : ℕ)
    (hd : 0<d) (hdvd : d∣N) :
    Nat.card (OrbitIntersection (rotor : Shear N) rotor (orbitAnchor N d j))=N/d := by
  have he := orbit_card_mul_intersection (rotor : Shear N) rotor (orbitAnchor N d j)
  rw [orbitAnchor_support_card d j hd hdvd,rotor_order] at he
  have hn : 0<N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hh : d*Nat.card (OrbitIntersection (rotor : Shear N) rotor (orbitAnchor N d j))=N := by
    apply Nat.eq_of_mul_eq_mul_left hn
    simpa [Nat.mul_assoc] using he
  have hm : N/d=Nat.card (OrbitIntersection (rotor : Shear N) rotor (orbitAnchor N d j)) := by
    conv_lhs => rw [←hh]
    exact Nat.mul_div_cancel_left _ hd
  exact hm.symm

theorem distinct_anchor_support_disjoint [NeZero N] {d e j l : ℕ}
    (hd : 0<d) (he : 0<e) (hdd : d∣N) (hed : e∣N)
    (hj : j<N/d) (hl : l<N/e) (hne : (d,j)≠(e,l)) :
    Disjoint (orbitSupport (rotor : Shear N) rotor (orbitAnchor N d j))
      (orbitSupport rotor rotor (orbitAnchor N e l)) := by
  apply Finset.disjoint_left.mpr
  intro z hz hw
  have h1 := (mem_orbitSupport _ _ _ _).mp hz
  have h2 := (mem_orbitSupport _ _ _ _).mp hw
  have h : ShiftOrbit (rotor : Shear N) rotor (orbitAnchor N d j) (orbitAnchor N e l) :=
    Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ h2)
  by_cases hde : d=e
  · subst e
    have hjl : j≠l := by intro hh; exact hne (by simp [hh])
    exact distinct_residues_no_orbit hd hdd hj hl hjl h
  · exact distinct_denominations_no_orbit hd he hdd hed hde h

theorem rotor_ne_one [NeZero N] (hN : 1<N) : (rotor : Shear N)≠1 := by
  intro h
  have hh := rotor_order (N:=N)
  rw [h,orderOf_one] at hh
  omega

/-- A whole finite multiset of prescribed positive denominations can be
represented by pairwise disjoint actual observer double cosets whenever each
denomination divides N and the number of copies is at most N/d. -/
theorem exists_denomination_family [NeZero N] {ι : Type*} [Fintype ι]
    (d : ι → ℕ) (hd : ∀ i,0<d i) (hdd : ∀ i,d i∣N)
    (hbound : ∀ i,Fintype.card ι≤N/(d i)) :
    ∃ u : ι → Shear N,
      (∀ i,(orbitSupport (rotor : Shear N) rotor (u i)).card=N*d i) ∧
      (∀ i j,i≠j → Disjoint (orbitSupport rotor rotor (u i)) (orbitSupport rotor rotor (u j))) := by
  classical
  let e := Fintype.equivFin ι
  let j (i : ι) : ℕ := (e i).val
  let u (i : ι) : Shear N := orbitAnchor N (d i) (j i)
  refine ⟨u,fun i => orbitAnchor_support_card (d i) (j i) (hd i) (hdd i),?_⟩
  intro i k hik
  have hj (l : ι) : j l<N/d l := (e l).isLt.trans_le (hbound l)
  apply distinct_anchor_support_disjoint (hd i) (hd k) (hdd i) (hdd k) (hj i) (hj k)
  intro he
  apply hik
  apply e.injective
  apply Fin.ext
  exact congrArg Prod.snd he

theorem denomination_family_union_card [NeZero N] {ι : Type*} [Fintype ι]
    (d : ι → ℕ) (hd : ∀ i,0<d i) (hdd : ∀ i,d i∣N)
    (hbound : ∀ i,Fintype.card ι≤N/(d i)) :
    ∃ u : ι → Shear N,
      (∀ i,(orbitSupport (rotor : Shear N) rotor (u i)).card=N*d i) ∧
      (∀ i j,i≠j → Disjoint (orbitSupport rotor rotor (u i)) (orbitSupport rotor rotor (u j))) ∧
      (Finset.univ.biUnion fun i => orbitSupport rotor rotor (u i)).card=N*∑ i,d i := by
  classical
  obtain ⟨u,hc,hdis⟩ := exists_denomination_family d hd hdd hbound
  refine ⟨u,hc,hdis,?_⟩
  rw [Finset.card_biUnion (fun i _ j _ hij => hdis i j hij)]
  simp_rw [hc]
  rw [Finset.mul_sum]

/-- A sufficiently large common modulus exists for every finite positive
denomination list, including repeated entries. -/
theorem exists_denominator_scale {ι : Type*} [Fintype ι] (d : ι → ℕ)
    (hd : ∀ i,0<d i) :
    ∃ N : ℕ, 1<N ∧ ∀ i,d i∣N ∧ Fintype.card ι≤N/(d i) := by
  classical
  let P := ∏ i : ι,d i
  have hp : 0<P := Finset.prod_pos (fun i _ => hd i)
  let N := (Fintype.card ι+2)*P
  refine ⟨N,?_ ,fun i => ?_⟩
  · have hh : Fintype.card ι+2≤N := by
      dsimp [N]
      simpa using Nat.mul_le_mul_left (Fintype.card ι+2) (Nat.one_le_of_lt hp)
    omega
  · have hdi : d i∣P := Finset.dvd_prod_of_mem d (mem_univ i)
    refine ⟨dvd_mul_of_dvd_right hdi _,?_⟩
    have hle : d i≤P := Nat.le_of_dvd hp hdi
    apply (Nat.le_div_iff_mul_le (hd i)).mpr
    dsimp [N]
    exact (Nat.mul_le_mul_left _ hle).trans (Nat.mul_le_mul_right P (by omega))

/-- The actual signed mass-N transfer on the rotor is available for every
integer column table b; its signed reference is allowed outside b's support. -/
theorem rotor_signed_reference [NeZero N] (b : Shear N → ℤ) :
    ∃ w : Shear N × Shear N → ℤ,
      observeFourHom w=((mass b-(N:ℤ)) • delta 1+(N:ℤ) • delta rotor,b,b,b) := by
  let h : Shear N := rotor
  let q : Shear N → ℤ := cyclicOrbitLaw h 1
  let w := rowTable 1 b-rowTable 1 q+rowTable h q
  have hm : mass q=(N:ℤ) := by
    unfold q h
    rw [orbit_mass,rotor_order]
  have hf : product (rowTable h q)=product (rowTable 1 q) := by
    have hh : push (fun y => h*y) q=q := orbit_left_invariance h 1
    simpa using forward_row_invariance 1 h q hh
  have hr : reverseProduct (rowTable h q)=reverseProduct (rowTable 1 q) := by
    have hh := orbit_right_invariance (1:Shear N) h 1 (by simp)
    simpa [q] using reverse_row_invariance (1:Shear N) h (cyclicOrbitLaw h 1) hh
  have hbF : product (rowTable 1 b)=b := by
    rw [rowTable_forward]
    funext y
    simp [push]
  have hbR : reverseProduct (rowTable 1 b)=b := by
    rw [rowTable_reverse]
    funext y
    simp [push]
  have hl : left w=(mass b-(N:ℤ)) • delta 1+(N:ℤ) • delta h := by
    unfold w left
    simp only [push_as_hom,map_add,map_sub]
    simp only [←push_as_hom]
    change left (rowTable 1 b)-left (rowTable 1 q)+left (rowTable h q)=_
    rw [rowTable_left,rowTable_left,rowTable_left,hm,sub_smul]
  have hright : right w=b := by
    unfold w right
    simp only [push_as_hom,map_add,map_sub]
    simp only [←push_as_hom]
    change right (rowTable 1 b)-right (rowTable 1 q)+right (rowTable h q)=_
    rw [rowTable_right,rowTable_right,rowTable_right,sub_add_cancel]
  have hfor : product w=b := by
    unfold w product
    simp only [push_as_hom,map_add,map_sub]
    simp only [←push_as_hom]
    change product (rowTable 1 b)-product (rowTable 1 q)+product (rowTable h q)=_
    rw [hf,hbF,sub_add_cancel]
  have hrev : reverseProduct w=b := by
    unfold w reverseProduct
    simp only [push_as_hom,map_add,map_sub]
    simp only [←push_as_hom]
    change reverseProduct (rowTable 1 b)-reverseProduct (rowTable 1 q)+reverseProduct (rowTable h q)=_
    rw [hr,hbR,sub_add_cancel]
  refine ⟨w,?_⟩
  change (left w,right w,product w,reverseProduct w)=_
  rw [hl,hright,hfor,hrev]

end
end D5.S3.Combinatorics.Probability.ShearObserverGroup
