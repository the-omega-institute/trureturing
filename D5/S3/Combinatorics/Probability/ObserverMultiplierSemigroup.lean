/- GID: D5/S3/Combinatorics/Probability/ObserverMultiplierSemigroup
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/ObserverMultiplierSemigroup
   mirror-E: none(waiver:finite-four-face-positive-multiplier-semigroup)
   anchors: []
   utility: none
   digest: Actual positive four-face multiplier monoid, exact rational denominator clearing and finite residue saturation. -/
import D5.S3.Combinatorics.Probability.TwistedOrderCompletion
import Mathlib.Tactic

set_option autoImplicit false

namespace D5.S3.Combinatorics.Probability.ObserverMultiplierSemigroup

open Finset
open D5.S3.Combinatorics.Probability.AnchoredFacetMarginal
open D5.S3.Combinatorics.Probability.GroupProductMarginal
open D5.S3.Combinatorics.Probability.BothOrderGroupMarginal
open D5.S3.Combinatorics.Probability.TwistedOrderCompletion

noncomputable section

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

def PositiveComplete (t : FourTables G) : Prop :=
  ∃ w : G × G → ℤ, (∀ p, 0 ≤ w p) ∧ observeFourHom w = t

theorem positiveComplete_zero : PositiveComplete (0 : FourTables G) :=
  ⟨0, fun _ => le_rfl, map_zero _⟩

theorem positiveComplete_add {s t : FourTables G}
    (hs : PositiveComplete s) (ht : PositiveComplete t) : PositiveComplete (s+t) := by
  obtain ⟨w,hw,hws⟩ := hs
  obtain ⟨v,hv,hvt⟩ := ht
  refine ⟨w+v, fun p => add_nonneg (hw p) (hv p), ?_⟩
  rw [map_add,hws,hvt]

def multipliers (t : FourTables G) : AddSubmonoid ℕ where
  carrier := {k | PositiveComplete (k • t)}
  zero_mem' := by simpa using (positiveComplete_zero (G:=G))
  add_mem' := by
    intro a b ha hb
    change PositiveComplete (a • t) at ha
    change PositiveComplete (b • t) at hb
    change PositiveComplete ((a+b) • t)
    rw [add_nsmul]
    exact positiveComplete_add ha hb

theorem mem_multipliers_iff (t : FourTables G) (k : ℕ) :
    k ∈ multipliers t ↔ PositiveComplete (k • t) := Iff.rfl

theorem positiveComplete_iff_face (a b c d : G → ℤ) :
    PositiveComplete (a,b,c,d) ↔ ∃ w : G × G → ℤ, (∀ p,0≤w p) ∧
      (∀ x, faceMarginal anchor4 {0} (graphTable4 w) (slot4 0 x) = a x) ∧
      (∀ x, faceMarginal anchor4 {1} (graphTable4 w) (slot4 1 x) = b x) ∧
      (∀ x, faceMarginal anchor4 {2} (graphTable4 w) (slot4 2 x) = c x) ∧
      (∀ x, faceMarginal anchor4 {3} (graphTable4 w) (slot4 3 x) = d x) := by
  constructor
  · rintro ⟨w,hw,he⟩
    change (left w,right w,product w,reverseProduct w)=(a,b,c,d) at he
    have ea := congrArg Prod.fst he
    have eb := congrArg (fun x : FourTables G => x.2.1) he
    have ec := congrArg (fun x : FourTables G => x.2.2.1) he
    have ed := congrArg (fun x : FourTables G => x.2.2.2) he
    refine ⟨w,hw,fun x => ?_,fun x => ?_,fun x => ?_,fun x => ?_⟩
    · rw [face4_zero]; exact congrFun ea x
    · rw [face4_one]; exact congrFun eb x
    · rw [face4_two]; exact congrFun ec x
    · rw [face4_three]; exact congrFun ed x
  · rintro ⟨w,hw,ha,hb,hc,hd⟩
    have ea : left w=a := by funext x; rw [←face4_zero]; exact ha x
    have eb : right w=b := by funext x; rw [←face4_one]; exact hb x
    have ec : product w=c := by funext x; rw [←face4_two]; exact hc x
    have ed : reverseProduct w=d := by funext x; rw [←face4_three]; exact hd x
    refine ⟨w,hw,?_⟩
    change (left w,right w,product w,reverseProduct w)=(a,b,c,d)
    rw [ea,eb,ec,ed]

/-- The actual rational pushes, with the exact same four readout maps. -/
def rationalPush {X Y : Type*} [Fintype X] [DecidableEq Y]
    (f : X → Y) (w : X → ℚ) : Y → ℚ :=
  fun y => ∑ x : X, if f x=y then w x else 0

abbrev RationalFourTables (G : Type*) :=
  (G → ℚ) × (G → ℚ) × (G → ℚ) × (G → ℚ)

def rationalObserve (w : G × G → ℚ) : RationalFourTables G :=
  (rationalPush Prod.fst w,rationalPush Prod.snd w,
    rationalPush (fun p => p.1*p.2) w,rationalPush (fun p => p.2*p.1) w)

def castFour (t : FourTables G) : RationalFourTables G :=
  (fun g => (t.1 g:ℚ),fun g => (t.2.1 g:ℚ),fun g => (t.2.2.1 g:ℚ),
    fun g => (t.2.2.2 g:ℚ))

def scaleFour (a : ℚ) (t : RationalFourTables G) : RationalFourTables G :=
  (fun g => a*t.1 g,fun g => a*t.2.1 g,fun g => a*t.2.2.1 g,fun g => a*t.2.2.2 g)

def RationalComplete (t : FourTables G) : Prop :=
  ∃ w : G × G → ℚ, (∀ p,0≤w p) ∧ rationalObserve w=castFour t

theorem rationalPush_cast {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (w : X → ℤ) :
    rationalPush f (fun x => (w x:ℚ)) = fun y => (push f w y:ℚ) := by
  funext y
  unfold rationalPush push
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  split <;> simp_all

theorem rationalObserve_cast (w : G × G → ℤ) :
    rationalObserve (fun p => (w p:ℚ)) = castFour (observeFourHom w) := by
  unfold rationalObserve castFour
  change (_,_,_,_) = (fun g => (left w g:ℚ),fun g => (right w g:ℚ),
    fun g => (product w g:ℚ),fun g => (reverseProduct w g:ℚ))
  rw [rationalPush_cast,rationalPush_cast,rationalPush_cast,rationalPush_cast]
  rfl

theorem rationalPush_scale {X Y : Type*} [Fintype X] [DecidableEq Y]
    (f : X → Y) (a : ℚ) (w : X → ℚ) :
    rationalPush f (fun x => a*w x) = fun y => a*rationalPush f w y := by
  funext y
  unfold rationalPush
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  split <;> simp_all

theorem rationalObserve_scale (a : ℚ) (w : G × G → ℚ) :
    rationalObserve (fun p => a*w p)=scaleFour a (rationalObserve w) := by
  unfold rationalObserve scaleFour
  rw [rationalPush_scale,rationalPush_scale,rationalPush_scale,rationalPush_scale]

omit [Group G] [Fintype G] [DecidableEq G] in
theorem castFour_nsmul (k : ℕ) (t : FourTables G) :
    castFour (k • t)=scaleFour (k:ℚ) (castFour t) := by
  rcases t with ⟨a,b,c,d⟩
  simp [castFour,scaleFour,nsmul_eq_mul]

omit [Group G] [Fintype G] [DecidableEq G] in
theorem castFour_injective : Function.Injective (castFour (G:=G)) := by
  rintro ⟨a,b,c,d⟩ ⟨a',b',c',d'⟩ h
  have ha : a=a' := by
    funext g
    have hh := congrArg (fun x : RationalFourTables G => x.1 g) h
    change (a g:ℚ)=(a' g:ℚ) at hh
    exact_mod_cast hh
  have hb : b=b' := by
    funext g
    have hh := congrArg (fun x : RationalFourTables G => x.2.1 g) h
    change (b g:ℚ)=(b' g:ℚ) at hh
    exact_mod_cast hh
  have hc : c=c' := by
    funext g
    have hh := congrArg (fun x : RationalFourTables G => x.2.2.1 g) h
    change (c g:ℚ)=(c' g:ℚ) at hh
    exact_mod_cast hh
  have hd : d=d' := by
    funext g
    have hh := congrArg (fun x : RationalFourTables G => x.2.2.2 g) h
    change (d g:ℚ)=(d' g:ℚ) at hh
    exact_mod_cast hh
  simp [ha,hb,hc,hd]

/-- Exact common-denominator clearing, with no approximation or extra axiom. -/
theorem finite_rational_clear {X : Type*} [Fintype X] (w : X → ℚ) :
    ∃ k : ℕ, 0<k ∧ ∃ v : X → ℤ, ∀ x, (v x:ℚ)=(k:ℚ)*w x := by
  classical
  let k := ∏ x : X, (w x).den
  have hk : 0<k := Finset.prod_pos (fun x _ => (w x).den_pos)
  have hd (x : X) : (w x).den ∣ k :=
    Finset.dvd_prod_of_mem (fun y => (w y).den) (Finset.mem_univ x)
  let m (x : X) : ℕ := Classical.choose (hd x)
  have hm (x : X) : k=(w x).den*m x := Classical.choose_spec (hd x)
  let v (x : X) : ℤ := (m x:ℤ)*(w x).num
  refine ⟨k,hk,v,fun x => ?_⟩
  have hn : ((w x).den:ℚ)≠0 := by exact_mod_cast (w x).den_ne_zero
  have hh : ((w x).num:ℚ) = w x*((w x).den:ℚ) := by
    apply (div_eq_iff hn).mp
    exact (Rat.num_div_den (w x))
  dsimp [v]
  push_cast
  have hkc : (k:ℚ)=((w x).den:ℚ)*(m x:ℚ) := by exact_mod_cast hm x
  rw [hh,hkc]
  ring

/-- Rational feasibility of an integral literal target is exactly existence of
a strictly positive integer multiplier with a nonnegative integer lift. -/
theorem rationalComplete_iff_positive_multiplier (t : FourTables G) :
    RationalComplete t ↔ ∃ k : ℕ, 0<k ∧ k ∈ multipliers t := by
  constructor
  · rintro ⟨w,hw,he⟩
    obtain ⟨k,hk,v,hv⟩ := finite_rational_clear w
    refine ⟨k,hk,v,fun p => ?_,castFour_injective ?_⟩
    · have h : 0≤(v p:ℚ) := by rw [hv]; exact mul_nonneg (Nat.cast_nonneg _) (hw p)
      exact_mod_cast h
    · rw [←rationalObserve_cast,castFour_nsmul]
      have ef : (fun p => (v p:ℚ))=(fun p => (k:ℚ)*w p) := funext hv
      rw [ef,rationalObserve_scale,he]
  · rintro ⟨k,hk,v,hv,he⟩
    let w (p : G × G) : ℚ := (1/(k:ℚ))*(v p:ℚ)
    refine ⟨w,fun p => ?_,?_⟩
    · dsimp [w]
      exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) (by exact_mod_cast hv p)
    · have hn : (k:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt hk)
      unfold w
      rw [rationalObserve_scale,rationalObserve_cast,he,castFour_nsmul]
      rcases t with ⟨a,b,c,d⟩
      simp [scaleFour,castFour,hn]

variable (S : AddSubmonoid ℕ)

/-- Minimal representative in an occupied residue class. -/
def residueWitness (a r : ℕ) (h : ∃ n, n∈S ∧ n%a=r) : ℕ := by classical exact Nat.find h

theorem residueWitness_mem (a r : ℕ) (h : ∃ n, n∈S ∧ n%a=r) :
    residueWitness S a r h ∈ S := by
  classical
  exact (Nat.find_spec h).1

theorem residueWitness_mod (a r : ℕ) (h : ∃ n, n∈S ∧ n%a=r) :
    residueWitness S a r h % a=r := by
  classical
  exact (Nat.find_spec h).2

theorem residueWitness_min (a r : ℕ) (h : ∃ n, n∈S ∧ n%a=r)
    {n : ℕ} (hn : n∈S) (hr : n%a=r) : residueWitness S a r h≤n := by
  classical
  exact Nat.find_min' h ⟨hn,hr⟩

/-- The full additive monoid is generated by the least occupied residue
representatives together with any strictly positive element a of the monoid. -/
theorem residue_membership (a : ℕ) (ha : 0<a) (has : a∈S) (n : ℕ) :
    n∈S ↔ ∃ r : ℕ, r<a ∧ ∃ h : ∃ m, m∈S ∧ m%a=r,
      ∃ k : ℕ, n=residueWitness S a r h+k*a := by
  constructor
  · intro hn
    let r := n%a
    have hr : r<a := Nat.mod_lt _ ha
    have h : ∃ m, m∈S ∧ m%a=r := ⟨n,hn,rfl⟩
    let b := residueWitness S a r h
    have hb : b≤n := residueWitness_min S a r h hn rfl
    have hm : b%a=n%a := residueWitness_mod S a r h
    refine ⟨r,hr,h,n/a-b/a,?_⟩
    have hdiv : b/a≤n/a := Nat.div_le_div_right hb
    have hbe := Nat.mod_add_div b a
    have hne := Nat.mod_add_div n a
    rw [hm] at hbe
    have hh : b/a+(n/a-b/a)=n/a := by omega
    calc
      n = n%a+a*(n/a) := hne.symm
      _ = n%a+a*(b/a+(n/a-b/a)) := congrArg (fun v => n%a+a*v) hh.symm
      _ = b+(n/a-b/a)*a := by rw [Nat.mul_add,←Nat.add_assoc,hbe,Nat.mul_comm a]
  · rintro ⟨r,hr,h,k,rfl⟩
    exact S.add_mem (residueWitness_mem S a r h)
      (by simpa [nsmul_eq_mul] using S.nsmul_mem has k)

/-- In an occupied residue, a larger integer in the same residue is in the
monoid; no global subtraction closure is assumed. -/
theorem mem_of_ge_same_residue (a : ℕ) (has : a∈S)
    {b n : ℕ} (hb : b∈S) (hle : b≤n) (hm : b%a=n%a) : n∈S := by
  have hdiv : b/a≤n/a := Nat.div_le_div_right hle
  have hbe := Nat.mod_add_div b a
  have hne := Nat.mod_add_div n a
  rw [hm] at hbe
  have hh : b/a+(n/a-b/a)=n/a := by omega
  have he : n=b+(n/a-b/a)*a := by
    calc
      n = n%a+a*(n/a) := hne.symm
      _ = n%a+a*(b/a+(n/a-b/a)) := congrArg (fun v => n%a+a*v) hh.symm
      _ = b+(n/a-b/a)*a := by rw [Nat.mul_add,←Nat.add_assoc,hbe,Nat.mul_comm a]
  rw [he]
  exact S.add_mem hb (by simpa [nsmul_eq_mul] using S.nsmul_mem has (n/a-b/a))

def aperyRepresentative (a r : ℕ) : ℕ := by
  classical
  exact if h : ∃ n, n∈S ∧ n%a=r then residueWitness S a r h else 0

theorem aperyRepresentative_mem (a r : ℕ) : aperyRepresentative S a r∈S := by
  classical
  unfold aperyRepresentative
  split
  · exact residueWitness_mem S a r _
  · exact S.zero_mem

theorem aperyRepresentative_of_occupied (a r : ℕ) (h : ∃ n, n∈S ∧ n%a=r) :
    aperyRepresentative S a r=residueWitness S a r h := by
  classical
  simp [aperyRepresentative,h]

def aperyGenerators (a : ℕ) : Finset ℕ :=
  insert a ((range a).image (aperyRepresentative S a))

theorem aperyGenerators_card_le (a : ℕ) : (aperyGenerators S a).card≤a+1 := by
  unfold aperyGenerators
  calc
    _ ≤ ((range a).image (aperyRepresentative S a)).card+1 := card_insert_le _ _
    _ ≤ (range a).card+1 := Nat.add_le_add_right card_image_le 1
    _ = a+1 := by simp

theorem aperyGenerators_generate (a : ℕ) (ha : 0<a) (has : a∈S) :
    AddSubmonoid.closure (↑(aperyGenerators S a) : Set ℕ)=S := by
  apply le_antisymm
  · apply AddSubmonoid.closure_le.mpr
    intro n hn
    change n∈aperyGenerators S a at hn
    rw [aperyGenerators,mem_insert,mem_image] at hn
    rcases hn with rfl | ⟨r,_,rfl⟩
    · exact has
    · exact aperyRepresentative_mem S a r
  · intro n hn
    obtain ⟨r,hr,h,k,rfl⟩ := (residue_membership S a ha has n).mp hn
    have hrep : residueWitness S a r h∈AddSubmonoid.closure (↑(aperyGenerators S a) : Set ℕ) := by
      rw [←aperyRepresentative_of_occupied S a r h]
      apply AddSubmonoid.subset_closure
      change aperyRepresentative S a r∈aperyGenerators S a
      exact mem_insert_of_mem (mem_image.mpr ⟨r,mem_range.mpr hr,rfl⟩)
    have haa : a∈AddSubmonoid.closure (↑(aperyGenerators S a) : Set ℕ) := by
      apply AddSubmonoid.subset_closure
      change a∈aperyGenerators S a
      exact mem_insert_self _ _
    exact AddSubmonoid.add_mem _ hrep
      (by simpa [nsmul_eq_mul] using AddSubmonoid.nsmul_mem _ haa k)

def aperyBound (a : ℕ) : ℕ := (range a).sup (aperyRepresentative S a)

theorem aperyRepresentative_le_bound (a r : ℕ) (hr : r<a) :
    aperyRepresentative S a r≤aperyBound S a :=
  Finset.le_sup (f:=aperyRepresentative S a) (mem_range.mpr hr)

theorem eventual_residue_membership (a : ℕ) (ha : 0<a) (has : a∈S)
    (n : ℕ) (hn : aperyBound S a≤n) :
    n∈S ↔ ∃ m : ℕ, m∈S ∧ m%a=n%a := by
  constructor
  · intro hm; exact ⟨n,hm,rfl⟩
  · intro h
    let b := aperyRepresentative S a (n%a)
    have h0 : b∈S := aperyRepresentative_mem S a _
    have hle : b≤n :=
      (aperyRepresentative_le_bound S a (n%a) (Nat.mod_lt _ ha)).trans hn
    have hmod : b%a=n%a := by
      unfold b
      rw [aperyRepresentative_of_occupied S a (n%a) h,residueWitness_mod]
    exact mem_of_ge_same_residue S a has h0 hle hmod

theorem eventual_period (a : ℕ) (ha : 0<a) (has : a∈S)
    (n : ℕ) (hn : aperyBound S a≤n) : n∈S ↔ n+a∈S := by
  rw [eventual_residue_membership S a ha has n hn,
    eventual_residue_membership S a ha has (n+a) (by omega)]
  simp

theorem rational_target_finitely_generated (t : FourTables G)
    (h : RationalComplete t) :
    ∃ a : ℕ, 0<a ∧ a∈multipliers t ∧
      (aperyGenerators (multipliers t) a).card≤a+1 ∧
      AddSubmonoid.closure (↑(aperyGenerators (multipliers t) a) : Set ℕ)=multipliers t := by
  obtain ⟨a,ha,hmem⟩ := (rationalComplete_iff_positive_multiplier t).mp h
  exact ⟨a,ha,hmem,aperyGenerators_card_le _ _,aperyGenerators_generate _ _ ha hmem⟩

theorem rational_target_eventual_period (t : FourTables G)
    (h : RationalComplete t) :
    ∃ a : ℕ, 0<a ∧ a∈multipliers t ∧
      ∀ n : ℕ, aperyBound (multipliers t) a≤n →
        (PositiveComplete (n • t) ↔ PositiveComplete ((n+a) • t)) := by
  obtain ⟨a,ha,hmem⟩ := (rationalComplete_iff_positive_multiplier t).mp h
  exact ⟨a,ha,hmem,fun n hn => eventual_period _ _ ha hmem n hn⟩

/-- The actual signed and positive completion maps restricted to a chosen set of
literal cells. For a minimal cone face this is its actual column lattice. -/
def SignedOn (P : Set (G × G)) (t : FourTables G) : Prop :=
  ∃ w : G × G → ℤ, (∀ p, p∉P → w p=0) ∧ observeFourHom w=t

def PositiveOn (P : Set (G × G)) (t : FourTables G) : Prop :=
  ∃ w : G × G → ℤ, (∀ p, 0≤w p) ∧ (∀ p, p∉P → w p=0) ∧ observeFourHom w=t

def StrictRationalOn (P : Set (G × G)) (t : FourTables G) : Prop :=
  ∃ w : G × G → ℚ, (∀ p∈P,0<w p) ∧ (∀ p,p∉P → w p=0) ∧
    rationalObserve w=castFour t

theorem positiveOn_signed {P : Set (G × G)} {t : FourTables G}
    (h : PositiveOn P t) : SignedOn P t := by
  obtain ⟨w,_,hs,he⟩ := h
  exact ⟨w,hs,he⟩

theorem signedOn_nsmul {P : Set (G × G)} {t : FourTables G}
    (h : SignedOn P t) (k : ℕ) : SignedOn P (k • t) := by
  obtain ⟨w,hs,he⟩ := h
  refine ⟨k • w,fun p hp => ?_,?_⟩
  · simp [hs p hp]
  · rw [map_nsmul,he]

theorem signedOn_sub {P : Set (G × G)} {s t : FourTables G}
    (hs : SignedOn P s) (ht : SignedOn P t) : SignedOn P (s-t) := by
  obtain ⟨w,hw,he⟩ := hs
  obtain ⟨v,hv,hd⟩ := ht
  refine ⟨w-v,fun p hp => ?_,?_⟩
  · simp [hw p hp,hv p hp]
  · rw [map_sub,he,hd]

theorem strictRationalOn_scaled {P : Set (G × G)} {t : FourTables G}
    (h : StrictRationalOn P t) :
    ∃ a : ℕ, 0<a ∧ ∃ v : G × G → ℤ,
      (∀ p∈P,0<v p) ∧ (∀ p,p∉P → v p=0) ∧ observeFourHom v=a • t := by
  obtain ⟨w,hw,hz,he⟩ := h
  obtain ⟨a,ha,v,hv⟩ := finite_rational_clear w
  refine ⟨a,ha,v,fun p hp => ?_,fun p hp => ?_,castFour_injective ?_⟩
  · have hh : 0<(v p:ℚ) := by
      rw [hv]
      exact mul_pos (by exact_mod_cast ha) (hw p hp)
    exact_mod_cast hh
  · have hh : (v p:ℚ)=0 := by rw [hv,hz p hp,mul_zero]
    exact_mod_cast hh
  · rw [←rationalObserve_cast,castFour_nsmul]
    rw [show (fun p => (v p:ℚ))=(fun p => (a:ℚ)*w p) from funext hv,
      rationalObserve_scale,he]

theorem signedOn_remainder {P : Set (G × G)} {t : FourTables G}
    {a k : ℕ} (ha : SignedOn P (a • t)) (hk : SignedOn P (k • t)) :
    SignedOn P ((k%a) • t) := by
  have hd := signedOn_nsmul ha (k/a)
  have hh := signedOn_sub hk hd
  have he : k • t-(k/a) • (a • t)=(k%a) • t := by
    have hn := Nat.mod_add_div k a
    calc
      _ = k • t-(a*(k/a)) • t := by rw [←mul_nsmul,Nat.mul_comm]
      _ = (k%a+a*(k/a)) • t-(a*(k/a)) • t := by rw [hn]
      _ = (k%a) • t := by rw [add_nsmul,add_sub_cancel_right]
  rwa [he] at hh

/-- The exact order of a target in the selected column lattice, computed from
the least positive signed multiplier. -/
theorem signedOn_period (P : Set (G × G)) (t : FourTables G)
    (h : ∃ a : ℕ,0<a ∧ SignedOn P (a • t)) :
    ∃ q : ℕ, 0<q ∧ ∀ k : ℕ, SignedOn P (k • t) ↔ q∣k := by
  classical
  let q := Nat.find h
  have hq : 0<q ∧ SignedOn P (q • t) := Nat.find_spec h
  refine ⟨q,hq.1,fun k => ?_⟩
  constructor
  · intro hk
    have hr := signedOn_remainder hq.2 hk
    have hlt : k%q<q := Nat.mod_lt _ hq.1
    by_cases hz : k%q=0
    · exact Nat.dvd_of_mod_eq_zero hz
    · have hh : q≤k%q := Nat.find_min' h ⟨Nat.pos_of_ne_zero hz,hr⟩
      omega
  · rintro ⟨m,rfl⟩
    rw [mul_nsmul]
    exact signedOn_nsmul hq.2 m

/-- Actual restricted saturation: positive rational weight on every selected
column produces a common explicit finite radial threshold. -/
theorem strictRationalOn_eventual_signed (P : Set (G × G)) (t : FourTables G)
    (h : StrictRationalOn P t) :
    ∃ B : ℕ, ∀ k≥B, PositiveOn P (k • t) ↔ SignedOn P (k • t) := by
  classical
  obtain ⟨a,ha,v,hv,hz,he⟩ := strictRationalOn_scaled h
  have hs : SignedOn P (a • t) := ⟨v,hz,he⟩
  let w (r : ℕ) : G × G → ℤ :=
    if hr : SignedOn P (r • t) then Classical.choose hr else 0
  have ww (r : ℕ) (hr : SignedOn P (r • t)) :
      (∀ p,p∉P → w r p=0) ∧ observeFourHom (w r)=r • t := by
    unfold w
    rw [dite_eq_left hr]
    exact Classical.choose_spec hr
  let C := ∑ r ∈ range a, ∑ p : G × G, (w r p).natAbs
  refine ⟨C*a,fun k hk => ⟨positiveOn_signed,fun hks => ?_⟩⟩
  let r := k%a
  let m := k/a
  have hrl : r<a := Nat.mod_lt _ ha
  have hm : C≤m := (Nat.le_div_iff_mul_le ha).mpr hk
  have hr := signedOn_remainder hs hks
  obtain ⟨hwr,hwo⟩ := ww r hr
  refine ⟨w r+m • v,fun p => ?_,fun p hp => ?_,?_⟩
  · by_cases hp : p∈P
    · have h1 : (w r p).natAbs≤∑ p : G × G, (w r p).natAbs :=
        Finset.single_le_sum (f:=fun p : G × G => (w r p).natAbs) (fun p _ => Nat.zero_le _) (mem_univ p)
      have h2 : (∑ p : G × G, (w r p).natAbs)≤C := by
        unfold C
        exact Finset.single_le_sum (f:=fun j : ℕ => ∑ p : G × G, (w j p).natAbs) (fun j _ => Nat.zero_le _) (mem_range.mpr hrl)
      have h3 : (w r p).natAbs≤m := h1.trans (h2.trans hm)
      have h4 : -((w r p).natAbs:ℤ)≤w r p := by
        by_cases hn : 0≤w r p
        · omega
        · rw [Int.ofNat_natAbs_of_nonpos (le_of_not_ge hn)]
          omega
      have hmz : ((w r p).natAbs:ℤ)≤(m:ℤ) := by exact_mod_cast h3
      have hvp : (1:ℤ)≤v p := by have := hv p hp; omega
      change 0≤w r p+(m:ℤ)*v p
      have hmul : (m:ℤ)≤(m:ℤ)*v p := by
        simpa using mul_le_mul_of_nonneg_left hvp (Int.natCast_nonneg m)
      omega
    · simp [hwr p hp,hz p hp]
  · simp [hwr p hp,hz p hp]
  · rw [map_add,map_nsmul,hwo,he,←mul_nsmul,←add_nsmul]
    change (k%a+a*(k/a)) • t=k • t
    rw [Nat.mod_add_div]

theorem strictRationalOn_exact_eventual_period (P : Set (G × G)) (t : FourTables G)
    (h : StrictRationalOn P t) :
    ∃ q : ℕ, 0<q ∧ (∀ k : ℕ, SignedOn P (k • t) ↔ q∣k) ∧
      ∃ B : ℕ, ∀ k≥B, PositiveOn P (k • t) ↔ q∣k := by
  obtain ⟨a,ha,v,_,hz,he⟩ := strictRationalOn_scaled h
  obtain ⟨q,hq,hperiod⟩ := signedOn_period P t ⟨a,ha,v,hz,he⟩
  obtain ⟨B,hB⟩ := strictRationalOn_eventual_signed P t h
  exact ⟨q,hq,hperiod,B,fun k hk => (hB k hk).trans (hperiod k)⟩

end
end D5.S3.Combinatorics.Probability.ObserverMultiplierSemigroup
