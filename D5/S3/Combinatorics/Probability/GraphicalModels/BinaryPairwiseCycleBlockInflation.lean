/- GID: D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleBlockInflation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleBlockInflation
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Actual cycle block inflation transports sharp real and integer optimization endpoints to every longer cycle and every permissible denominator. -/

import D5.S3.Combinatorics.Probability.GraphicalModels.BinaryPairwiseOddCycleSharp

set_option autoImplicit false
open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.GraphicalModels.BinaryPairwiseCycleBlockInflation
open D5.S3.Combinatorics.Probability.GraphicalModels.BinaryPairwiseCycleGap
open D5.S3.Combinatorics.Probability.GraphicalModels.BinaryPairwiseOddCycleSharp

section BlockInflation
abbrev Long (q k : ℕ) := ZMod (2*q+1+k)

def blockMap (q k : ℕ) (v : Long q k) : Cyc q := (min v.val (2*q) : ℕ)

def blockSection (q k : ℕ) (v : Cyc q) : Long q k := (v.val : ℕ)

theorem blockSection_val (q k : ℕ) (v : Cyc q) :
    (blockSection q k v).val = v.val := by
  unfold blockSection
  exact ZMod.val_natCast_of_lt (by have h := ZMod.val_lt v; omega)

theorem blockMap_section (q k : ℕ) (v : Cyc q) :
    blockMap q k (blockSection q k v) = v := by
  have hv := ZMod.val_lt v
  unfold blockMap
  rw [blockSection_val, min_eq_left (by omega)]
  exact ZMod.natCast_zmod_val v

theorem blockMap_val (q k : ℕ) (v : Long q k) :
    (blockMap q k v).val = min v.val (2*q) := by
  unfold blockMap
  exact ZMod.val_natCast_of_lt (by omega)

theorem blockMap_successor (q k : ℕ) (hq : 0 < q) (v : Long q k) :
    blockMap q k (v+1) = blockMap q k v ∨
    blockMap q k (v+1) = blockMap q k v + 1 := by
  have : Fact (1 < 2*q+1+k) := ⟨by omega⟩
  have hv := ZMod.val_lt v
  have h1 : (1:Long q k).val = 1 := ZMod.val_one _
  have hs := ZMod.val_add v (1:Long q k)
  rw [h1] at hs
  by_cases hlast : v.val = 2*q+k
  · right
    have he : (v+1).val = 0 := by
      rw [hs,hlast]
      have h : 2*q+k+1 = 2*q+1+k := by omega
      rw [h,Nat.mod_self]
    have H : (0:Cyc q) = 2*(q:Cyc q)+1 := by
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
        (ZMod.natCast_self (2*q+1)).symm
    unfold blockMap
    rw [he,hlast,min_eq_left (Nat.zero_le _),min_eq_right (by omega)]
    push_cast
    exact H
  · have hlt : v.val+1 < 2*q+1+k := by omega
    have he : (v+1).val = v.val+1 := by rw [hs,Nat.mod_eq_of_lt hlt]
    by_cases htail : 2*q ≤ v.val
    · left
      unfold blockMap
      rw [he,min_eq_right (by omega),min_eq_right htail]
    · right
      unfold blockMap
      rw [he,min_eq_left (by omega),min_eq_left (by omega),Nat.cast_add,Nat.cast_one]

/-- Every true crossing of the contracted odd cycle has an actual long-cycle
edge lifting it. -/
theorem blockMap_crossing_lift (q k : ℕ) (hq : 0 < q) (v : Cyc q) :
    ∃ u : Long q k, blockMap q k u = v ∧ blockMap q k (u+1) = v+1 := by
  have : Fact (1 < 2*q+1) := ⟨by omega⟩
  have : Fact (1 < 2*q+1+k) := ⟨by omega⟩
  have hv := ZMod.val_lt v
  by_cases hlast : v.val = 2*q
  · let u : Long q k := ((2*q+k : ℕ) : Long q k)
    have hu : u.val = 2*q+k := ZMod.val_natCast_of_lt (by omega)
    have hstep : (u+1).val = 0 := by
      rw [ZMod.val_add,ZMod.val_one,hu]
      have h : 2*q+k+1 = 2*q+1+k := by omega
      rw [h,Nat.mod_self]
    have hstepS : (v+1).val = 0 := by
      rw [ZMod.val_add,ZMod.val_one,hlast,Nat.mod_self]
    refine ⟨u,?_,?_⟩
    · apply ZMod.val_injective (n:=2*q+1)
      rw [blockMap_val,hu,hlast,min_eq_right (by omega)]
    · apply ZMod.val_injective (n:=2*q+1)
      rw [blockMap_val,hstep,hstepS,min_eq_left (Nat.zero_le _)]
  · let u := blockSection q k v
    have hu := blockSection_val q k v
    have hstep : (u+1).val = v.val+1 := by
      rw [ZMod.val_add,ZMod.val_one,hu,Nat.mod_eq_of_lt (by omega)]
    have hstepS : (v+1).val = v.val+1 := by
      rw [ZMod.val_add,ZMod.val_one,Nat.mod_eq_of_lt (by omega)]
    refine ⟨u,blockMap_section q k v,?_⟩
    apply ZMod.val_injective (n:=2*q+1)
    rw [blockMap_val,hstep,hstepS,min_eq_left (by omega)]

/-- Connected last block: equality across each internal edge forces equality
throughout the whole tail of the long cycle. -/
theorem block_constant_of_adjacent (q k : ℕ) (x : Long q k → Bool)
    (h : ∀ v, blockMap q k v = blockMap q k (v+1) → x v = x (v+1)) :
    ∀ v, x v = x (blockSection q k (blockMap q k v)) := by
  have htail : ∀ j : ℕ, j ≤ k →
      x (((2*q+j : ℕ) : Long q k)) = x ((2*q : ℕ) : Long q k) := by
    intro j
    induction j with
    | zero => intro hj; simp
    | succ j ih =>
      intro hj
      let u : Long q k := ((2*q+j : ℕ) : Long q k)
      have hu : u.val = 2*q+j := ZMod.val_natCast_of_lt (by omega)
      have hnext : ((2*q+j+1 : ℕ) : Long q k) = u+1 := by
        unfold u
        push_cast
        ring
      have hv : (u+1).val = 2*q+j+1 := by
        rw [←hnext]
        exact ZMod.val_natCast_of_lt (by omega)
      have hblock : blockMap q k u = blockMap q k (u+1) := by
        unfold blockMap
        rw [hu,hv,min_eq_right (by omega),min_eq_right (by omega)]
      have H := h u hblock
      rw [← hnext] at H
      change x ((2*q+j+1 : ℕ) : Long q k) = _
      rw [← H]
      exact ih (by omega)
  intro v
  have hv := ZMod.val_lt v
  have hsec : (blockSection q k (blockMap q k v)).val = min v.val (2*q) := by
    rw [blockSection_val,blockMap_val]
  by_cases hinside : v.val ≤ 2*q
  · have he : blockSection q k (blockMap q k v) = v := by
      apply ZMod.val_injective (n:=2*q+1+k)
      rw [hsec,min_eq_left hinside]
    rw [he]
  · let j := v.val-2*q
    have hj : j ≤ k := by unfold j; omega
    have he : v = ((2*q+j : ℕ) : Long q k) := by
      apply ZMod.val_injective (n:=2*q+1+k)
      rw [ZMod.val_natCast_of_lt (by omega)]
      unfold j
      omega
    have hs : blockSection q k (blockMap q k v) = ((2*q : ℕ) : Long q k) := by
      apply ZMod.val_injective (n:=2*q+1+k)
      rw [hsec,min_eq_right (by omega),ZMod.val_natCast_of_lt (by omega)]
    rw [hs,he]
    exact htail j hj

section Push
variable {A B R : Type} [Fintype A] [Fintype B] [DecidableEq B]

def pushTable [AddCommMonoid R] (f : A → B) (t : A → R) (y : B) : R :=
  ∑ x, if f x = y then t x else 0

theorem pushTable_mass [AddCommMonoid R] (f : A → B) (t : A → R)
    (P : B → Prop) [DecidablePred P] :
    (∑ y, if P y then pushTable f t y else 0) = ∑ x, if P (f x) then t x else 0 := by
  classical
  unfold pushTable
  have H (y : B) : (if P y then (∑ x, if f x = y then t x else 0) else 0) =
      ∑ x, if P y then (if f x = y then t x else 0) else 0 := by
    by_cases h : P y <;> simp [h]
  simp_rw [H]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases h : P (f x)
  · have H (y : B) : (if P y then (if f x = y then t x else 0) else 0) =
      if f x = y then t x else 0 := by
      by_cases he : f x = y
      · subst y; simp [h]
      · simp [he]
    simp_rw [H]
    simp [h]
  · have H (y : B) : (if P y then (if f x = y then t x else 0) else 0) = 0 := by
      by_cases he : f x = y
      · subst y; simp [h]
      · simp [he]
    simp_rw [H]
    simp [h]

omit [Fintype B] in
theorem pushTable_nonnegative [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    (f : A → B) (t : A → R) (ht : ∀ x, 0 ≤ t x) (y : B) :
    0 ≤ pushTable f t y := by
  unfold pushTable
  apply Finset.sum_nonneg
  intro x hx
  split
  · exact ht x
  · exact le_rfl

omit [Fintype B] in
theorem pushTable_cast (f : A → B) (t : A → ℤ) (y : B) :
    (pushTable (R:=ℤ) f t y : ℝ) = pushTable f (fun x => (t x : ℝ)) y := by
  unfold pushTable
  push_cast
  apply Finset.sum_congr rfl
  intro x hx
  split <;> simp
end Push

def longOnes {q k : ℕ} (t : (Long q k → Bool) → ℝ) (v : Long q k) : ℝ :=
  ∑ x, if x v = true then t x else 0

def long11 {q k : ℕ} (t : (Long q k → Bool) → ℝ) (v : Long q k) : ℝ :=
  ∑ x, if x v = true ∧ x (v+1) = true then t x else 0

/-- The actual long-cycle pairwise model: internal edges have equality
margins; crossing edges retain the canonical odd-cycle margins. -/
def BlockFits (q k : ℕ) (m : ℝ) (t : (Long q k → Bool) → ℝ) : Prop :=
  total t = 3*m ∧ (∀ v, longOnes t v = m) ∧
    ∀ v, long11 t v = if blockMap q k v = blockMap q k (v+1) then m else 0

def projectRow (q k : ℕ) (x : Long q k → Bool) : Cyc q → Bool :=
  fun v => x (blockSection q k v)

def liftRow (q k : ℕ) (x : Cyc q → Bool) : Long q k → Bool :=
  fun v => x (blockMap q k v)

theorem project_lift (q k : ℕ) (x : Cyc q → Bool) :
    projectRow q k (liftRow q k x) = x := by
  funext v
  simp [projectRow,liftRow,blockMap_section]

theorem lift_injective (q k : ℕ) : Function.Injective (liftRow q k) := by
  intro x y h
  have H := congrArg (projectRow q k) h
  simpa [project_lift] using H

theorem longSupport_internal (q k : ℕ) {m : ℝ} {t : (Long q k → Bool) → ℝ}
    (ht : ∀ x, 0 ≤ t x) (hf : BlockFits q k m t)
    (x : Long q k → Bool) (hp : 0 < t x) (v : Long q k)
    (h : blockMap q k v = blockMap q k (v+1)) : x v = x (v+1) := by
  have H1 : (∑ y, if y v = true ∧ y (v+1) = false then t y else 0) = 0 := by
    have H : (∑ y, if y v = true ∧ y (v+1) = false then t y else 0) =
      longOnes t v - long11 t v := by
      unfold longOnes long11
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro y hy
      rcases Bool.eq_false_or_eq_true (y v) with hv|hv <;>
        rcases Bool.eq_false_or_eq_true (y (v+1)) with hw|hw <;> simp [hv,hw]
    rw [H,hf.2.1,hf.2.2,ite_eq_left h,sub_self]
  have H2 : (∑ y, if y v = false ∧ y (v+1) = true then t y else 0) = 0 := by
    have H : (∑ y, if y v = false ∧ y (v+1) = true then t y else 0) =
      longOnes t (v+1) - long11 t v := by
      unfold longOnes long11
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro y hy
      rcases Bool.eq_false_or_eq_true (y v) with hv|hv <;>
        rcases Bool.eq_false_or_eq_true (y (v+1)) with hw|hw <;> simp [hv,hw]
    rw [H,hf.2.1,hf.2.2,ite_eq_left h,sub_self]
  rcases Bool.eq_false_or_eq_true (x v) with hv|hv <;>
    rcases Bool.eq_false_or_eq_true (x (v+1)) with hw|hw
  · simp [hv,hw]
  · let f (y : Long q k → Bool) := if y v = true ∧ y (v+1) = false then t y else 0
    have H : ∀ y ∈ (Finset.univ : Finset (Long q k → Bool)), 0 ≤ f y := by
      intro y hy; unfold f; split
      · exact ht y
      · exact le_rfl
    have HH := Finset.single_le_sum H (Finset.mem_univ x)
    change f x ≤ ∑ y, f y at HH
    change (∑ y, f y)=0 at H1
    rw [H1] at HH
    simp [f,hv,hw] at HH
    linarith
  · let f (y : Long q k → Bool) := if y v = false ∧ y (v+1) = true then t y else 0
    have H : ∀ y ∈ (Finset.univ : Finset (Long q k → Bool)), 0 ≤ f y := by
      intro y hy; unfold f; split
      · exact ht y
      · exact le_rfl
    have HH := Finset.single_le_sum H (Finset.mem_univ x)
    change f x ≤ ∑ y, f y at HH
    change (∑ y, f y)=0 at H2
    rw [H2] at HH
    simp [f,hv,hw] at HH
    linarith
  · simp [hv,hw]

theorem longSupport_lift_project (q k : ℕ) {m : ℝ} {t : (Long q k → Bool) → ℝ}
    (ht : ∀ x,0 ≤ t x) (hf : BlockFits q k m t)
    (x : Long q k → Bool) (hp : 0 < t x) :
    liftRow q k (projectRow q k x) = x := by
  funext v
  exact (block_constant_of_adjacent q k x (fun u hu =>
    longSupport_internal q k ht hf x hp u hu) v).symm


theorem short_successor_ne (q : ℕ) (hq : 0 < q) (v : Cyc q) : v ≠ v+1 := by
  have : Fact (1 < 2*q+1) := ⟨by omega⟩
  intro H
  have h : (1:Cyc q) = 0 := by
    calc
      1 = (v+1)-v := by ring
      _ = v-v := by rw [←H]
      _ = 0 := sub_self _
  have h1 : (1:Cyc q).val = 1 := ZMod.val_one _
  rw [h,ZMod.val_zero] at h1
  contradiction

theorem projected_fits (q k : ℕ) (hq : 0 < q) {m : ℝ}
    {t : (Long q k → Bool) → ℝ} (ht : ∀ x,0 ≤ t x) (hf : BlockFits q k m t) :
    Fits q m (pushTable (projectRow q k) t) := by
  refine ⟨?_,?_,?_⟩
  · have H := pushTable_mass (projectRow q k) t (fun _ => True)
    have H' : total (pushTable (projectRow q k) t) = total t := by simpa [total] using H
    exact H'.trans hf.1
  · intro v
    unfold onesMass
    rw [pushTable_mass]
    exact hf.2.1 (blockSection q k v)
  · intro v
    unfold adjacent11Mass
    rw [pushTable_mass]
    obtain ⟨u,h1,h2⟩ := blockMap_crossing_lift q k hq v
    have H : (∑ x, if projectRow q k x v = true ∧
        projectRow q k x (v+1) = true then t x else 0) = long11 t u := by
      unfold long11
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hp : 0 < t x
      · have he := longSupport_lift_project q k ht hf x hp
        have ha := congrFun he u
        have hb := congrFun he (u+1)
        change projectRow q k x (blockMap q k u) = x u at ha
        change projectRow q k x (blockMap q k (u+1)) = x (u+1) at hb
        rw [h1] at ha
        rw [h2] at hb
        rw [ha,hb]
      · have hz : t x = 0 := le_antisymm (le_of_not_gt hp) (ht x)
        simp [hz]
    rw [H,hf.2.2,h1,h2,ite_eq_right (short_successor_ne q hq v)]

theorem projected_zero (q k : ℕ) {m : ℝ} {t : (Long q k → Bool) → ℝ}
    (ht : ∀ x,0 ≤ t x) (hf : BlockFits q k m t) :
    pushTable (projectRow q k) t (zeroRow q) = t (fun _ => false) := by
  unfold pushTable
  have H (x : Long q k → Bool) :
      (if projectRow q k x = zeroRow q then t x else 0) =
      (if x = (fun _ => false) then t x else 0) := by
    by_cases hp : 0 < t x
    · have he : projectRow q k x = zeroRow q ↔ x = fun _ => false := by
        constructor
        · intro h
          have hh := longSupport_lift_project q k ht hf x hp
          rw [h] at hh
          exact hh.symm
        · intro h; subst x; rfl
      simp [he]
    · have hz : t x = 0 := le_antisymm (le_of_not_gt hp) (ht x)
      simp [hz]
  simp_rw [H]
  simp

theorem lifted_fits (q k : ℕ) (hq : 0 < q) {m : ℝ}
    {t : (Cyc q → Bool) → ℝ} (hf : Fits q m t) :
    BlockFits q k m (pushTable (liftRow q k) t) := by
  refine ⟨?_,?_,?_⟩
  · have H := pushTable_mass (liftRow q k) t (fun _ => True)
    have H' : total (pushTable (liftRow q k) t) = total t := by simpa [total] using H
    exact H'.trans hf.1
  · intro v
    unfold longOnes
    rw [pushTable_mass]
    exact hf.2.1 (blockMap q k v)
  · intro v
    unfold long11
    rw [pushTable_mass]
    change (∑ x, if x (blockMap q k v) = true ∧
      x (blockMap q k (v+1)) = true then t x else 0) = _
    rcases blockMap_successor q k hq v with he|he
    · rw [he]
      simp only [and_self,ite_true]
      exact hf.2.1 (blockMap q k v)
    · rw [he,ite_eq_right (short_successor_ne q hq (blockMap q k v))]
      exact hf.2.2 (blockMap q k v)

theorem lifted_zero (q k : ℕ) {R : Type} [AddCommMonoid R] (t : (Cyc q → Bool) → R) :
    pushTable (liftRow q k) t (fun _ => false) = t (zeroRow q) := by
  unfold pushTable
  have H (x : Cyc q → Bool) : liftRow q k x = (fun _ => false) ↔ x = zeroRow q := by
    change liftRow q k x = liftRow q k (zeroRow q) ↔ x = zeroRow q
    exact (lift_injective q k).eq_iff
  simp_rw [H]
  simp

/-- Every long cycle with length 2q+1+k realizes the exact gap (q-b)/q at
canonical block scale b, including even cycles and all smaller denominators.
Both its real and integer optimization maxima are established directly. -/
theorem longCycle_all_residue_gap (q k b : ℕ) (hb : 0 < b) (hbq : b ≤ q) :
    (∃ t : (Long q k → Bool) → ℝ, BlockFits q k b t ∧ (∀ x,0 ≤ t x) ∧
      t (fun _ => false) = (b:ℝ)*((q:ℝ)-1)/q) ∧
    (∀ t, BlockFits q k b t → (∀ x,0 ≤ t x) →
      t (fun _ => false) ≤ (b:ℝ)*((q:ℝ)-1)/q) ∧
    (∃ z : (Long q k → Bool) → ℤ, BlockFits q k b (fun x => (z x : ℝ)) ∧
      (∀ x,0 ≤ z x) ∧ z (fun _ => false) = (b-1:ℕ)) ∧
    (∀ z : (Long q k → Bool) → ℤ, BlockFits q k b (fun x => (z x : ℝ)) →
      (∀ x,0 ≤ z x) → z (fun _ => false) ≤ (b-1:ℕ)) := by
  have hq : 0 < q := by omega
  obtain ⟨⟨t,htf,htn,htz⟩,hu,⟨z,hzf,hzn,hzz⟩,hzu⟩ := oddCycle_all_residue_gap q b hb hbq
  refine ⟨⟨pushTable (liftRow q k) t,lifted_fits q k hq htf,
    pushTable_nonnegative _ _ htn,?_⟩,?_,
    ⟨pushTable (liftRow q k) z,?_,pushTable_nonnegative _ _ hzn,?_⟩,?_⟩
  · rw [lifted_zero,htz]
  · intro t' hf hn
    have H := hu (pushTable (projectRow q k) t') (projected_fits q k hq hn hf)
      (pushTable_nonnegative _ _ hn)
    rw [projected_zero q k hn hf] at H
    exact H
  · have H := lifted_fits q k hq hzf
    convert H using 1
    funext x
    exact pushTable_cast (liftRow q k) z x
  · rw [lifted_zero,hzz]
  · intro z' hf hn
    have hnR (x : Long q k → Bool) : 0 ≤ (z' x : ℝ) := by exact_mod_cast hn x
    have H := projected_fits q k hq hnR hf
    have Hc : Fits q b (fun x => (pushTable (R:=ℤ) (projectRow q k) z' x : ℝ)) := by
      convert H using 1
      funext x
      exact pushTable_cast (projectRow q k) z' x
    have HZ := hzu (pushTable (projectRow q k) z') Hc (pushTable_nonnegative _ _ hn)
    have Hzero : pushTable (R:=ℤ) (projectRow q k) z' (zeroRow q) = z' (fun _ => false) := by
      exact_mod_cast (show (pushTable (R:=ℤ) (projectRow q k) z' (zeroRow q) : ℝ) =
        (z' (fun _ => false) : ℝ) from by
          rw [pushTable_cast,projected_zero q k hnR hf])
    rw [Hzero] at HZ
    exact HZ


def longGraph (q k : ℕ) : SimpleGraph (Long q k) :=
  SimpleGraph.fromRel (fun a b => b=a+1)

def longPair {q k : ℕ} (t : (Long q k → Bool) → ℝ) (a b : Long q k)
    (y : Bool × Bool) : ℝ := tableMass t (fun x => (x a,x b)=y)

theorem longPair_swap {q k : ℕ} (t : (Long q k → Bool) → ℝ)
    (a b : Long q k) (y : Bool × Bool) :
    longPair t b a (y.2,y.1) = longPair t a b y := by
  unfold longPair tableMass
  apply Finset.sum_congr rfl
  intro x hx
  rcases y with ⟨u,v⟩
  simp [and_comm]

theorem longPair_reconstruction {q k : ℕ} (t : (Long q k → Bool) → ℝ)
    (a b : Long q k) (y : Bool × Bool) :
    longPair t a b y =
      match y with
      | (true,true) => longPair t a b (true,true)
      | (true,false) => longOnes t a - longPair t a b (true,true)
      | (false,true) => longOnes t b - longPair t a b (true,true)
      | (false,false) => total t-longOnes t a-longOnes t b+longPair t a b (true,true) := by
  rcases y with ⟨u,v⟩
  cases u <;> cases v
  · simp only [longPair,tableMass,longOnes,total]
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rcases Bool.eq_false_or_eq_true (x a) with ha|ha <;>
      rcases Bool.eq_false_or_eq_true (x b) with hb|hb <;> simp [ha,hb]
  · simp only [longPair,tableMass,longOnes]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rcases Bool.eq_false_or_eq_true (x a) with ha|ha <;>
      rcases Bool.eq_false_or_eq_true (x b) with hb|hb <;> simp [ha,hb]
  · simp only [longPair,tableMass,longOnes]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rcases Bool.eq_false_or_eq_true (x a) with ha|ha <;>
      rcases Bool.eq_false_or_eq_true (x b) with hb|hb <;> simp [ha,hb]
  · rfl

def blockPairProfile (q k : ℕ) (m : ℝ) (a b : Long q k) (y : Bool × Bool) : ℝ :=
  if blockMap q k a = blockMap q k b then
    if y = (true,true) then m else if y = (false,false) then 2*m else 0
  else if y = (true,true) then 0 else m

theorem blockFits_successor_pair {q k : ℕ} {m : ℝ} {t : (Long q k → Bool) → ℝ}
    (hf : BlockFits q k m t) (a : Long q k) (y : Bool × Bool) :
    longPair t a (a+1) y = blockPairProfile q k m a (a+1) y := by
  have H : longPair t a (a+1) (true,true) =
      if blockMap q k a = blockMap q k (a+1) then m else 0 := by
    simpa [longPair,tableMass,long11] using hf.2.2 a
  rw [longPair_reconstruction]
  rcases y with ⟨u,v⟩
  by_cases he : blockMap q k a = blockMap q k (a+1) <;>
    cases u <;> cases v <;> simp [blockPairProfile,hf.1,hf.2.1,H,he] <;> ring

/-- Every actual edge of the long simple cycle has the exact prescribed four
marginal cells, including the duplicated block edges. -/
theorem blockFits_actual_edge_pair {q k : ℕ} {m : ℝ} {t : (Long q k → Bool) → ℝ}
    (hf : BlockFits q k m t) {a b : Long q k} (hab : (longGraph q k).Adj a b)
    (y : Bool × Bool) :
    longPair t a b y = blockPairProfile q k m a b y := by
  rcases (SimpleGraph.fromRel_adj _ _ _).mp hab with ⟨_,hs|hs⟩
  · rw [hs]
    exact blockFits_successor_pair hf a y
  · rw [hs]
    have H := blockFits_successor_pair hf b (y.2,y.1)
    have H' := longPair_swap t b (b+1) (y.2,y.1)
    rcases y with ⟨u,v⟩
    simp only at H'
    rw [H']
    rw [H]
    cases u <;> cases v <;> simp [blockPairProfile,eq_comm]


theorem longGraph_successor (q k : ℕ) (hq : 0 < q) (v : Long q k) :
    (longGraph q k).Adj v (v+1) := by
  have : Fact (1 < 2*q+1+k) := ⟨by omega⟩
  rw [longGraph,SimpleGraph.fromRel_adj]
  refine ⟨?_,Or.inl rfl⟩
  intro H
  have h : (1:Long q k) = 0 := by
    calc
      1 = (v+1)-v := by ring
      _ = v-v := by rw [←H]
      _ = 0 := sub_self _
  have h1 : (1:Long q k).val = 1 := ZMod.val_one _
  rw [h,ZMod.val_zero] at h1
  contradiction

theorem blockFits_iff_actual_graph_margins (q k : ℕ) (hq : 0 < q) (m : ℝ)
    (t : (Long q k → Bool) → ℝ) :
    BlockFits q k m t ↔ total t = 3*m ∧
      (∀ v b, tableMass t (fun x => x v = b) = if b then m else 2*m) ∧
      (∀ a b, (longGraph q k).Adj a b → ∀ y,
        longPair t a b y = blockPairProfile q k m a b y) := by
  constructor
  · intro hf
    refine ⟨hf.1,?_,fun a b h y => blockFits_actual_edge_pair hf h y⟩
    intro v b
    cases b
    · have H : tableMass t (fun x => x v = false) = total t - longOnes t v := by
        unfold tableMass total longOnes
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro x hx
        rcases Bool.eq_false_or_eq_true (x v) with h|h <;> simp [h]
      rw [H,hf.1,hf.2.1]
      simp
      ring
    · exact hf.2.1 v
  · rintro ⟨hN,hv,he⟩
    refine ⟨hN,fun v => hv v true,?_⟩
    intro v
    have H := he v (v+1) (longGraph_successor q k hq v) (true,true)
    simpa [longPair,tableMass,long11,blockPairProfile] using H

def BlockRealMax (q k b : ℕ) (R : ℝ) : Prop :=
  (∃ t : (Long q k → Bool) → ℝ, BlockFits q k b t ∧ (∀ x,0 ≤ t x) ∧
    t (fun _ => false)=R) ∧
  ∀ t, BlockFits q k b t → (∀ x,0 ≤ t x) → t (fun _ => false) ≤ R

def BlockIntegerMax (q k b : ℕ) (I : ℤ) : Prop :=
  (∃ z : (Long q k → Bool) → ℤ, BlockFits q k b (fun x => (z x : ℝ)) ∧
    (∀ x,0 ≤ z x) ∧ z (fun _ => false)=I) ∧
  ∀ z : (Long q k → Bool) → ℤ, BlockFits q k b (fun x => (z x : ℝ)) →
    (∀ x,0 ≤ z x) → z (fun _ => false) ≤ I

/-- For every denominator q and residue r<q, every cycle of length at least
2q+1 admits actual singleton/edge margins with exact integrality gap r/q. -/
theorem every_cycle_fraction_attained (q k r : ℕ) (hr : r < q) :
    ∃ b : ℕ, 0 < b ∧ b ≤ q ∧ ∃ R : ℝ, ∃ I : ℤ,
      BlockRealMax q k b R ∧ BlockIntegerMax q k b I ∧ R-(I:ℝ) = (r:ℝ)/q := by
  let b := q-r
  have hb : 0 < b := by unfold b; omega
  have hbq : b ≤ q := by unfold b; omega
  obtain ⟨hreal,hrup,hint,hiup⟩ := longCycle_all_residue_gap q k b hb hbq
  refine ⟨b,hb,hbq,(b:ℝ)*((q:ℝ)-1)/q,((b-1:ℕ):ℤ),⟨hreal,hrup⟩,⟨hint,hiup⟩,?_⟩
  rw [Int.cast_natCast,oddCycle_gap_value_at_residue q b hb hbq]
  have h : q-b=r := by unfold b; omega
  rw [h]

end BlockInflation

#print axioms blockMap_crossing_lift
#print axioms block_constant_of_adjacent
#print axioms projected_fits
#print axioms projected_zero
#print axioms lifted_fits
#print axioms lifted_zero
#print axioms longCycle_all_residue_gap
#print axioms blockFits_iff_actual_graph_margins
#print axioms every_cycle_fraction_attained

end D5.S3.Combinatorics.Probability.GraphicalModels.BinaryPairwiseCycleBlockInflation
