/- GID: D5/S3/Geometry/AngularReadouts/RawGateColorCount
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/RawGateColorCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Repeated closed walks with only equality windows encode rooted proper nine-coloring counts in a single residue of the unrestricted ordered-gate count. -/
import D5.S3.Geometry.AngularReadouts.DiagonalSlotWiring
import Mathlib.Algebra.BigOperators.ModEq

namespace D5.S3.Geometry.AngularReadouts.RawGateColorCount
open IntervalTape IntervalSlotReader SlotCompletion FreeSlotPrefixSum DiagonalSlotTransfer DiagonalSlotWiring
set_option autoImplicit false
variable {n m r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

open scoped Classical in
noncomputable def raw (n : ℕ) (ws : List Window) : ℕ :=
  Fintype.card {a : Fin n → Gate // tests (List.ofFn a) ws}

def factor (x y : Color) : ℕ := if x=y then 8 else 7

theorem raw_paths (ws : List Window) :
    raw n ws = ∑ p : Path n, if allowed p ws then ∏ i : Fin n, factor (p i.castSucc) (p i.succ) else 0 := by
  classical
  have localCount : ∀ x y : Color,
      (Finset.univ.filter (fun g : Gate => accumulate x g=y)).card=factor x y := by decide +kernel
  trans ∑ p : Path n, score (fun _ _ => (1:ℕ)) ws p
  · rw [transfer,raw,Fintype.card_subtype]
    simp only [Finset.prod_const_one,Finset.sum_boole,Nat.cast_id]
  · apply Finset.sum_congr rfl
    intro p _
    simp only [score,allowed,stepWeight,Finset.sum_boole,Nat.cast_id,localCount]
    split <;> simp

theorem count_ties (name : Fin (n+1) → V) (anchor : V → Fin (n+1)) (rep : ∀ v, name (anchor v)=v) :
    raw n (ties name anchor) = ∑ c : V → Color, if c (name 0)=1 then
      ∏ j : Fin n, factor (c (name j.castSucc)) (c (name j.succ)) else 0 := by
  rw [raw_paths]
  simpa [allowed] using contract_weight name anchor rep [] (fun p =>
    ∏ j : Fin n, factor (p j.castSucc) (p j.succ))

omit [Fintype V] [DecidableEq V] in
/-- Constant prefix residues satisfy every equality window, even for a loop. -/
theorem ties_positive (name : Fin (n+1) → V) (anchor : V → Fin (n+1)) : 0<raw n (ties name anchor) := by
  classical
  rw [raw_paths]
  let p : Path n := fun _ => 1
  have ok : allowed p (ties name anchor) :=
    ⟨rfl,(consistent name anchor p).mpr rfl⟩
  have pos : 0 < (if allowed p (ties name anchor) then
      ∏ i : Fin n, factor (p i.castSucc) (p i.succ) else 0) := by
    simp [ok,p,factor]
  exact pos.trans_le (Finset.single_le_sum (f := fun q : Path n => if allowed q (ties name anchor)
    then ∏ i : Fin n, factor (q i.castSucc) (q i.succ) else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p))

def visit (hm : 0<m) (word : Fin m → V) (j : ℕ) := word ⟨j%m,Nat.mod_lt _ hm⟩
def timeline (hm : 0<m) (word : Fin m → V) (r : ℕ) (j : Fin (r*m+1)) := visit hm word j.val

omit [Fintype V] in
private theorem first_lt (word : Fin m → V) (cover : Function.Surjective word) (v : V) :
    (List.ofFn word).idxOf v < m := by
  have mem : v∈List.ofFn word := List.mem_ofFn.mpr (cover v)
  simpa only [List.length_ofFn] using List.idxOf_lt_length_of_mem mem

/-- The representative lies in the first copy of a surjective finite word. -/
def firstVisit (word : Fin m → V) (cover : Function.Surjective word) (hr : 0<r) (v : V) : Fin (r*m+1) :=
  ⟨(List.ofFn word).idxOf v,by
    have := first_lt word cover v
    have lower := Nat.mul_le_mul_right m hr
    omega⟩

omit [Fintype V] in
theorem first_rep (hm : 0<m) (word : Fin m → V) (cover : Function.Surjective word)
    (hr : 0<r) (v : V) : timeline hm word r (firstVisit word cover hr v)=v := by
  have hi := first_lt word cover v
  have small : (List.ofFn word).idxOf v < (List.ofFn word).length := by simpa only [List.length_ofFn] using hi
  trans word ⟨(List.ofFn word).idxOf v,hi⟩
  · exact congrArg word (Fin.ext (Nat.mod_eq_of_lt hi))
  · simpa only [List.get_eq_getElem,List.getElem_ofFn] using List.idxOf_get small

def proper (hm : 0<m) (word : Fin m → V) (c : V → Color) : Prop :=
  ∀ j : Fin m, c (visit hm word j.val) ≠ c (visit hm word (j.val+1))

open scoped Classical in
noncomputable def rooted (hm : 0<m) (word : Fin m → V) := Fintype.card
  {c : V → Color // c (visit hm word 0)=1 ∧ proper hm word c}

omit [Fintype V] [DecidableEq V] in
theorem periods {R : Type*} [CommMonoid R] (weight : Color → Color → R) (hm : 0<m) (word : Fin m → V) (c : V → Color) :
    (∏ j : Fin (r*m), weight (c (timeline hm word r j.castSucc)) (c (timeline hm word r j.succ))) =
      (∏ i : Fin m, weight (c (visit hm word i.val)) (c (visit hm word (i.val+1))))^r := by
  let f (j : Fin (r*m)) := weight (c (timeline hm word r j.castSucc)) (c (timeline hm word r j.succ))
  change ∏ j, f j=_
  rw [← (finProdFinEquiv (m:=r) (n:=m)).prod_comp f,Fintype.prod_prod_type]
  have step (i : Fin r) (j : Fin m) : f (finProdFinEquiv (i,j)) =
      weight (c (visit hm word j.val)) (c (visit hm word (j.val+1))) := by
    have offset : (finProdFinEquiv (i,j)).val=m*i.val+j.val := by simp [finProdFinEquiv,Nat.add_comm]
    simp [f,timeline,visit,offset,Nat.add_assoc]
  simp only [step,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem residue (hm : 0<m) (word : Fin m → V) (anchor : V → Fin (r*m+1))
    (rep : ∀ v, timeline hm word r (anchor v)=v) :
    raw (r*m) (ties (timeline hm word r) anchor) ≡
      7^(r*m)*rooted hm word [MOD 8^r] := by
  classical
  rw [count_ties _ _ rep]
  have counts : rooted hm word = ∑ c : V → Color,
      if c (visit hm word 0)=1 ∧ proper hm word c then 1 else 0 := by
    simp [rooted,Fintype.card_subtype,Finset.sum_boole]
  rw [counts,Finset.mul_sum]
  apply Nat.ModEq.sum
  intro c _
  rw [periods factor]
  by_cases root : c (visit hm word 0)=1
  · have start : c (timeline hm word r 0)=1 := root
    by_cases ok : proper hm word c
    · simp [start,root,ok,factor,show ∀ i : Fin m, _ from ok,pow_mul,Nat.mul_comm,Nat.ModEq]
    · obtain ⟨j,hj⟩ : ∃ j : Fin m, c (visit hm word j.val)=c (visit hm word (j.val+1)) := by
        simpa [proper] using ok
      have div := Finset.dvd_prod_of_mem (fun i : Fin m => factor (c (visit hm word i.val))
        (c (visit hm word (i.val+1)))) (Finset.mem_univ j)
      rw [show factor (c (visit hm word j.val)) (c (visit hm word (j.val+1)))=8 by simp [factor,hj]] at div
      simpa [start,root,ok] using (pow_dvd_pow_of_dvd div r).modEq_zero_nat
  · have start : c (timeline hm word r 0)≠1 := root
    simp [start,root,Nat.ModEq]

/-- Cancel a known unit before taking the least nonnegative residue. -/
def unscale (factor modulus total : ℕ) : ℕ :=
  ((factor : ZMod modulus)⁻¹ * (total : ZMod modulus)).val

theorem unscale_eq {factor modulus total target : ℕ} (cop : factor.Coprime modulus)
    (eq : total ≡ factor*target [MOD modulus]) (large : target<modulus) :
    unscale factor modulus total=target := by
  have h := (ZMod.natCast_eq_natCast_iff ..).mpr eq
  have unit : IsUnit (factor : ZMod modulus) := (ZMod.unitOfCoprime _ cop).isUnit
  unfold unscale
  let : NeZero modulus := ⟨by omega⟩
  rw [h,Nat.cast_mul,← mul_assoc,ZMod.inv_mul_of_unit _ unit,one_mul,ZMod.val_natCast_of_lt large]

/-- Decode the unrestricted ordered-gate count for a repeated walk. -/
def decode (frames repeats total : ℕ) : ℕ := unscale (7^frames) (8^repeats) total

theorem decode_eq {frames r total target : ℕ} (eq : total ≡ 7^frames*target [MOD 8^r])
    (large : target<8^r) : decode frames r total=target :=
  unscale_eq (((by decide : Nat.Coprime 7 8).pow_left _).pow_right _) eq large

theorem recover (hm : 0<m) (word : Fin m → V) (anchor : V → Fin (r*m+1))
    (rep : ∀ v, timeline hm word r (anchor v)=v) (large : rooted hm word<8^r) :
    decode (r*m) r (raw (r*m) (ties (timeline hm word r) anchor))=rooted hm word := decode_eq (residue hm word anchor rep) large

theorem enough (hm : 0<m) (word : Fin m → V) :
    rooted hm word < 8^(2*Fintype.card V+1) := by
  classical
  have h : rooted hm word ≤ 9^Fintype.card V := by
    simpa [rooted,Fintype.card_pi] using Fintype.card_subtype_le
      (fun c : V → Color => c (visit hm word 0)=1 ∧ proper hm word c)
  calc
    _ ≤ _ := h
    _ ≤ (8^2)^Fintype.card V := Nat.pow_le_pow_left (by decide) _
    _ < 8^(2*Fintype.card V+1) := by
      rw [← pow_mul,pow_succ]
      have hpos : 0<8^(2*Fintype.card V) := by positivity
      omega

end D5.S3.Geometry.AngularReadouts.RawGateColorCount
