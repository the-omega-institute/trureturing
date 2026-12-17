/- GID: D5/S0/Observation/UnsignedDistanceScan
   generality: G
   mirror-B: D5/B/S0/Observation/UnsignedDistanceScan
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Recover alternating prime-power progressions from eighteen unsigned distance sums. -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Prime.Basic

/-! Unsigned distance measurements on a finite progression. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.Observation.UnsignedDistanceScan

namespace LargeModulus
abbrev Slot := Fin 18
abbrev Row := Slot → ℤ

def scan (a : Row) (x : ℤ) := ∑ k, a k * |x-k.val|

theorem recover (a : Row) (i : Slot) :
    scan a (i.val-1 : ℤ) - 2*scan a i.val + scan a (i.val+1 : ℤ) = 2*a i := by
  unfold scan
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · have e : |(i.val:ℤ)-1-i.val| = 1 := by simp only [abs_eq_max_neg]; omega
    have f : |(i.val:ℤ)+1-i.val| = 1 := by simp only [abs_eq_max_neg]; omega
    rw [e,f,sub_self,abs_zero]
    ring
  intro k _ n
  have h : |(i.val:ℤ)-1-k.val| - 2*|(i.val:ℤ)-k.val| + |(i.val:ℤ)+1-k.val| = 0 := by
    have : i.val ≠ k.val := fun eq => n (Fin.ext eq.symm)
    simp only [abs_eq_max_neg]
    omega
  rw [show 2*(a k*|(i.val:ℤ)-k.val|) = a k*(2*|(i.val:ℤ)-k.val|) by ring,
    ← mul_sub,← mul_add,h,mul_zero]

theorem ends (a : Row) :
    17*scan a (-1) = 18*scan a 0 + scan a 17 ∧
    17*scan a 18 = scan a 0 + 18*scan a 17 := by
  constructor <;> unfold scan <;>
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib] <;>
    apply Finset.sum_congr rfl <;> intro k _
  · have h : 17*|(-1:ℤ)-k.val| = 18*|(0:ℤ)-k.val|+|(17:ℤ)-k.val| := by simp only [abs_eq_max_neg]; omega
    linarith only [congrArg (fun x => a k*x) h]
  have h : 17*|(18:ℤ)-k.val| = |(0:ℤ)-k.val|+18*|(17:ℤ)-k.val| := by simp only [abs_eq_max_neg]; omega
  linarith only [congrArg (fun x => a k*x) h]

def Large (M : ℤ) (a : Row) (j : Slot) :=
  a j = (-1 : ℤ)^j.val ∧ ∀ k, k ≠ j → M ∣ a k

theorem residue {M : ℤ} {a : Row} {j : Slot} (h : Large M a j) (x : ℤ) :
    scan a x ≡ (-1 : ℤ)^j.val * |x-j.val| [ZMOD M] := by
  unfold scan
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),h.1]
  have e : M ∣ ∑ k ∈ Finset.univ.erase j, a k * |x-k.val| :=
    Finset.dvd_sum fun k hk => dvd_mul_of_dvd_left (h.2 k (Finset.mem_erase.mp hk).1) _
  simpa using (Int.ModEq.refl ((-1 : ℤ)^j.val * |x-j.val|)).add e.modEq_zero_int

theorem small {M : ℤ} (hm : 34 < M) (j i : Slot)
    (h : M ∣ 2*((-1 : ℤ)^j.val * |(i.val:ℤ)-j.val|)) : i = j := by
  have d : M ∣ 2*|(i.val:ℤ)-j.val| := by
    rcases neg_one_pow_eq_or ℤ j.val with e|e <;> simpa [e] using h
  have z := Int.eq_zero_of_dvd_of_nonneg_of_lt (by simp only [abs_eq_max_neg]; omega)
    (by simp only [abs_eq_max_neg]; omega) d
  simp only [abs_eq_max_neg] at z
  apply Fin.ext
  omega

theorem locate {M : ℤ} (hm : 34 < M) {a b : Row} {j k : Slot}
    (ha : Large M a j) (hb : Large M b k)
    (e : ∀ i : Slot, |scan a i.val| = |scan b i.val|) : j = k := by
  have x := residue ha j.val
  simp only [sub_self,abs_zero,mul_zero] at x
  have y : scan b j.val ≡ 0 [ZMOD M] := by
    rcases abs_eq_abs.mp (e j) with h|h
    · rwa [← h]
    rw [h] at x
    simpa using x.neg
  exact small hm k j (dvd_mul_of_dvd_right
    (Int.modEq_zero_iff_dvd.mp ((residue hb j.val).symm.trans y)) 2)

theorem away {M : ℤ} (hm : 34 < M) {a b : Row} {j : Slot}
    (ha : Large M a j) (hb : Large M b j)
    (e : ∀ i : Slot, |scan a i.val| = |scan b i.val|) (i : Slot) (n : i ≠ j) :
    scan a i.val = scan b i.val := by
  rcases abs_eq_abs.mp (e i) with h|h
  · exact h
  have x := residue ha i.val
  rw [h] at x
  have d := ((residue hb i.val).neg.symm.trans x).dvd
  rw [sub_neg_eq_add,← two_mul] at d
  exact (n (small hm j i d)).elim

theorem fill {a b : Row} (j : Slot) (hj : a j = b j)
    (e : ∀ i : Slot, i ≠ j → scan a i.val = scan b i.val) :
    scan a j.val = scan b j.val := by
  have x := recover a j
  have y := recover b j
  rw [hj] at x
  by_cases l : j.val = 0
  · have m := e 1 (by intro h; rw [← h] at l; contradiction)
    have n := e 17 (by intro h; rw [← h] at l; contradiction)
    rw [l] at x y ⊢
    norm_num at x y m n ⊢
    linarith [(ends a).1,(ends b).1]
  by_cases r : j.val = 17
  · have m := e 16 (by intro h; rw [← h] at r; contradiction)
    have n := e 0 (by intro h; rw [← h] at r; contradiction)
    rw [r] at x y ⊢
    norm_num at x y m n ⊢
    linarith [(ends a).2,(ends b).2]
  have m := e ⟨j.val-1,by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  have n := e ⟨j.val+1,by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  simp only [Nat.cast_sub (show 1 ≤ j.val by omega),Nat.cast_add,Nat.cast_one] at m n
  linarith

theorem unique {M : ℤ} (hm : 34 < M) {a b : Row} {j k : Slot}
    (ha : Large M a j) (hb : Large M b k)
    (e : ∀ i : Slot, |scan a i.val| = |scan b i.val|) : a = b := by
  have jk := locate hm ha hb e
  subst k
  have f (i : Slot) : scan a i.val = scan b i.val := by
    by_cases n : i = j
    · subst i
      exact fill j (ha.1.trans hb.1.symm) (away hm ha hb e)
    exact away hm ha hb e i n
  have g (x : ℤ) (lo : -1 ≤ x) (hi : x ≤ 18) : scan a x = scan b x := by
    have m := f 0
    have n := f 17
    norm_num at m n
    by_cases l : x = -1
    · subst x
      linarith [(ends a).1,(ends b).1]
    by_cases r : x = 18
    · subst x
      linarith [(ends a).2,(ends b).2]
    simpa only [Int.toNat_of_nonneg (show 0 ≤ x by omega)] using f ⟨x.toNat,by omega⟩
  funext i
  have x := recover a i
  rw [g _ (by omega) (by omega),f i,g _ (by omega) (by omega)] at x
  linarith [recover b i]

end LargeModulus
namespace ThreeSamples

abbrev Triple := Nat × Nat × Nat

def shapes (q : Nat) : List Triple :=
  (List.range 18).flatMap fun j =>
    ((List.range (j+1)).filter fun d => 18 ≤ j+d).map fun d => (q,j,d)

def sample (x : Triple) (i : Nat) : Nat :=
  let (q,j,d) := x
  ((List.range (j/d+1)).foldl (fun (s : Int) m =>
    let k := j-m*d
    let a := Int.ofNat (((i-k)+(k-i))*q^m)
    if k%2 = 0 then s+a else s-a) 0).natAbs

def key (x : Triple) : Triple := (sample x 0,sample x 6,sample x 13)

def fold (M x : Nat) := min (x%M) (M-x%M)
def folded (M : Nat) (x : Triple) : Triple := (fold M x.1,fold M x.2.1,fold M x.2.2)
def singleton (j : Nat) : Triple := (j,(6-j)+(j-6),(13-j)+(j-13))

def check (M : Nat) (qs : List Nat) : Bool :=
  let rows := (qs.flatMap shapes).map key
  rows.length == 81*qs.length && decide rows.Nodup &&
    rows.all fun x => !((List.range 18).map singleton).contains (folded M x)

def groups : List (Nat × List Nat) :=
  [(64,[2,4,8,16,32]),(81,[3,9,27]),(125,[5,25]),(49,[7]),
   (121,[11]),(169,[13]),(289,[17]),(361,[19]),(529,[23]),(841,[29]),(961,[31])]

theorem count : (groups.map (fun g => 81*g.2.length)).sum = 1458 := by decide +kernel

-- Kernel reduction checks all 1458 arithmetic triples and their folded residues.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem allCases : groups.all (fun g => check g.1 g.2) = true := by decide +kernel

theorem certified (M : Nat) (qs : List Nat) (h : (M,qs) ∈ groups) :
    check M qs = true := List.all_eq_true.mp allCases _ h

private theorem inject {x y : Triple} (l : List Triple) (nd : (l.map key).Nodup)
    (a : x ∈ l) (b : y ∈ l) (e : key x = key y) : x = y := by
  induction l with
  | nil => simp at a
  | cons z l ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp a with rfl|ax <;> rcases List.mem_cons.mp b with rfl|by'
    · rfl
    · exact (nd.1 (List.mem_map.mpr ⟨_,by',e.symm⟩)).elim
    · exact (nd.1 (List.mem_map.mpr ⟨_,ax,e⟩)).elim
    exact ih nd.2 ax by'

theorem unique {M : Nat} {qs : List Nat} (h : (M,qs) ∈ groups)
    {x y : Triple} (a : x ∈ qs.flatMap shapes) (b : y ∈ qs.flatMap shapes)
    (e : key x = key y) : x = y := by
  have c := certified M qs h
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at c
  exact inject _ c.1.2 a b e

theorem separate {M : Nat} {qs : List Nat} (h : (M,qs) ∈ groups)
    {x : Triple} (a : x ∈ qs.flatMap shapes) (j : Nat) (hj : j < 18) :
    folded M (key x) ≠ singleton j := by
  have c := certified M qs h
  simp only [check,Bool.and_eq_true] at c
  have n := List.all_eq_true.mp c.2 (key x) (List.mem_map.mpr ⟨x,a,rfl⟩)
  intro e
  have m : folded M (key x) ∈ (List.range 18).map singleton :=
    List.mem_map.mpr ⟨j,List.mem_range.mpr hj,e.symm⟩
  simp [m] at n

end ThreeSamples
namespace ScanBridge
open ThreeSamples LargeModulus

theorem foldedValue (M d : Nat) (z : Int) (h : 2*d < M)
    (e : z ≡ (d : ℤ) [ZMOD M] ∨ z ≡ -(d : ℤ) [ZMOD M]) :
    fold M z.natAbs = d := by
  have a : (z.natAbs : ℤ) ≡ (d : ℤ) [ZMOD M] ∨ (z.natAbs : ℤ) ≡ -(d : ℤ) [ZMOD M] := by
    rw [Int.natCast_natAbs]
    rcases le_total 0 z with p|p
    · rwa [abs_of_nonneg p]
    rw [abs_of_nonpos p]
    rcases e with e|e
    · exact Or.inr e.neg
    exact Or.inl (by simpa using e.neg)
  unfold fold
  rcases a with a|a
  · have b : z.natAbs % M = d % M := by exact_mod_cast (show _ % (M : ℤ) = _ % (M : ℤ) from a)
    rw [b,Nat.mod_eq_of_lt (by omega)]
    omega
  have c : -(d : ℤ) ≡ ((M-d : Nat) : ℤ) [ZMOD M] := by
    rw [Int.modEq_iff_dvd,Nat.cast_sub (by omega : d ≤ M)]
    simp
  have b : z.natAbs % M = (M-d) % M := by
    exact_mod_cast (show _ % (M : ℤ) = _ % (M : ℤ) from a.trans c)
  rw [b]
  by_cases n : d = 0
  · simp [n]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem largeFold {M : Nat} (hm : 34 < M) {a : Row} {j : Slot}
    (h : Large M a j) (i : Slot) :
    fold M (scan a i.val).natAbs = (i.val-j.val)+(j.val-i.val) := by
  apply foldedValue _ _ _ (by omega)
  have e := residue h i.val
  rw [show |(i.val:ℤ)-j.val| = (((i.val-j.val)+(j.val-i.val) : Nat) : ℤ) by
    simp only [abs_eq_max_neg]; omega] at e
  rcases neg_one_pow_eq_or ℤ j.val with p|p
  · left; simpa [p] using e
  right; simpa [p] using e

def addTerm (q j d : Nat) (a : Row) (m : Nat) : Row := fun i =>
  let k := j-m*d
  a i + if i.val = k then (if k%2 = 0 then (q:ℤ)^m else -((q:ℤ)^m)) else 0

def row (x : Triple) : Row :=
  let (q,j,d) := x
  (List.range (j/d+1)).foldl (addTerm q j d) (fun _ => 0)

theorem step (q j d m i : Nat) (hj : j < 18) (a : Row) :
    scan (addTerm q j d a m) i =
    let k := j-m*d
    let b := Int.ofNat (((i-k)+(k-i))*q^m)
    if k%2 = 0 then scan a i+b else scan a i-b := by
  let k := j-m*d
  let u : Slot := ⟨k,by unfold k; omega⟩
  unfold scan
  simp only [addTerm,add_mul,Finset.sum_add_distrib]
  conv_lhs => rhs; rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _) (by
    intro b _ n
    rw [ite_eq_right (show b.val ≠ j-m*d from fun e => n (Fin.ext e)),zero_mul])]
  · have eq : |(i:ℤ)-u.val| = (((i-k)+(k-i) : Nat) : ℤ) := by
      change |(i:ℤ)-k| = _
      simp only [abs_eq_max_neg]; omega
    rw [eq,ite_eq_left (show u.val = j-m*d from rfl)]
    simp only [Int.ofNat_eq_natCast,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
    unfold k
    split <;> ring

theorem evalRow (q j d i : Nat) (hj : j < 18) :
    (scan (row (q,j,d)) i).natAbs = sample (q,j,d) i := by
  have aux (l : List Nat) (a : Row) :
      scan (l.foldl (addTerm q j d) a) i =
      l.foldl (fun (s : Int) m =>
        let k := j-m*d
        let b := Int.ofNat (((i-k)+(k-i))*q^m)
        if k%2 = 0 then s+b else s-b) (scan a i) := by
    induction l generalizing a with
    | nil => rfl
    | cons m l ih => rw [List.foldl_cons,List.foldl_cons,ih,step q j d m i hj]
  simp only [row,sample,aux,show scan (fun _ => 0) i = 0 by simp [scan]]

def obs (a : Row) : Triple :=
  ((scan a 0).natAbs,(scan a 6).natAbs,(scan a 13).natAbs)

theorem smallKey {qs : List Nat} {x : Triple} (h : x ∈ qs.flatMap shapes) :
    obs (row x) = key x := by
  obtain ⟨q,_,hx⟩ := List.mem_flatMap.mp h
  obtain ⟨j,hj,hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hx
  unfold obs key
  rw [← evalRow q j d 0 (List.mem_range.mp hj),← evalRow q j d 6 (List.mem_range.mp hj),
    ← evalRow q j d 13 (List.mem_range.mp hj)]
  rfl

theorem largeKey {M : Nat} (hm : 34 < M) {a : Row} {j : Slot} (h : Large M a j) :
    folded M (obs a) = singleton j.val := by
  have x := largeFold hm h 0
  have y := largeFold hm h 6
  have z := largeFold hm h 13
  norm_num at x y z
  simp only [folded,obs,ThreeSamples.singleton,x,y,z]

def Candidate (M : Nat) (qs : List Nat) (a : Row) :=
  (∃ x ∈ qs.flatMap shapes, a = row x) ∨ ∃ j, Large M a j

theorem mixed {M : Nat} {qs : List Nat} (h : (M,qs) ∈ groups) (hm : 34 < M)
    {x : Triple} (hx : x ∈ qs.flatMap shapes) {a : Row} {j : Slot} (ha : Large M a j) :
    obs (row x) ≠ obs a := by
  intro e
  apply separate h hx j.val j.isLt
  rw [← smallKey hx,e,largeKey hm ha]

theorem recoverAll {M : Nat} {qs : List Nat} (h : (M,qs) ∈ groups) (hm : 34 < M)
    {a b : Row} (ha : Candidate M qs a) (hb : Candidate M qs b)
    (e : ∀ i : Slot, |scan a i.val| = |scan b i.val|) : a = b := by
  have eq (i : Slot) : (scan a i.val).natAbs = (scan b i.val).natAbs := by
    exact_mod_cast (show ((scan a i.val).natAbs : ℤ) = ((scan b i.val).natAbs : ℤ) by
      rw [Int.natCast_natAbs,Int.natCast_natAbs,e])
  have z : obs a = obs b := by
    have u := eq 0
    have v := eq 6
    have w := eq 13
    norm_num at u v w
    simp only [obs,u,v,w]
  rcases ha with ⟨x,hx,rfl⟩|⟨j,hj⟩ <;> rcases hb with ⟨y,hy,rfl⟩|⟨k,hk⟩
  · rw [smallKey hx,smallKey hy] at z
    rw [ThreeSamples.unique h hx hy z]
  · exact (mixed h hm hx hk z).elim
  · exact (mixed h hm hy hj z.symm).elim
  exact LargeModulus.unique (by omega : 34 < (M:ℤ)) hj hk e

end ScanBridge
namespace PowerCoverage
open LargeModulus ScanBridge ThreeSamples

def table (p : Nat) (n : Nat) :=
  (p^n, (List.range (n-1)).map (fun k => p^(k+1)))

theorem finite : ∀ i : Fin 35, i.val.Prime →
    ∃ n : Fin 7, 34 < i.val^n.val ∧ table i.val n.val ∈ groups := by decide +kernel

theorem cover (p : Nat) (hp : p.Prime) :
    ∃ M qs, 34 < M ∧ ((M,qs) ∈ groups ∨ qs = []) ∧
      ∀ n : Nat, 0 < n → p^n ∈ qs ∨ M ∣ p^n := by
  by_cases h : p < 35
  · obtain ⟨i,hi,hg⟩ := finite ⟨p,h⟩ hp
    refine ⟨p^i.val,(table p i.val).2,hi,Or.inl hg,?_⟩
    intro n hn
    by_cases e : i.val ≤ n
    · exact Or.inr (pow_dvd_pow p e)
    left
    exact List.mem_map.mpr ⟨n-1,List.mem_range.mpr (by omega),by rw [Nat.sub_add_cancel hn]⟩
  exact ⟨p,[],by omega,Or.inr rfl,fun n hn => Or.inr (dvd_pow_self p (by omega))⟩

theorem divisibleRow (q d M : Nat) (j : Slot) (hd : 0 < d) (hm : M ∣ q) :
    Large M (row (q,j.val,d)) j := by
  have aux (n : Nat) (hn : n*d ≤ j.val) :
      Large M ((List.range (n+1)).foldl (addTerm q j.val d) (fun _ => 0)) j := by
    induction n with
    | zero =>
      constructor
      · have parity : ∀ i : Slot, (if i.val % 2 = 0 then (1:ℤ) else -1) = (-1:ℤ)^i.val := by
          decide +kernel
        simpa [List.range_succ,addTerm] using parity j
      intro k hk
      have ne : k.val ≠ j.val := fun e => hk (Fin.ext e)
      simp [List.range_succ,addTerm,ne]
    | succ n ih =>
      rw [Nat.succ_mul] at hn
      specialize ih (by omega)
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      constructor
      · have ne : j.val ≠ j.val - (n+1)*d := by
          have : 0 < (n+1)*d := Nat.mul_pos (by omega) hd
          rw [Nat.succ_mul]
          omega
        simp [addTerm,ne,ih.1]
      intro k hk
      apply dvd_add (ih.2 k hk)
      have dv : (M:ℤ) ∣ (q:ℤ)^(n+1) := dvd_pow (by exact_mod_cast hm) (by omega)
      split
      · split
        · exact dv
        exact dvd_neg.mpr dv
      exact dvd_zero _
  exact aux _ (Nat.div_mul_le_self _ _)

/-- Singletons and complete progressions of a fixed prime and arbitrary positive exponent. -/
def Family (p : Nat) (a : Row) :=
  (∃ j : Slot, a j = (-1 : ℤ)^j.val ∧ ∀ k, k ≠ j → a k = 0) ∨
  ∃ (j : Slot) (d n : Nat), 0 < d ∧ d ≤ j.val ∧ 18 ≤ j.val+d ∧ 0 < n ∧
    a = row (p^n,j.val,d)

theorem classified {p M : Nat} {qs : List Nat}
    (hc : ∀ n : Nat, 0 < n → p^n ∈ qs ∨ M ∣ p^n)
    {a : Row} (ha : Family p a) : Candidate M qs a := by
  rcases ha with ⟨j,hj,z⟩|⟨j,d,n,hd,le,top,hn,rfl⟩
  · exact Or.inr ⟨j,hj,fun k h => by rw [z k h]; exact dvd_zero _⟩
  rcases hc n hn with h|h
  · left
    refine ⟨_, List.mem_flatMap.mpr ⟨p^n,h,?_⟩,rfl⟩
    apply List.mem_flatMap.mpr
    refine ⟨j.val,List.mem_range.mpr j.isLt,List.mem_map.mpr ⟨d,?_,rfl⟩⟩
    simp [top,Nat.lt_succ_of_le le]
  exact Or.inr ⟨j,divisibleRow _ _ _ j hd h⟩

end PowerCoverage

open LargeModulus ScanBridge PowerCoverage

/-- Eighteen unsigned observations determine every coefficient in the family. -/
theorem recovery {p : Nat} (hp : p.Prime) {a b : Row} (ha : Family p a) (hb : Family p b)
    (e : ∀ i : Slot, |scan a i.val| = |scan b i.val|) : a = b := by
  obtain ⟨M,qs,hm,g,c⟩ := cover p hp
  have x := classified c ha
  have y := classified c hb
  rcases g with g|rfl
  · exact recoverAll g hm x y e
  simp only [Candidate,List.flatMap_nil,List.not_mem_nil,false_and,exists_false,false_or] at x y
  obtain ⟨j,hj⟩ := x
  obtain ⟨k,hk⟩ := y
  exact LargeModulus.unique (by omega : 34 < (M:ℤ)) hj hk e

end D5.S0.Observation.UnsignedDistanceScan
