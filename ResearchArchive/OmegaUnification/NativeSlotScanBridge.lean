import NativeSlotLargeModulus
import NativeSlotThreeSamples
namespace NativeSlotScanBridge
open NativeSlotThreeSamples NativeSlotLargeModulus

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
  have b : z.natAbs % M = (M-d) % M := by exact_mod_cast (show _ % (M : ℤ) = _ % (M : ℤ) from a.trans c)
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
  simp only [folded,obs,NativeSlotThreeSamples.singleton,x,y,z]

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
    rw [NativeSlotThreeSamples.unique h hx hy z]
  · exact (mixed h hm hx hk z).elim
  · exact (mixed h hm hy hj z.symm).elim
  exact NativeSlotLargeModulus.unique (by omega : 34 < (M:ℤ)) hj hk e

#print axioms recoverAll
#print axioms mixed
#print axioms evalRow
#print axioms foldedValue
end NativeSlotScanBridge
