/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CyclicExclusion
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/CyclicExclusion
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exclude mutually compatible cyclic exterior rows. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CyclicCandidates

/-! Finite obstruction for Requests 2862. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane.CyclicCorrelation

abbrev radix : Nat := 72057594037927936

def pack (f : Row → Nat) : List Row → Nat
  | [] => 0
  | r :: rs => f r + radix * pack f rs

def batch : Row → List Row → Nat
  | [], _ => 0
  | x :: xs, rs => code forward x * pack (fun r => code backward (r.headD [])) rs +
      batch xs (rs.map List.tail)

private theorem emptyBatch (a : Row) : batch a [] = 0 := by
  induction a <;> simp_all [batch, pack]

private theorem batch_cons (a b : Row) (bs : List Row) :
    batch a (b :: bs) = dot (a.zip b) + radix * batch a bs := by
  induction a generalizing b bs with
  | nil => simp [batch, dot]
  | cons x xs ih =>
    simp only [batch, pack, List.map_cons, ih, Nat.mul_add]
    rw [Nat.mul_left_comm (code forward x) radix]
    cases b <;> simp [List.zip, dot, code, radix]
    omega

def unitWord (bs : List Row) := pack (fun _ => 1) bs

def low (s u : Nat) := s &&& (268435455 * u)

private theorem low_cons (s u v : Nat) :
    low (s + radix * v) (1 + radix * u) =
      s % 268435456 + radix * low (s / radix + v) u := by
  let t := s + radix * v
  let m := 268435455 * (1 + radix * u)
  have hi : (t &&& m) / 2^56 = (t / 2^56 &&& m / 2^56) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [← Nat.testBit_add, Nat.testBit_and, Nat.testBit_and, ← Nat.testBit_add, ← Nat.testBit_add]
  have h := Nat.mod_add_div (t &&& m) (2^56)
  rw [hi, Nat.and_mod_two_pow] at h
  have mt : m % 2^56 = 2^28 - 1 := by unfold m radix; omega
  have md : m / 2^56 = 268435455 * u := by unfold m radix; omega
  have td : t / 2^56 = s / radix + v := by unfold t radix; omega
  rw [mt,md,td,Nat.and_two_pow_sub_one_eq_mod] at h
  have tt : t % 2^56 % 2^28 = s % 268435456 := by unfold t radix; omega
  rw [tt] at h
  exact h.symm

def biased (s u k : Nat) := low s u + low (s / 268435456) u + k * u

def flags (a : Row) (bs : List Row) : Nat :=
  let s := batch a bs
  let u := unitWord bs
  (biased s u 1037950430 ^^^ biased s u 1037950429) &&& (1073741824 * u)

def smallRow (r : Row) : Prop := r.length ≤ 7 ∧ ∀ c ∈ r, c.length ≤ 2

private theorem dotBound (a b : Row) (ha : smallRow a) (hb : smallRow b) :
    dot (a.zip b) ≤ 7881299347898368 := by
  have cf : ∀ i : Fin 7, forward i ≤ 16777216 := by decide
  have cell (f : Fin 7 → Nat) (p : ∀ i, f i ≤ 16777216) (c : Cell)
      (h : c.length ≤ 2) : code f c ≤ 33554432 := by
    cases c with
    | nil => simp [code]
    | cons x xs =>
      cases xs with
      | nil => simp only [code, Nat.add_zero]; exact (p x).trans (by decide)
      | cons y ys =>
        have : ys = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at h; omega)
        subst ys
        simp only [code]
        have := p x
        have := p y
        omega
  have aux (xs ys : Row) (hx : ∀ c ∈ xs, c.length ≤ 2) (hy : ∀ c ∈ ys, c.length ≤ 2) :
      dot (xs.zip ys) ≤ 1125899906842624 * xs.length := by
    induction xs generalizing ys with
    | nil => simp [dot]
    | cons x xs ih =>
      cases ys with
      | nil => simp [dot]
      | cons y ys =>
        simp only [List.forall_mem_cons] at hx hy
        have h := Nat.mul_le_mul (cell forward cf x hx.1)
          (cell backward (fun i => cf (-i)) y hy.1)
        have k := ih ys hx.2 hy.2
        change code forward x * code backward y + dot (xs.zip ys) ≤
          1125899906842624 * (xs.length + 1)
        omega
  exact (aux a b ha.2 hb.2).trans (Nat.mul_le_mul_left _ ha.1)

private theorem bias_cons (s u v k : Nat) (hs : s ≤ 7881299347898368) :
    biased (s + radix * v) (1 + radix * u) k =
      (s % 268435456 + s / 268435456 + k) + radix * biased v u k := by
  have a : s / radix = 0 := by unfold radix; omega
  have c : (s + radix * v) / 268435456 % 268435456 = s / 268435456 := by
    unfold radix; omega
  have d : (s + radix * v) / 268435456 / radix = v / 268435456 := by
    unfold radix; omega
  unfold biased
  rw [low_cons,a,Nat.zero_add]
  have hh := low_cons ((s + radix * v) / 268435456) u 0
  rw [Nat.mul_zero,Nat.add_zero,c,d,Nat.add_zero] at hh
  rw [hh,Nat.mul_add k,Nat.mul_one,Nat.mul_left_comm k radix]
  unfold radix
  omega

private theorem bias_bit (a b : Row) (bs : List Row) (ha : smallRow a) (hb : smallRow b)
    (i k : Nat) (hk : k ≤ 1073741824) :
    (biased (batch a (b :: bs)) (unitWord (b :: bs)) k).testBit (i + 56) =
      (biased (batch a bs) (unitWord bs) k).testBit i := by
  have h := dotBound a b ha hb
  rw [batch_cons, show unitWord (b :: bs) = 1 + radix * unitWord bs from rfl,
    bias_cons _ _ _ _ h, Nat.testBit_add]
  congr 1
  unfold radix
  omega

private theorem flag_head (a b : Row) (bs : List Row) (ha : smallRow a) (hb : smallRow b)
    (h : compatible a b) : (flags a (b :: bs)).testBit 30 = true := by
  have hs := dotBound a b ha hb
  have e := ((correlation_test _).mp h).1
  have t : dot (a.zip b) % 268435456 + dot (a.zip b) / 268435456 = 35791394 := by
    omega
  unfold flags
  dsimp only
  rw [batch_cons, show unitWord (b :: bs) = 1 + radix * unitWord bs from rfl,
    bias_cons _ _ _ _ hs,bias_cons _ _ _ _ hs,t,Nat.testBit_and,Nat.testBit_xor]
  simp only [Nat.testBit_eq_decide_div_mod_eq,radix]
  have rule : ∀ x y z : Bool, x = true → y = false → z = true →
      ((x ^^ y) && z) = true := by decide
  apply rule <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] <;> omega

private theorem flag_tail (a b : Row) (bs : List Row) (ha : smallRow a) (hb : smallRow b)
    (i : Nat) : (flags a (b :: bs)).testBit (i+56) = (flags a bs).testBit i := by
  unfold flags
  dsimp only
  rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_xor,
    bias_bit a b bs ha hb _ _ (by decide),bias_bit a b bs ha hb _ _ (by decide)]
  rw [Nat.testBit_add,show unitWord (b :: bs) = 1 + radix * unitWord bs from rfl]
  have eq : 1073741824 * (1 + radix * unitWord bs) / 2^56 = 1073741824 * unitWord bs := by
    unfold radix
    omega
  rw [eq]

private theorem flagged (a : Row) (bs : List Row) (ha : smallRow a)
    (hs : ∀ r ∈ bs, smallRow r) (i : Nat) (b : Row) (hi : bs[i]? = some b)
    (h : compatible a b) : (flags a bs).testBit (30 + 56*i) = true := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
    simp only [List.forall_mem_cons] at hs
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hi
      subst r
      exact flag_head _ _ _ ha hs.1 h
    | succ i =>
      rw [Nat.mul_succ,← Nat.add_assoc,flag_tail a r rs ha hs.1]
      exact ih hs.2 i (by simpa using hi)

def visit (f : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, i, m => m == 0 || f i
  | n+1, i, m =>
    if m == 0 then true else
    let k := 2 ^ n
    visit f n i (m % (2 ^ (56*k))) &&
      visit f n (i+k) (m / (2 ^ (56*k)))

private theorem visited (f : Nat → Bool) (n i m j : Nat) (hj : j < 2^n)
    (h : m.testBit (30 + 56*j) = true) (v : visit f n i m = true) : f (i+j) = true := by
  have nz : m ≠ 0 := by intro e; simp [e] at h
  induction n generalizing i m j with
  | zero =>
    have e : j = 0 := by simp at hj; exact hj
    simpa [visit,nz,e] using v
  | succ n ih =>
    rw [visit,if_neg (by simpa using nz),Bool.and_eq_true] at v
    by_cases a : j < 2^n
    · have t : (m % 2^(56*2^n)).testBit (30+56*j) = true := by
        rw [Nat.testBit_mod_two_pow,h,decide_eq_true (by omega : 30+56*j < 56*2^n)]
        rfl
      exact ih i _ j a t v.1 (by intro e; simp [e] at t)
    · rw [Nat.pow_succ] at hj
      have t : (m / 2^(56*2^n)).testBit (30+56*(j-2^n)) = true := by
        rw [← Nat.testBit_add, show 30+56*(j-2^n)+56*2^n = 30+56*j by omega]
        exact h
      rw [show i+j = i+2^n+(j-2^n) by omega]
      exact ih _ _ _ (by omega) t v.2 (by intro e; simp [e] at t)

def testRow (a : Row) (bs cs : List Row) : Bool :=
  visit (fun j => match bs[j]? with
    | none => false
    | some b => (flags a cs &&& flags b cs) == 0) 11 0 (flags a bs)

def testGroup (ds : List Triple) : Bool :=
  (candidates .a124 ds).all fun a =>
    testRow a (candidates .b235 steps) (candidates .c156 steps)

def small (r : Row) : Bool := r.length ≤ 7 && r.all fun c => c.length ≤ 2

private theorem ofSmall {r : Row} (h : small r = true) : smallRow r := by
  simpa [small,smallRow,List.all_eq_true] using h

private theorem noTriangle (a b c : Row) (bs cs : List Row) (ha : smallRow a)
    (hb : ∀ r ∈ bs, smallRow r) (hc : ∀ r ∈ cs, smallRow r)
    (len : bs.length ≤ 2048) (memB : b ∈ bs) (memC : c ∈ cs)
    (test : testRow a bs cs = true) (ab : compatible a b) (ac : compatible a c)
    (bc : compatible b c) : False := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp memB
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp memC
  have ilt : i < bs.length := by
    by_contra! h
    rw [List.getElem?_eq_none h] at hi
    contradiction
  have v := visited _ 11 0 _ i (by omega) (flagged a bs ha hb i b hi ab) test
  simp only [Nat.zero_add, hi, beq_iff_eq] at v
  have t := congrArg (fun u : Nat => u.testBit (30 + 56*j)) v
  simp [Nat.testBit_and,flagged a cs ha hc j c hj ac,
    flagged b cs (hb b memB) hc j c hj bc] at t

def normalized (l : Line) (r : Row) : Prop :=
  ∃ d ∈ steps, ∃ x y, r = leftPart l d x ++ rightPart l d y

private theorem included (l : Line) (r : Row) (hr : normalized l r)
    (h : compatible baseRow r) : r ∈ candidates l steps := by
  obtain ⟨d,hd,x,y,rfl⟩ := hr
  exact candidates_complete l steps d x y hd h

def sizes : Bool :=
  (candidates .b235 steps).length ≤ 2048 &&
  (candidates .a124 steps).all small &&
  (candidates .b235 steps).all small &&
  (candidates .c156 steps).all small

private theorem exclude (sz : sizes = true)
    (checks : ∀ d ∈ steps, testGroup [d] = true) (a b c : Row)
    (na : normalized .a124 a) (nb : normalized .b235 b) (nc : normalized .c156 c)
    (ha : compatible baseRow a) (hb : compatible baseRow b) (hc : compatible baseRow c)
    (ab : compatible a b) (ac : compatible a c) : ¬ compatible b c := by
  simp only [sizes,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at sz
  obtain ⟨⟨⟨len,sa⟩,sb⟩,sc⟩ := sz
  have ma := included _ _ na ha
  have mb := included _ _ nb hb
  have mc := included _ _ nc hc
  refine noTriangle a b c _ _ (ofSmall (sa a ma)) (fun r hr => ofSmall (sb r hr))
    (fun r hr => ofSmall (sc r hr)) len mb mc ?_ ab ac
  obtain ⟨d,hd,x,y,rfl⟩ := na
  exact List.all_eq_true.mp (checks d hd) _
    (candidates_complete .a124 [d] d x y (by simp) ha)

set_option maxHeartbeats 16000000 in
private theorem sizeCheck : sizes = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private theorem group1 : testGroup [(1,2,3)] = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private theorem group2 : testGroup [(1,3,2)] = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private theorem group3 : testGroup [(2,1,3)] = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private theorem group4 : testGroup [(2,3,1)] = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private theorem group5 : testGroup [(3,1,2)] = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private theorem group6 : testGroup [(3,2,1)] = true := by decide +kernel

theorem four_row_obstruction (a b c : Row)
    (na : normalized .a124 a) (nb : normalized .b235 b) (nc : normalized .c156 c)
    (ha : compatible baseRow a) (hb : compatible baseRow b) (hc : compatible baseRow c)
    (ab : compatible a b) (ac : compatible a c) : ¬ compatible b c := by
  refine exclude sizeCheck ?_ a b c na nb nc ha hb hc ab ac
  intro d hd
  simp only [steps,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact group1
  · exact group2
  · exact group3
  · exact group4
  · exact group5
  · exact group6

end CPECCBridge.Biplane.CyclicCorrelation
