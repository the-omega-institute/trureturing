/- GID: D5/S3/Arith/Divisors/QuetCoverage
   generality: G
   mirror-B: D5/B/S3/Arith/Divisors/QuetCoverage
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Data.Nat.Factorization.Induction,mathlib/module/Mathlib.Order.Lattice.Nat,mathlib/module/Mathlib.Order.Interval.Finset.Nat,mathlib/module/Mathlib.Combinatorics.Pigeonhole]
   utility: kind=checker; basis=consumer=D5/S3/Arith/Divisors/QuetCoverage.result; instance=D5/S3/Arith/Divisors/QuetCoverage.seq
   digest: Quet’s greedy multiples of divisor counts cover every positive integer. -/

import D5.S3.Arith.Divisors.DivisorSubpower
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Combinatorics.Pigeonhole

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
namespace D5.S3.Arith.Divisors.QuetCoverage

/-- A positive multiple of the last divisor count outside the used prefix. -/
def candidate (a : ℕ → ℕ) (n m : ℕ) : Prop :=
  0 < m ∧ (a n).divisors.card ∣ m ∧ ∀ i : ℕ, i ≤ n → a i ≠ m

private abbrev tau (x : ℕ) := x.divisors.card

private theorem pp {p : ℕ} (hp : p.Prime) (e : ℕ) : tau (p^e) = e+1 := by
  simp [tau,Nat.divisors_prime_pow hp]

private theorem posTau {x : ℕ} (hx : 0 < x) : 0 < tau x :=
  card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hx.ne'⟩

private theorem binaryBound (n : ℕ) : n+1 ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

private theorem raised (n : ℕ) : ∃ f j : ℕ, n ≤ f ∧ f ≤ 2*n ∧ f+1 = 2^j := by
  induction n with
  | zero => exact ⟨0,0,by decide⟩
  | succ n ih =>
    obtain ⟨f,j,h,l,e⟩ := ih
    by_cases h' : n+1 ≤ f
    · exact ⟨f,j,h',by omega,e⟩
    · exact ⟨2*n+1,j+1,by omega,by omega,by rw [pow_succ,← e]; omega⟩

/- Raise every prime exponent to the next power of two minus one. -/
private theorem adjust (x : ℕ) (hx : 0 < x) :
    ∃ y j : ℕ, 0 < y ∧ x ∣ y ∧ y ∣ x^2 ∧ tau y = 2^j := by
  induction x using Nat.recOnPrimePow with
  | zero => omega
  | one => exact ⟨1,0,by simp [tau]⟩
  | prime_pow_mul a p n hp nd _ ih =>
    have ha : 0 < a := Nat.pos_of_ne_zero (by intro h; apply nd; rw [h]; exact dvd_zero p)
    obtain ⟨b,i,hb,dab,dba,eb⟩ := ih ha
    obtain ⟨f,j,l,u,e⟩ := raised n
    have cp : Nat.Coprime (p^f) b := by
      apply Nat.Coprime.pow_left
      apply hp.coprime_iff_not_dvd.mpr
      intro h
      exact nd (hp.dvd_of_dvd_pow (dvd_trans h dba))
    refine ⟨p^f*b,j+i,Nat.mul_pos (pow_pos hp.pos f) hb,
      mul_dvd_mul (pow_dvd_pow p l) dab,?_,?_⟩
    · rw [mul_pow,← pow_mul]
      exact mul_dvd_mul (pow_dvd_pow p (by omega)) dba
    · unfold tau
      rw [cp.card_divisors_mul,pow_add]
      exact congrArg₂ (· * ·) ((pp hp f).trans e) eb

private theorem smallConstant : ∃ C : ℕ, ∀ x : ℕ, 0 < x → tau x ^ 16 ≤ C*x := by
  obtain ⟨c,hc,h⟩ := DivisorSubpower.card_divisors_subpower (1/16) (by norm_num)
  obtain ⟨C,hC⟩ := exists_nat_gt (c^16)
  refine ⟨C,?_⟩
  intro x hx
  have e : ((tau x : ℝ)^16) ≤ (C : ℝ)*x := calc
    _ ≤ (c * (x : ℝ) ^ (1 / 16 : ℝ))^16 :=
      pow_le_pow_left₀ (by positivity) (h x hx.ne') _
    _ = c^16 * x := by
      rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg x)]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right hC.le (Nat.cast_nonneg _)
  exact_mod_cast e

private def rule (a : ℕ → ℕ) := ∀ n, candidate a n (a (n+1)) ∧
  ∀ m, candidate a n m → a (n+1) ≤ m

private def allowed (x : ℕ) (xs : List ℕ) (d : ℕ) := 0 < d ∧ tau x ∣ d ∧ d ∉ x :: xs

private noncomputable def pick : List ℕ → ℕ
  | [] => 1
  | x :: xs => sInf {d | allowed x xs d}

private noncomputable def hist : ℕ → List ℕ
  | 0 => []
  | n+1 => pick (hist n) :: hist n

/-- Quet's sequence, with the initial term at position zero. -/
noncomputable def seq (n : ℕ) := pick (hist n)

private theorem initial : seq 0 = 1 := rfl

private theorem past (n d : ℕ) : d ∈ hist n ↔ ∃ i < n, seq i = d := by
  induction n with
  | zero => simp [hist]
  | succ n ih =>
    rw [hist,List.mem_cons,ih]
    constructor
    · rintro (e|⟨i,hi,eq⟩)
      · exact ⟨n,by omega,e.symm⟩
      · exact ⟨i,by omega,eq⟩
    · rintro ⟨i,hi,e⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h
      · exact Or.inl e.symm
      · exact Or.inr ⟨i,h,e⟩

private theorem bridge (n d : ℕ) : candidate seq n d ↔ allowed (seq n) (hist n) d := by
  change (0 < d ∧ tau (seq n) ∣ d ∧ ∀ i ≤ n, seq i ≠ d) ↔
    (0 < d ∧ tau (seq n) ∣ d ∧ d ∉ hist (n+1))
  rw [past]
  simp only [Nat.lt_succ_iff,not_exists,not_and,Ne]

private theorem nextVal (n : ℕ) : seq (n+1) = sInf {d | allowed (seq n) (hist n) d} := rfl

private theorem chooseValid (n : ℕ) (h : 0 < seq n) : candidate seq n (seq (n+1)) := by
  have t := posTau h
  let b := (hist (n+1)).sum + 1
  have hb : 0 < b := by unfold b; omega
  rw [bridge,nextVal]
  refine Nat.sInf_mem (s:={d | allowed (seq n) (hist n) d}) ?_
  refine ⟨tau (seq n)*b,Nat.mul_pos t hb,dvd_mul_right _ _,?_⟩
  have aux {xs : List ℕ} {p : ℕ} (hp : p ∈ xs) : p ≤ xs.sum := by
    induction xs with
    | nil => simp at hp
    | cons x xs ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp hp with rfl | hh
      · omega
      · have := ih hh
        omega
  intro hin
  have l := aux (xs:=hist (n+1)) hin
  have := Nat.le_mul_of_pos_left b t
  unfold b at *
  omega

private theorem seqPos (n : ℕ) : 0 < seq n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact (chooseValid n ih).1

private theorem greedy : rule seq := by
  intro n
  refine ⟨chooseValid n (seqPos n),fun m hm => ?_⟩
  rw [nextVal]
  exact Nat.sInf_le (s:={d | allowed (seq n) (hist n) d}) ((bridge n m).mp hm)

private theorem injective : Function.Injective seq := by
  have aux (i j : ℕ) (l : i < j) : seq i ≠ seq j := by
    cases j with
    | zero => omega
    | succ j => exact (greedy j).1.2.2 i (by omega)
  intro i j e
  rcases lt_trichotomy i j with l|l|l
  · exact (aux i j l e).elim
  · exact l
  · exact (aux j i l e.symm).elim

private theorem upper (n : ℕ) : seq (n+1) ≤ tau (seq n) * (n+2) := by
  let b := tau (seq n)
  have hb : 0 < b := posTau (seqPos _)
  by_contra! e
  have sub : (Icc 1 (n+2)).image (b * ·) ⊆ (range (n+1)).image seq := by
    intro y hy
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    obtain ⟨l,u⟩ := mem_Icc.mp ht
    by_contra h
    have le := (greedy n).2 (b*t) ⟨Nat.mul_pos hb l,dvd_mul_right _ _,
      fun i hi he => h (mem_image.mpr ⟨i,mem_range.mpr (by omega),he⟩)⟩
    exact Nat.not_le_of_lt e (le.trans (Nat.mul_le_mul_left b u))
  have h := (card_le_card sub).trans card_image_le
  rw [card_image_of_injective _ (fun _ _ eq => Nat.eq_of_mul_eq_mul_left hb eq),
    Nat.card_Icc,card_range] at h
  omega

/- Each step with count b consumes one of the first m multiples until all are used. -/
private theorem force {s : Finset ℕ} {N b m : ℕ} (pos : 0 < b) (hm : 0 < m)
    (hs : ∀ i ∈ s, i < N ∧ tau (seq i) = b) (hc : m ≤ s.card) :
    ∃ i ≤ N, seq i = b*m := by
  by_contra missing
  have sub : s.image (fun i => seq (i+1)) ⊆ (Ico 1 m).image (b * ·) := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨l,e⟩ := hs i hi
    have le := (greedy i).2 (b*m) ⟨Nat.mul_pos pos hm,e.symm ▸ dvd_mul_right b m,
      fun j hj eq => missing ⟨j,by omega,eq⟩⟩
    have lt := lt_of_le_of_ne le (fun eq => missing ⟨i+1,l,eq⟩)
    have dv : b ∣ seq (i+1) := by rw [← e]; exact (greedy i).1.2.1
    obtain ⟨k,hk⟩ := dv
    refine mem_image.mpr ⟨k,mem_Ico.mpr ⟨?_,?_⟩,hk.symm⟩
    · have := seqPos (i+1)
      by_contra! h
      rw [show k=0 by omega,mul_zero] at hk
      omega
    · rw [hk] at lt
      exact Nat.lt_of_mul_lt_mul_left lt
  have h := (card_le_card sub).trans card_image_le
  rw [card_image_of_injective _ (fun _ _ eq => Nat.succ.inj (injective eq)),Nat.card_Ico] at h
  omega

private theorem many {s : Finset ℕ} {P m : ℕ} (hp : 0 < P)
    (l : P*m ≤ s.card) (bound : ∀ i ∈ s, tau (seq i) ≤ P) :
    ∃ b ∈ Icc 1 P, m ≤ (s.filter fun i => tau (seq i) = b).card := by
  apply Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
  · exact fun i hi => mem_Icc.mpr ⟨posTau (seqPos i),bound i hi⟩
  · exact ⟨1,mem_Icc.mpr ⟨le_rfl,hp⟩⟩
  · simpa [Nat.card_Icc] using l

private theorem boundTau {P C : ℕ} (hp : 0 < P) (hc : C ≤ P)
    (h : ∀ x : ℕ, 0 < x → tau x ^ 16 ≤ C*x) {x : ℕ}
    (hx : 0 < x) (ux : x ≤ P^11) : tau x ≤ P := by
  have e : tau x ^ 16 ≤ P ^ 16 := calc
    _ ≤ C*x := h _ hx
    _ ≤ P * P^11 := Nat.mul_le_mul hc ux
    _ = P^12 := by ring
    _ ≤ _ := Nat.pow_le_pow_right hp (by decide)
  exact Nat.le_of_not_gt fun g => Nat.not_le_of_lt (Nat.pow_lt_pow_left g (by decide : 16 ≠ 0)) e

private theorem firstBlock {P C : ℕ} (hp : 0 < P) (hc : C ≤ P)
    (h : ∀ x : ℕ, 0 < x → tau x ^ 16 ≤ C*x) :
    ∃ b ∈ Icc 1 P, ∀ y : ℕ, 0 < y → b ∣ y → y ≤ P^8 → ∃ i ≤ P^10, seq i = y := by
  have sm (i : ℕ) (l : i < P^10) : tau (seq i) ≤ P := by
    induction i with
    | zero => simpa [initial,tau] using (show 1 ≤ P from hp)
    | succ i ih =>
      apply boundTau hp hc h (seqPos _)
      calc
        _ ≤ tau (seq i)*(i+2) := upper i
        _ ≤ P*P^10 := Nat.mul_le_mul (ih (by omega)) (by omega)
        _ = _ := by ring
  obtain ⟨b,hb,freq⟩ := many (s:=range (P^10)) hp (m:=P^9)
    (by rw [card_range]; exact le_of_eq (by ring)) (fun i hi => sm i (mem_range.mp hi))
  have bp := (mem_Icc.mp hb).1
  refine ⟨b,hb,?_⟩
  rintro y hy ⟨m,rfl⟩ u
  have lm : 0 < m := by by_contra! e; simp [show m=0 by omega] at hy
  have um := (Nat.le_mul_of_pos_left m bp).trans (u.trans
    (Nat.pow_le_pow_right hp (show 8 ≤ 9 by decide)))
  exact force (s:=(range (P^10)).filter fun i => tau (seq i) = b) bp lm (fun i hi => ⟨mem_range.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
    (um.trans freq)

/- Each adjusted output has at most P inputs, which divide it. -/
private theorem plentiful {P C : ℕ} (hp : 0 < P) (hc : C ≤ P)
    (h : ∀ x : ℕ, 0 < x → tau x ^ 16 ≤ C*x) :
    ∃ s : Finset ℕ, P*P ≤ s.card ∧ ∀ i ∈ s, i ≤ P^10 ∧ tau (seq i) ≤ P ∧
      ∃ j : ℕ, tau (seq i) = 2^j := by
  obtain ⟨b,hb,first⟩ := firstBlock hp hc h
  obtain ⟨bp,bu⟩ := mem_Icc.mp hb
  let T := Icc 1 (P^3)
  have build (t : ℕ) (ht : t ∈ T) :
      ∃ i ≤ P^10, b*t ∣ seq i ∧ tau (seq i) ≤ P ∧ ∃ j : ℕ, tau (seq i) = 2^j := by
    obtain ⟨tl,tu⟩ := mem_Icc.mp ht
    obtain ⟨y,j,yp,dl,du,e⟩ := adjust (b*t) (Nat.mul_pos bp tl)
    have yu : y ≤ P^8 := calc
      _ ≤ (b*t)^2 := Nat.le_of_dvd (pow_pos (Nat.mul_pos bp tl) _) du
      _ ≤ (P*P^3)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul bu tu) _
      _ = _ := by ring
    obtain ⟨i,l,eq⟩ := first y yp (dvd_trans (dvd_mul_right _ _) dl) yu
    refine ⟨i,l,?_⟩
    rw [eq]
    exact ⟨dl,boundTau hp hc h yp (yu.trans (Nat.pow_le_pow_right hp (by decide))),j,e⟩
  classical
  let f := fun t => if ht : t ∈ T then (build t ht).choose else 0
  have spec (t : ℕ) (ht : t ∈ T) : f t ≤ P^10 ∧ b*t ∣ seq (f t) ∧
      tau (seq (f t)) ≤ P ∧ ∃ j : ℕ, tau (seq (f t)) = 2^j := by
    simp only [f,dite_eq_left ht]
    exact (build t ht).choose_spec
  refine ⟨T.image f,?_,?_⟩
  · by_contra! bad
    have u : (T.image f).card * P < T.card := calc
      _ < P*P*P := Nat.mul_lt_mul_of_pos_right bad hp
      _ = T.card := by simp [T,Nat.card_Icc,pow_succ]
    obtain ⟨i,hi,hu⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (fun t ht => mem_image_of_mem f ht) u
    have sub : (T.filter (fun t => f t = i)).image (b * ·) ⊆ (seq i).divisors := by
      intro x hx
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
      obtain ⟨l,rfl⟩ := mem_filter.mp ht
      exact Nat.mem_divisors.mpr ⟨(spec t l).2.1,(seqPos _).ne'⟩
    have c := card_le_card sub
    rw [card_image_of_injective _ (fun _ _ eq => Nat.eq_of_mul_eq_mul_left bp eq)] at c
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
    exact (Nat.not_le_of_lt hu) (c.trans (spec t ht).2.2.1)
  · intro i hi
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
    exact ⟨(spec t ht).1,(spec t ht).2.2⟩

private theorem occursCount {i : ℕ} : ∃ j, seq j = tau (seq i) := by
  obtain ⟨j,_,e⟩ := force (s:={i}) (N:=i+1) (posTau (seqPos i)) (m:=1)
    Nat.zero_lt_one (by simp) (by simp)
  exact ⟨j,by simpa using e⟩

private theorem coverPower {P C : ℕ} (hp : 0 < P) (hc : C ≤ P)
    (h : ∀ x : ℕ, 0 < x → tau x ^ 16 ≤ C*x) (u : ℕ) (ep : P = 2^u) :
    ∃ i, seq i = P := by
  obtain ⟨s,l,spec⟩ := plentiful hp hc h
  obtain ⟨b,hb,freq⟩ := many hp l (fun i hi => (spec i hi).2.1)
  obtain ⟨bp,bu⟩ := mem_Icc.mp hb
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (lt_of_lt_of_le hp freq)
  obtain ⟨hzs,ez⟩ := mem_filter.mp hz
  obtain ⟨j,ej⟩ := (spec z hzs).2.2
  have div : b ∣ P := by
    rw [← ez,ej,ep] at bu ⊢
    exact pow_dvd_pow _ ((pow_le_pow_iff_right₀ (by decide : (1:ℕ)<2)).mp bu)
  obtain ⟨m,em⟩ := div
  have mp : 0 < m := by
    by_contra! e
    simp [show m=0 by omega] at em
    omega
  have ml : m ≤ P := by rw [em]; exact Nat.le_mul_of_pos_left _ bp
  obtain ⟨i,_,eq⟩ := force (s:=s.filter fun i => tau (seq i) = b) (N:=P^10+1) bp mp
    (fun i hi => ⟨Nat.lt_succ_of_le (spec i (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩)
    (ml.trans freq)
  exact ⟨i,eq.trans em.symm⟩

private theorem primeForced {p : ℕ} (hp : p.Prime) (h : ∃ i, seq i = 2^(p-1)) :
    ∃ i, seq i = p := by
  obtain ⟨i,e⟩ := h
  obtain ⟨j,f⟩ := occursCount (i:=i)
  rw [e,pp Nat.prime_two,Nat.sub_add_cancel hp.pos] at f
  exact ⟨j,f⟩

private theorem largePrime (M : ℕ) : ∃ p : ℕ, M < p ∧ p.Prime ∧ ∃ i, seq i = p := by
  obtain ⟨C,h⟩ := smallConstant
  obtain ⟨p,l,hp⟩ := Nat.exists_infinite_primes (M+C+1)
  have e := binaryBound (p-1)
  have u : C ≤ 2^(p-1) := by omega
  exact ⟨p,by omega,hp,primeForced hp (coverPower (by positivity) u h _ rfl)⟩

private theorem recurring {b : ℕ} (hb : 0 < b)
    (inf : ∀ M : ℕ, ∃ i, M < seq i ∧ tau (seq i) = b)
    (m : ℕ) (hm : 0 < m) : ∃ i, seq i = b*m := by
  have manyIndices (k : ℕ) : ∃ (s : Finset ℕ) (N : ℕ), s.card = k ∧
      ∀ i ∈ s, i < N ∧ tau (seq i) = b := by
    induction k with
    | zero => exact ⟨∅,0,by simp⟩
    | succ k ih =>
      obtain ⟨s,N,c,e⟩ := ih
      obtain ⟨i,l,t⟩ := inf (∑ j ∈ s, seq j)
      have ni : i ∉ s := fun hi => (Nat.not_le_of_lt l)
        (single_le_sum (f:=seq) (fun _ _ => Nat.zero_le _) hi)
      refine ⟨insert i s,N+i+1,by rw [card_insert_of_notMem ni,c],?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact ⟨by omega,t⟩
      obtain ⟨u,v⟩ := e j hj
      exact ⟨by omega,v⟩
  obtain ⟨s,N,c,e⟩ := manyIndices m
  obtain ⟨i,_,eq⟩ := force hb hm e c.ge
  exact ⟨i,eq⟩

private theorem evens (m : ℕ) (hm : 0 < m) : ∃ i, seq i = 2*m := by
  apply recurring (by decide) _ m hm
  intro M
  obtain ⟨p,l,hp,i,e⟩ := largePrime M
  exact ⟨i,by rwa [e],by rw [e]; simpa using pp hp 1⟩

private theorem allPowers {q : ℕ} (hq : q.Prime) (s : ℕ) (hs : 0 < s) :
    ∃ i, seq i = q^s := by
  have x : 2 ≤ q^s := hq.two_le.trans (Nat.le_self_pow (by omega) q)
  obtain ⟨i,hi⟩ := evens (2^(q^s-2)) (by positivity)
  obtain ⟨j,hj⟩ := occursCount (i:=i)
  rw [hi,← pow_succ',pp Nat.prime_two] at hj
  exact ⟨j,by omega⟩

private theorem complete (t : ℕ) (ht : 0 < t) : ∃ i, seq i = t := by
  by_cases one : t = 1
  · exact ⟨0,initial.trans one.symm⟩
  obtain ⟨p,hp,m,e⟩ := Nat.exists_prime_and_dvd one
  have mp : 0 < m := by
    by_contra! h
    simp [show m=0 by omega] at e
    omega
  rw [e]
  apply recurring hp.pos _ m mp
  intro M
  obtain ⟨q,l,hq⟩ := Nat.exists_infinite_primes (M+1)
  have u := hp.two_le
  obtain ⟨i,hi⟩ := allPowers hq (p-1) (by omega)
  refine ⟨i,?_,?_⟩
  · rw [hi]
    exact lt_of_lt_of_le (show M < q from l) (Nat.le_self_pow (by omega) q)
  · rw [hi,pp hq,Nat.sub_add_cancel hp.pos]
/-- Quet, OEIS A128556, revision 13, lines 5 and 6. The sequence obeys the
least unused multiple rule and reaches every positive integer. -/
theorem result : seq 0 = 1 ∧
    (∀ n, candidate seq n (seq (n+1)) ∧ ∀ m, candidate seq n m → seq (n+1) ≤ m) ∧
    ∀ t : ℕ, 0 < t → ∃ i, seq i = t :=
  ⟨initial,greedy,complete⟩

end D5.S3.Arith.Divisors.QuetCoverage
