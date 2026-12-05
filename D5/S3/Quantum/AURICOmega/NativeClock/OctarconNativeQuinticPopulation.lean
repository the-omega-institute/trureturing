/- GID: D5/S3/Quantum/AURICOmega/NativeClock/OctarconNativeQuinticPopulation
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/NativeClock/OctarconNativeQuinticPopulation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Quantum/AURICOmega/NativeClock/OctarconNativeQuinticPopulation.native_quintic_population_iff; instance=D5/S3/Quantum/AURICOmega/NativeClock/OctarconNativeQuinticPopulation.QuinticPopulation; result=D5/S3/Quantum/AURICOmega/NativeClock/OctarconNativeQuinticPopulation.native_quintic_population_iff
   digest: Supported native rational clock populations match five retention power sums at exactly the multiples of 49545216. -/

import D5.S3.Quantum.AURICOmega.OctarconNativeQuarticPopulation

namespace D5.S3.Quantum.AURICOmega.NativeClock.OctarconNativeQuinticPopulation

open OctarconNativeClockPopulation
open OctarconNativeCubicPopulation
open OctarconNativeQuarticPopulation

private def J (x : ℚ) := x*(x-1)*(x+1)^2*(x+4)
private def G (x : ℚ) := x*(x^2-1)*(x^2-4)
private def localAtSeven : AddSubmonoid ℚ where
  carrier := {x | ∃ d : ℕ, d.Coprime 7 ∧ ∃ a : ℤ, x * d = a}
  zero_mem' := ⟨1, by decide, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨d, hd, a, ha⟩ ⟨e, he, b, hb⟩
    refine ⟨d * e, hd.mul_left he, a * e + b * d, ?_⟩
    push_cast
    linear_combination (e : ℚ) * ha + (d : ℚ) * hb

private theorem native_binary_test {x : ℚ} (hx : Native x) : J x / 32 ∈ localAtSix := by
  obtain ⟨D, A, B, hD, hA, hi⟩ := native_circle_denominator hx
  have table : ∀ x y : ZMod 32, x^2+y^2=1 → x*(x-1)*(x+1)^2*(x+4)=0 := by decide
  have h32 : (32:ℤ) ∣ A*(A-D)*(A+D)^2*(A+4*D) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 32).mp
    push_cast
    have hu := (ZMod.isUnit_iff_coprime D 32).mpr (hD.of_dvd_right (by decide))
    obtain ⟨u,hu⟩ := hu
    let X : ZMod 32 := (A:ZMod 32)*↑u⁻¹
    let Y : ZMod 32 := (B:ZMod 32)*↑u⁻¹
    have ax : X*(D:ZMod 32)=(A:ZMod 32) := by simp [X,← hu,mul_assoc]
    have by' : Y*(D:ZMod 32)=(B:ZMod 32) := by simp [Y,← hu,mul_assoc]
    have circle : (A:ZMod 32)^2+(B:ZMod 32)^2=(D:ZMod 32)^2 := by
      exact_mod_cast congrArg (fun z : ℤ => (z:ZMod 32)) hi
    have norm : X^2+Y^2=1 := by
      change ((A:ZMod 32)*↑u⁻¹)^2+((B:ZMod 32)*↑u⁻¹)^2=1
      rw [mul_pow,mul_pow,← add_mul,circle,← mul_pow,← hu]
      simp
    have v := table X Y norm
    rw [← ax]
    linear_combination (D:ZMod 32)^5*v
  obtain ⟨k,hk⟩ := h32
  have hh : (A:ℚ)*(A-D)*(A+D)^2*(A+4*D)=32*k := by exact_mod_cast hk
  refine ⟨D^5,(hD.symm.pow_right 5).symm,k,?_⟩
  rw [← hA] at hh
  dsimp [J]
  push_cast
  linear_combination hh/32

private theorem native_seven_test {x : ℚ} (hx : Native x) : G x / 7 ∈ localAtSeven := by
  obtain ⟨p,q,hq,_,hc,rfl⟩ := hx
  let D := q^2+p^2
  let A : ℤ := (q:ℤ)^2-(p:ℤ)^2
  have hz : ∀ p q : ZMod 7, q^2+p^2=0 → p=0 ∧ q=0 := by decide
  have hD : D.Coprime 7 := by
    apply Nat.Coprime.symm
    apply (show Nat.Prime 7 by decide).coprime_iff_not_dvd.mpr
    intro hd
    have he : (D : ZMod 7)=0 := (ZMod.natCast_eq_zero_iff D 7).mpr hd
    simp only [D,Nat.cast_add,Nat.cast_pow] at he
    obtain ⟨hp,hq'⟩ := hz _ _ he
    have h1 := (ZMod.natCast_eq_zero_iff p 7).mp hp
    have h2 := (ZMod.natCast_eq_zero_iff q 7).mp hq'
    have := Nat.dvd_gcd h1 h2
    rw [hc.gcd_eq_one] at this
    omega
  have test : ∀ p q : ZMod 7, let a := q^2-p^2; let d := q^2+p^2
      a*(a^2-d^2)*(a^2-4*d^2)=0 := by decide
  have h7 : (7:ℤ) ∣ A*(A^2-(D:ℤ)^2)*(A^2-4*(D:ℤ)^2) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat]
    have aa : (A:ZMod 7)=(q:ZMod 7)^2-(p:ZMod 7)^2 := by simp [A]
    have dd : (D:ZMod 7)=(q:ZMod 7)^2+(p:ZMod 7)^2 := by simp [D]
    rw [aa,dd]
    exact test p q
  obtain ⟨k,hk⟩ := h7
  have hh : (A:ℚ)*(A^2-(D:ℚ)^2)*(A^2-4*(D:ℚ)^2)=7*(k:ℚ) := by exact_mod_cast hk
  have ha : clock p q * (D:ℚ)=(A:ℚ) := by
    simp only [clock,D,A,Nat.cast_add,Nat.cast_pow,Int.cast_sub,Int.cast_pow,Int.cast_natCast]
    have h0 : (q:ℚ)^2+(p:ℚ)^2≠0 := by positivity
    field_simp
  refine ⟨D^5,(hD.symm.pow_right 5).symm,k,?_⟩
  rw [← ha] at hh
  dsimp [G]
  push_cast
  linear_combination hh/7

private def momentSum (l : List ℚ) (k : ℕ) := (l.map (fun x => x^k)).sum

/-- The first five raw moments of a native list force divisibility by 49545216. -/
theorem native_quintic_count {N : ℕ} {xs : List ℚ} (h : ∀ x ∈ xs, Native x)
    (h1 : xs.sum=(N:ℚ)/2) (h2 : (xs.map (fun x => x ^ 2)).sum=55*(N:ℚ)/192)
    (h3 : (xs.map (fun x => x ^ 3)).sum=23*(N:ℚ)/128) (h4 : (xs.map (fun x => x ^ 4)).sum=2449*(N:ℚ)/20480)
    (h5 : (xs.map (fun x => x ^ 5)).sum=2035*(N:ℚ)/24576) : 49545216 ∣ N := by
  have H2 := localAtSix.list_sum_mem (l := xs.map (fun x => J x / 32)) (by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact native_binary_test (h x hx))
  have H7 := localAtSeven.list_sum_mem (l := xs.map (fun x => G x / 7)) (by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact native_seven_test (h x hx))
  have val2 (ys : List ℚ) : (ys.map (fun x => J x/32)).sum=
      (momentSum ys 5+5*momentSum ys 4+3*momentSum ys 3-5*momentSum ys 2-4*ys.sum)/32 := by
    induction ys with
    | nil => simp [momentSum]
    | cons a ys ih => simp only [momentSum,List.map_cons,List.sum_cons] at ih ⊢; rw [ih]; unfold J; ring
  have val7 (ys : List ℚ) : (ys.map (fun x => G x/7)).sum=
      (momentSum ys 5-5*momentSum ys 3+4*ys.sum)/7 := by
    induction ys with
    | nil => simp [momentSum]
    | cons a ys ih => simp only [momentSum,List.map_cons,List.sum_cons] at ih ⊢; rw [ih]; unfold G; ring
  obtain ⟨d,hd,a,ha⟩ := H2
  rw [val2] at ha
  simp only [momentSum, h1, h2, h3, h4, h5] at ha
  have hd2 := hd.of_dvd_right (show 2 ∣ 384 by decide)
  have hq : (262144:ℚ)*(-a:ℤ)=18125*(d:ℚ)*N := by push_cast; linarith
  have hi : (262144:ℤ)*(-a)=18125*(d:ℤ)*N := by exact_mod_cast hq
  have dv : (262144:ℕ) ∣ (18125*d)*N := by
    apply Int.natCast_dvd_natCast.mp
    push_cast
    exact ⟨-a,hi.symm⟩
  have b : 262144 ∣ N := ((show Nat.Coprime 262144 18125 by decide).mul_right (hd2.pow_right 18).symm).dvd_of_dvd_mul_left dv
  obtain ⟨e,he,t,ht⟩ := H7
  rw [val7] at ht
  simp only [momentSum, h1, h3, h5] at ht
  have hq' : (7:ℚ)*(24576*t)=29107*(e:ℚ)*N := by linarith
  have hi' : (7:ℤ)*(24576*t)=29107*(e:ℤ)*N := by exact_mod_cast hq'
  have dv' : (7:ℕ) ∣ (29107*e)*N := by
    apply Int.natCast_dvd_natCast.mp
    push_cast
    exact ⟨24576*t,hi'.symm⟩
  have c : 7 ∣ N := ((show Nat.Coprime 7 29107 by decide).mul_right he.symm).dvd_of_dvd_mul_left dv'
  have v := native_quartic_count h h2 h4
  omega


/-- A supported list of native clocks with the first five prescribed raw power sums. -/
def QuinticPopulation (N : ℕ) : Prop :=
  ∃ xs : List ℚ, xs.length=N ∧ (∀ x ∈ xs, Native x ∧ (8*x-4)^2<7) ∧
    xs.sum=(N:ℚ)/2 ∧ (xs.map (fun x => x^2)).sum=55*(N:ℚ)/192 ∧
    (xs.map (fun x => x^3)).sum=23*(N:ℚ)/128 ∧
    (xs.map (fun x => x^4)).sum=2449*(N:ℚ)/20480 ∧
    (xs.map (fun x => x^5)).sum=2035*(N:ℚ)/24576

private def quinticFrame : List ℚ :=
  List.replicate 9371812 (clock 27 34) ++
  List.replicate 1328204 (clock 7 9) ++
  List.replicate 76754 (clock 37 49) ++
  List.replicate 1307867 (clock 11 16) ++
  List.replicate 1463656 (clock 2 3) ++
  List.replicate 6532392 (clock 15 23) ++
  List.replicate 6394006 (clock 31 53) ++
  List.replicate 1669713 (clock 4 7) ++
  List.replicate 3775853 (clock 21 38) ++
  List.replicate 2402956 (clock 1 2) ++
  List.replicate 5422842 (clock 3 7) ++
  List.replicate 4948239 (clock 2 5) ++
  List.replicate 4850922 (clock 1 3)

private theorem quintic_frame49545216 : QuinticPopulation 49545216 := by
  refine ⟨quinticFrame,by simp only [quinticFrame,List.length_append,List.length_replicate],?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    simp only [quinticFrame,List.mem_append,List.mem_replicate] at hx
    norm_num at hx
    rcases hx with ((((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h) <;> subst x
    all_goals
      refine ⟨⟨_, _, ?_, ?_, ?_, rfl⟩, ?_⟩ <;> norm_num [clock]
  all_goals
    simp only [quinticFrame,List.map_append,List.map_replicate,List.sum_append,List.sum_replicate,nsmul_eq_mul]
    norm_num [clock]

private theorem quintic_add {a b : ℕ} (ha : QuinticPopulation a) (hb : QuinticPopulation b) :
    QuinticPopulation (a+b) := by
  obtain ⟨xs,hx,hxs,hx1,hx2,hx3,hx4,hx5⟩ := ha
  obtain ⟨ys,hy,hys,hy1,hy2,hy3,hy4,hy5⟩ := hb
  refine ⟨xs++ys, by simp [hx,hy], ?_, ?_, ?_,?_,?_,?_⟩
  · intro x h
    exact (List.mem_append.mp h).elim (hxs x) (hys x)
  · simp only [List.sum_append,hx1,hy1,Nat.cast_add]; ring
  · simp only [List.map_append,List.sum_append,hx2,hy2,Nat.cast_add]; ring
  · simp only [List.map_append,List.sum_append,hx3,hy3,Nat.cast_add]; ring
  · simp only [List.map_append,List.sum_append,hx4,hy4,Nat.cast_add]; ring
  · simp only [List.map_append,List.sum_append,hx5,hy5,Nat.cast_add]; ring

/-- The supported quintic population sizes are exactly the multiples of 49545216. -/
theorem native_quintic_population_iff (N : ℕ) : QuinticPopulation N ↔ 49545216 ∣ N := by
  constructor
  · rintro ⟨xs,_,h,h1,h2,h3,h4,h5⟩
    exact native_quintic_count (fun x hx => (h x hx).1) h1 h2 h3 h4 h5
  · rintro ⟨k,rfl⟩
    induction k with
    | zero => exact ⟨[],by simp,by simp,by simp,by simp,by simp,by simp,by simp⟩
    | succ k ih => simpa only [Nat.mul_succ] using quintic_add ih quintic_frame49545216


end D5.S3.Quantum.AURICOmega.NativeClock.OctarconNativeQuinticPopulation
