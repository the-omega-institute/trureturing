/- GID: D5/S3/Quantum/AURICOmega/OctarconNativeCubicPopulation
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/OctarconNativeCubicPopulation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Quantum/AURICOmega/OctarconNativeCubicPopulation.native_cubic_population_iff; instance=D5/S3/Quantum/AURICOmega/OctarconNativeCubicPopulation.CubicPopulation; result=D5/S3/Quantum/AURICOmega/OctarconNativeCubicPopulation.native_cubic_population_iff
   digest: Supported native rational clock populations match 3 retention power sums at exactly the multiples of 1536. -/

import D5.S3.Quantum.AURICOmega.OctarconNativeClockPopulation

namespace D5.S3.Quantum.AURICOmega.OctarconNativeCubicPopulation

open OctarconNativeClockPopulation

/-- Rationals with an integer numerator over a denominator coprime to two and three. -/
def localAtSix : AddSubmonoid ℚ where
  carrier := {x | ∃ d : ℕ, d.Coprime 384 ∧ ∃ a : ℤ, x * d = a}
  zero_mem' := ⟨1, by decide, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨d, hd, a, ha⟩ ⟨e, he, b, hb⟩
    refine ⟨d * e, hd.mul_left he, a * e + b * d, ?_⟩
    push_cast
    linear_combination (e : ℚ) * ha + (d : ℚ) * hb

/-- A native clock is one leg of an integral circle triple after scaling by a
common denominator coprime to two and three. -/
theorem native_circle_denominator {x : ℚ} (hx : Native x) :
    ∃ (d : ℕ) (a b : ℤ), d.Coprime 384 ∧ x * d = a ∧ a^2 + b^2 = (d : ℤ)^2 := by
  obtain ⟨p, q, hq, _, hpq, rfl⟩ := hx
  let d := q^2 + p^2
  let a : ℤ := (q : ℤ)^2 - (p : ℤ)^2
  let b : ℤ := 2 * p * q
  have hdq : (q : ℚ)^2 + (p : ℚ)^2 ≠ 0 := by positivity
  have ha : clock p q * (d : ℚ) = (a : ℚ) := by
    simp only [clock, d, a, Nat.cast_add, Nat.cast_pow, Int.cast_sub, Int.cast_pow,
      Int.cast_natCast]
    field_simp
  have hab : a^2 + b^2 = (d : ℤ)^2 := by
    dsimp [a, b, d]
    ring
  have primitive (m : ℕ) (hm : m ≠ 1) : ¬ (m ∣ p ∧ m ∣ q) := by
    rintro ⟨hp, hq⟩
    exact hm (Nat.dvd_one.mp (hpq.gcd_eq_one ▸ Nat.dvd_gcd hp hq))
  have sq3 (z : ℕ) : z^2 % 3 = if z % 3 = 0 then 0 else 1 := by
    rw [Nat.pow_mod]
    rcases (show z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 by omega) with h | h | h <;>
      norm_num [h]
  have sq4 (z : ℕ) : z^2 % 4 = if z % 2 = 0 then 0 else 1 := by
    rw [Nat.pow_mod]
    rcases (show z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 by omega)
      with h | h | h | h <;> split <;> norm_num [h] <;> omega
  have h3 : d % 3 ≠ 0 := by
    have hprim := primitive 3 (by decide)
    dsimp [d]
    rw [Nat.add_mod, sq3, sq3]
    split <;> split <;> norm_num at *; omega
  have h4 : d % 4 = 1 ∨ d % 4 = 2 := by
    have hprim := primitive 2 (by decide)
    dsimp [d]
    rw [Nat.add_mod, sq4, sq4]
    split <;> split <;> norm_num at *; omega
  have coprime (n : ℕ) (hodd : n % 2 = 1) (hthree : n % 3 ≠ 0) : n.Coprime 384 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm.pow_right 7 |>.mul_right
      (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  rcases h4 with hodd | heven
  · exact ⟨d, a, b, coprime d (by omega) h3, ha, hab⟩
  · have hd : d = 2 * (d / 2) := by omega
    have hdInt : (d : ℤ) = 2 * ((d / 2 : ℕ) : ℤ) := by exact_mod_cast hd
    have hsum : (d : ℤ) = (q : ℤ)^2 + (p : ℤ)^2 := by simp [d]
    have haInt : a = 2 * (a / 2) := by unfold a; omega
    have hbInt : b = 2 * ((p : ℤ) * q) := by dsimp [b]; ring
    have hdRat : (d : ℚ) = 2 * ((d / 2 : ℕ) : ℚ) := by exact_mod_cast hd
    have haRat : (a : ℚ) = 2 * ((a / 2 : ℤ) : ℚ) := by exact_mod_cast haInt
    refine ⟨d / 2, a / 2, (p : ℤ) * q, coprime _ (by omega) (by omega), ?_, ?_⟩
    · rw [hdRat, haRat] at ha
      linarith
    · rw [haInt, hbInt, hdInt] at hab
      nlinarith

private theorem cubic_local {x : ℚ} (hx : Native x) : ((x^3-x)/12) ∈ localAtSix := by
  obtain ⟨D, A, B, hD, hA, hi⟩ := native_circle_denominator hx
  let W := A^3-A*(D:ℤ)^2
  have z8 : ∀ d a b : ZMod 8, IsUnit d → a^2+b^2=d^2 → 2*(a^3-a*d^2)=0 := by decide
  have z3 : ∀ d a : ZMod 3, IsUnit d → a^3-a*d^2=0 := by decide
  have h8 : 8 ∣ (2*W : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
    simp only [W,Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat]
    apply z8 (D:ZMod 8) (A:ZMod 8) (B:ZMod 8)
    · exact (ZMod.isUnit_iff_coprime D 8).mpr (hD.of_dvd_right (by decide))
    · exact_mod_cast congrArg (fun z : ℤ => (z:ZMod 8)) hi
  have h3 : 3 ∣ W := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    simp only [W,Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_natCast]
    apply z3
    exact (ZMod.isUnit_iff_coprime D 3).mpr (hD.of_dvd_right (by decide))
  have h12 : 12 ∣ W := by omega
  obtain ⟨k,hk⟩ := h12
  have hh : (A:ℚ)^3-(A:ℚ)*(D:ℚ)^2=12*(k:ℚ) := by exact_mod_cast hk
  refine ⟨D^3, (hD.symm.pow_right 3).symm, k, ?_⟩
  push_cast
  rw [← hA] at hh
  linear_combination hh/12

/-- The two indicated raw moments force divisibility by 1536. -/
theorem native_cubic_count {N : ℕ} {xs : List ℚ} (h : ∀ x ∈ xs, Native x)
    (h1 : xs.sum=(N:ℚ)/2) (h3 : (xs.map (fun x => x^3)).sum=23*(N:ℚ)/128) :
    1536 ∣ N := by
  let f : ℚ → ℚ := fun x => (x^3-x)/12
  have H := localAtSix.list_sum_mem (l := xs.map f) (by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact cubic_local (h x hx))
  have value (ys : List ℚ) : (ys.map f).sum=((ys.map (fun x => x^3)).sum-ys.sum)/12 := by
    induction ys with
    | nil => simp
    | cons a ys ih => simp only [List.map_cons,List.sum_cons,ih,f]; ring
  obtain ⟨d, hd, a, ha⟩ := H
  rw [value,h1,h3] at ha
  have hd2 := hd.of_dvd_right (show 2 ∣ 384 by decide)
  have hd3 := hd.of_dvd_right (show 3 ∣ 384 by decide)
  have hd' : d.Coprime 1536 := (hd2.pow_right 9).mul_right hd3
  have hh : (1536:ℚ)*(-a:ℤ) = 41*(d:ℚ)*N := by push_cast; linarith
  have hi : (1536:ℤ)*(-a) = 41*(d:ℤ)*N := by exact_mod_cast hh
  have dv : (1536:ℕ) ∣ (41*d)*N := by
    apply Int.natCast_dvd_natCast.mp
    push_cast
    exact ⟨-a, hi.symm⟩
  exact ((show Nat.Coprime 1536 41 by decide).mul_right hd'.symm).dvd_of_dvd_mul_left dv

/-- A supported list of native clocks with the first 3 prescribed raw power sums. -/
def CubicPopulation (N : ℕ) : Prop :=
  ∃ xs : List ℚ, xs.length=N ∧ (∀ x ∈ xs, Native x ∧ (8*x-4)^2<7) ∧
    xs.sum=(N:ℚ)/2 ∧ (xs.map (fun x => x^2)).sum=55*(N:ℚ)/192 ∧
    (xs.map (fun x => x^3)).sum=23*(N:ℚ)/128

private def cubicFrame : List ℚ :=
  List.replicate 194 (clock 29 37) ++
  List.replicate 180 (clock 7 9) ++
  List.replicate 195 (clock 2 3) ++
  List.replicate 94 (clock 7 11) ++
  List.replicate 96 (clock 3 5) ++
  List.replicate 39 (clock 4 7) ++
  List.replicate 81 (clock 23 41) ++
  List.replicate 141 (clock 1 2) ++
  List.replicate 97 (clock 9 19) ++
  List.replicate 132 (clock 19 43) ++
  List.replicate 120 (clock 12 31) ++
  List.replicate 73 (clock 5 14) ++
  List.replicate 94 (clock 1 3)

private theorem cubic_frame1536 : CubicPopulation 1536 := by
  refine ⟨cubicFrame,by simp only [cubicFrame,List.length_append,List.length_replicate],?_,?_,?_,?_⟩
  · intro x hx
    simp only [cubicFrame,List.mem_append,List.mem_replicate] at hx
    norm_num at hx
    rcases hx with ((((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h) <;> subst x
    all_goals
      refine ⟨⟨_, _, ?_, ?_, ?_, rfl⟩, ?_⟩ <;> norm_num [clock]
  all_goals
    simp only [cubicFrame,List.map_append,List.map_replicate,List.sum_append,List.sum_replicate,nsmul_eq_mul]
    norm_num [clock]

private theorem cubic_add {a b : ℕ} (ha : CubicPopulation a) (hb : CubicPopulation b) :
    CubicPopulation (a+b) := by
  obtain ⟨xs,hx,hxs,hx1,hx2,hx3⟩ := ha
  obtain ⟨ys,hy,hys,hy1,hy2,hy3⟩ := hb
  refine ⟨xs++ys, by simp [hx,hy], ?_, ?_, ?_,?_⟩
  · intro x h
    exact (List.mem_append.mp h).elim (hxs x) (hys x)
  · simp only [List.sum_append,hx1,hy1,Nat.cast_add]; ring
  · simp only [List.map_append,List.sum_append,hx2,hy2,Nat.cast_add]; ring
  · simp only [List.map_append,List.sum_append,hx3,hy3,Nat.cast_add]; ring

/-- The supported cubic population sizes are exactly the multiples of 1536. -/
theorem native_cubic_population_iff (N : ℕ) : CubicPopulation N ↔ 1536 ∣ N := by
  constructor
  · rintro ⟨xs,_,h,h1,_,h3⟩
    exact native_cubic_count (fun x hx => (h x hx).1) h1 h3
  · rintro ⟨k,rfl⟩
    induction k with
    | zero => exact ⟨[],by simp,by simp,by simp,by simp,by simp⟩
    | succ k ih => simpa only [Nat.mul_succ] using cubic_add ih cubic_frame1536

end D5.S3.Quantum.AURICOmega.OctarconNativeCubicPopulation
