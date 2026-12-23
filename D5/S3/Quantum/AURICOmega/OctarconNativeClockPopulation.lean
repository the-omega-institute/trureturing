/- GID: D5/S3/Quantum/AURICOmega/OctarconNativeClockPopulation
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/OctarconNativeClockPopulation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Quantum/AURICOmega/OctarconNativeClockPopulation.native_clock_population_iff; instance=D5/S3/Quantum/AURICOmega/OctarconNativeClockPopulation.Population; result=D5/S3/Quantum/AURICOmega/OctarconNativeClockPopulation.native_clock_population_iff
   digest: A native rational clock population matches two retention power sums exactly when its size is divisible by 384. -/

import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace D5.S3.Quantum.AURICOmega.OctarconNativeClockPopulation

/-- Speed of the native circle clock with aperture `p / q`. -/
def clock (p q : ℕ) : ℚ := ((q : ℚ)^2 - (p : ℚ)^2) / ((q : ℚ)^2 + (p : ℚ)^2)

private def LocalAtSix (x : ℚ) : Prop :=
  ∃ d : ℕ, d.Coprime 384 ∧ ∃ a : ℤ, x * d = a

private theorem coprime384 (d : ℕ) (h2 : d % 2 = 1) (h3 : d % 3 ≠ 0) : d.Coprime 384 := by
  have p2 : (2 : ℕ).Coprime d := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have p3 : (3 : ℕ).Coprime d := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
  change d.Coprime (2^7*3)
  exact (p2.symm.pow_right 7).mul_right p3.symm

private theorem local_add {x y : ℚ} (hx : LocalAtSix x) (hy : LocalAtSix y) :
    LocalAtSix (x+y) := by
  obtain ⟨d, hd, a, ha⟩ := hx
  obtain ⟨e, he, b, hb⟩ := hy
  refine ⟨d*e, hd.mul_left he, a*e+b*d, ?_⟩
  push_cast
  linear_combination (e : ℚ)*ha + (d : ℚ)*hb

private theorem local_half_diff {x : ℚ} (hx : LocalAtSix x) :
    LocalAtSix ((x^2-x)/2) := by
  obtain ⟨d, hd, a, ha⟩ := hx
  have h2 : d % 2 = 1 := by
    have h := hd.gcd_eq_one
    have hh : ¬ 2 ∣ d := by
      intro hh
      have := Nat.dvd_gcd hh (show 2 ∣ 384 by decide)
      omega
    omega
  have heven : (a^2-a*(d:ℤ)) % 2 = 0 := by
    have hi : (d:ℤ) % 2 = 1 := by exact_mod_cast h2
    rw [Int.sub_emod, pow_two, Int.mul_emod a a, Int.mul_emod a (d:ℤ), hi]
    have hb := Int.emod_nonneg a (by decide : (2:ℤ) ≠ 0)
    have hc := Int.emod_lt_of_pos a (by decide : (0:ℤ) < 2)
    rcases (show a%2 = 0 ∨ a%2 = 1 by omega) with h|h <;> norm_num [h]
  obtain ⟨k,hk⟩ := Int.dvd_of_emod_eq_zero heven
  refine ⟨d*d, hd.mul_left hd, k, ?_⟩
  have hq : (a:ℚ)^2-(a:ℚ)*(d:ℚ) = 2*(k:ℚ) := by exact_mod_cast hk
  push_cast
  linear_combination ((x*(d:ℚ) + (a:ℚ) - (d:ℚ))/2)*ha + hq/2

private theorem local_list (xs : List ℚ) (h : ∀ x ∈ xs, LocalAtSix x) :
    LocalAtSix xs.sum := by
  induction xs with
  | nil => exact ⟨1, by decide, 0, by simp⟩
  | cons x xs ih => exact local_add (h x (by simp)) (ih (by intro z hz; exact h z (by simp [hz])))

private theorem moment_count {N : ℕ} {xs : List ℚ} (h : ∀ x ∈ xs, LocalAtSix x)
    (h1 : xs.sum = (N:ℚ)/2) (h2 : (xs.map (fun x => x^2)).sum = 55*(N:ℚ)/192) :
    384 ∣ N := by
  let f : ℚ → ℚ := fun x => (x^2-x)/2
  have H := local_list (xs.map f) (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact local_half_diff (h x hx))
  have val (ys : List ℚ) : (ys.map f).sum = ((ys.map (fun x => x^2)).sum - ys.sum)/2 := by
    induction ys with
    | nil => simp
    | cons a ys ih => simp only [List.map_cons, List.sum_cons, ih, f]; ring
  obtain ⟨d,hd,a,ha⟩ := H
  rw [val,h1,h2] at ha
  have hh : (384:ℚ)*(-a:ℤ) = 41*(d:ℚ)*N := by push_cast; linarith
  have hi : (384:ℤ)*(-a) = 41*(d:ℤ)*N := by exact_mod_cast hh
  have dv : (384:ℕ) ∣ (41*d)*N := by
    apply Int.natCast_dvd_natCast.mp
    push_cast
    exact ⟨-a, hi.symm⟩
  exact ((show Nat.Coprime 384 41 by decide).mul_right hd.symm).dvd_of_dvd_mul_left dv

private theorem clock_local (p q : ℕ) (hq : 0 < q) (hc : p.Coprime q) :
    LocalAtSix (clock p q) := by
  let D := q^2+p^2
  have hg := hc.gcd_eq_one
  have hprim2 : ¬ (2 ∣ p ∧ 2 ∣ q) := by
    rintro ⟨h,k⟩
    have := Nat.dvd_gcd h k
    omega
  have hprim3 : ¬ (3 ∣ p ∧ 3 ∣ q) := by
    rintro ⟨h,k⟩
    have := Nat.dvd_gcd h k
    omega
  have sq3 (a : ℕ) : a^2 % 3 = if a%3 = 0 then 0 else 1 := by
    rw [Nat.pow_mod]
    rcases (show a%3=0 ∨ a%3=1 ∨ a%3=2 by omega) with h|h|h <;> norm_num [h]
  have sq4 (a : ℕ) : a^2 % 4 = if a%2 = 0 then 0 else 1 := by
    rw [Nat.pow_mod]
    rcases (show a%4=0 ∨ a%4=1 ∨ a%4=2 ∨ a%4=3 by omega) with h|h|h|h <;>
      split <;> norm_num [h] <;> omega
  have h3 : D % 3 ≠ 0 := by
    dsimp [D]
    rw [Nat.add_mod, sq3, sq3]
    split <;> split <;> norm_num at *; omega
  have h4 : D%4 = 1 ∨ D%4 = 2 := by
    dsimp [D]
    rw [Nat.add_mod, sq4, sq4]
    split <;> split <;> norm_num at *; omega
  have hpos : 0<D := by dsimp [D]; positivity
  have hdq : (D:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt hpos)
  have hclock : clock p q * (D:ℚ) = ((q:ℚ)^2-(p:ℚ)^2) := by
    unfold clock
    simp only [D,Nat.cast_add,Nat.cast_pow] at hdq ⊢
    field_simp
  by_cases h : D%2=1
  · exact ⟨D, coprime384 D h h3, (q:ℤ)^2-(p:ℤ)^2, by exact_mod_cast hclock⟩
  · have hD : D = 2*(D/2) := by omega
    have hn : (q:ℤ)^2-(p:ℤ)^2 = 2*(((q:ℤ)^2-(p:ℤ)^2)/2) := by
      have ht : ((D:ℤ)) = (q:ℤ)^2+(p:ℤ)^2 := by simp [D]
      have h' : (D:ℤ) = 2*((D/2:ℕ):ℤ) := by exact_mod_cast hD
      omega
    refine ⟨D/2,coprime384 _ (by omega) (by omega),((q:ℤ)^2-(p:ℤ)^2)/2,?_⟩
    have h' : (D:ℚ)=2*((D/2:ℕ):ℚ) := by exact_mod_cast hD
    have hn' : (q:ℚ)^2-(p:ℚ)^2 = 2*((((q:ℤ)^2-(p:ℤ)^2)/2:ℤ):ℚ) := by exact_mod_cast hn
    rw [h'] at hclock
    linarith

/-- A native clock is read directly from a reduced nonnegative rational aperture. -/
def Native (x : ℚ) : Prop :=
  ∃ p q : ℕ, 0 < q ∧ p ≤ q ∧ p.Coprime q ∧ x = clock p q

/-- A list of native clock speeds in the closed support interval with the prescribed raw power sums. -/
def Population (N : ℕ) : Prop :=
  ∃ xs : List ℚ, xs.length = N ∧ (∀ x ∈ xs, Native x ∧ (8*x-4)^2 ≤ 7) ∧
    xs.sum = (N:ℚ)/2 ∧ (xs.map (fun x => x^2)).sum = 55*(N:ℚ)/192

private def baseFrame : List ℚ :=
  List.replicate 61 (clock 7 9) ++ List.replicate 85 (clock 3 4) ++
  List.replicate 108 (clock 1 2) ++ List.replicate 85 (clock 11 23) ++
  List.replicate 45 (clock 6 17)

private theorem frame384 : Population 384 := by
  refine ⟨baseFrame, by simp only [baseFrame,List.length_append,List.length_replicate], ?_, ?_, ?_⟩
  · intro x hx
    simp only [baseFrame,List.mem_append,List.mem_replicate] at hx
    norm_num at hx
    rcases hx with ((((h|h)|h)|h)|h) <;> subst x
    all_goals apply And.intro
    all_goals first
      | exact (show Native (clock 7 9) from ⟨7,9,by decide,by decide,by decide,rfl⟩)
      | exact (show Native (clock 3 4) from ⟨3,4,by decide,by decide,by decide,rfl⟩)
      | exact (show Native (clock 1 2) from ⟨1,2,by decide,by decide,by decide,rfl⟩)
      | exact (show Native (clock 11 23) from ⟨11,23,by decide,by decide,by decide,rfl⟩)
      | exact (show Native (clock 6 17) from ⟨6,17,by decide,by decide,by decide,rfl⟩)
      | norm_num [clock]
  · simp only [baseFrame,List.sum_append,List.sum_replicate,nsmul_eq_mul]
    norm_num [clock]
  · simp only [baseFrame,List.map_append,List.map_replicate,List.sum_append,List.sum_replicate,nsmul_eq_mul]
    norm_num [clock]

private theorem population_add {a b : ℕ} (ha : Population a) (hb : Population b) :
    Population (a+b) := by
  obtain ⟨xs,hx,hxs,hx1,hx2⟩ := ha
  obtain ⟨ys,hy,hys,hy1,hy2⟩ := hb
  refine ⟨xs++ys, by simp [hx,hy], ?_, ?_, ?_⟩
  · intro x h
    exact (List.mem_append.mp h).elim (hxs x) (hys x)
  · simp only [List.sum_append, hx1, hy1, Nat.cast_add]; ring
  · simp only [List.map_append, List.sum_append, hx2, hy2, Nat.cast_add]; ring

/-- A supported native clock population matches both power sums exactly at multiples of 384. -/
theorem native_clock_population_iff (N : ℕ) : Population N ↔ 384 ∣ N := by
  constructor
  · rintro ⟨xs,_,h,h1,h2⟩
    apply moment_count (xs:=xs) _ h1 h2
    intro x hx
    obtain ⟨p,q,hq,hpq,hcop,rfl⟩ := (h x hx).1
    exact clock_local p q hq hcop
  · rintro ⟨k,rfl⟩
    induction k with
    | zero => exact ⟨[],by simp,by simp,by simp,by simp⟩
    | succ k ih => simpa only [Nat.mul_succ] using population_add ih frame384

end D5.S3.Quantum.AURICOmega.OctarconNativeClockPopulation
