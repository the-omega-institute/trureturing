/- GID: D5/S3/Quantum/AURICOmega/OctarconNativeQuarticPopulation
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/OctarconNativeQuarticPopulation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Quantum/AURICOmega/OctarconNativeQuarticPopulation.native_quartic_population_iff; instance=D5/S3/Quantum/AURICOmega/OctarconNativeQuarticPopulation.QuarticPopulation; result=D5/S3/Quantum/AURICOmega/OctarconNativeQuarticPopulation.native_quartic_population_iff
   digest: Supported native rational clock populations match 4 retention power sums at exactly the multiples of 1769472. -/

import D5.S3.Quantum.AURICOmega.OctarconNativeCubicPopulation

namespace D5.S3.Quantum.AURICOmega.OctarconNativeQuarticPopulation

open OctarconNativeClockPopulation
open OctarconNativeCubicPopulation

private theorem quartic_local {x : ℚ} (hx : Native x) : ((x^4-x^2)/144) ∈ localAtSix := by
  obtain ⟨D, A, B, hD, hA, hi⟩ := native_circle_denominator hx
  have za : ∀ d a b : ZMod 8, IsUnit d → a^2+b^2=d^2 → 2*(a*b)=0 := by decide
  have zb : ∀ d a b : ZMod 3, IsUnit d → a^2+b^2=d^2 → a*b=0 := by decide
  have h8 : 8 ∣ (2*(A*B) : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
    push_cast
    apply za (D:ZMod 8) (A:ZMod 8) (B:ZMod 8)
    · exact (ZMod.isUnit_iff_coprime D 8).mpr (hD.of_dvd_right (by decide))
    · exact_mod_cast congrArg (fun z : ℤ => (z:ZMod 8)) hi
  have h3 : 3 ∣ (A*B) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    push_cast
    apply zb (D:ZMod 3) (A:ZMod 3) (B:ZMod 3)
    · exact (ZMod.isUnit_iff_coprime D 3).mpr (hD.of_dvd_right (by decide))
    · exact_mod_cast congrArg (fun z : ℤ => (z:ZMod 3)) hi
  have h12 : 12 ∣ A*B := by omega
  obtain ⟨k,hk⟩ := h12
  have hq : (A:ℚ)*(B:ℚ)=12*(k:ℚ) := by exact_mod_cast hk
  refine ⟨D^4,(hD.symm.pow_right 4).symm,-k^2,?_⟩
  push_cast
  have hiRat : (A : ℚ)^2 + (B : ℚ)^2 = (D : ℚ)^2 := by exact_mod_cast hi
  have hA2 : x^2 * (D : ℚ)^2 = (A : ℚ)^2 := by rw [← hA]; ring
  linear_combination
    (x^2 * (D : ℚ)^2 + (A : ℚ)^2 - (D : ℚ)^2) / 144 * hA2 +
    (A : ℚ)^2 / 144 * hiRat - ((A : ℚ) * B + 12 * k) / 144 * hq

/-- The two indicated raw moments force divisibility by 1769472. -/
theorem native_quartic_count {N : ℕ} {xs : List ℚ} (h : ∀ x ∈ xs, Native x)
    (h2 : (xs.map (fun x => x^2)).sum=55*(N:ℚ)/192) (h4 : (xs.map (fun x => x^4)).sum=2449*(N:ℚ)/20480) :
    1769472 ∣ N := by
  let f : ℚ → ℚ := fun x => (x^4-x^2)/144
  have H := localAtSix.list_sum_mem (l := xs.map f) (by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact quartic_local (h x hx))
  have value (ys : List ℚ) : (ys.map f).sum=((ys.map (fun x => x^4)).sum-(ys.map (fun x => x^2)).sum)/144 := by
    induction ys with
    | nil => simp
    | cons a ys ih => simp only [List.map_cons,List.sum_cons,ih,f]; ring
  obtain ⟨d, hd, a, ha⟩ := H
  rw [value,h2,h4] at ha
  have hd2 := hd.of_dvd_right (show 2 ∣ 384 by decide)
  have hd3 := hd.of_dvd_right (show 3 ∣ 384 by decide)
  have hd' : d.Coprime 1769472 := (hd2.pow_right 16).mul_right (hd3.pow_right 3)
  have hh : (1769472:ℚ)*(-(5*a):ℤ) = 10253*(d:ℚ)*N := by push_cast; linarith
  have hi : (1769472:ℤ)*(-(5*a)) = 10253*(d:ℤ)*N := by exact_mod_cast hh
  have dv : (1769472:ℕ) ∣ (10253*d)*N := by
    apply Int.natCast_dvd_natCast.mp
    push_cast
    exact ⟨-(5*a), hi.symm⟩
  exact ((show Nat.Coprime 1769472 10253 by decide).mul_right hd'.symm).dvd_of_dvd_mul_left dv

/-- A supported list of native clocks with the first 4 prescribed raw power sums. -/
def QuarticPopulation (N : ℕ) : Prop :=
  ∃ xs : List ℚ, xs.length=N ∧ (∀ x ∈ xs, Native x ∧ (8*x-4)^2<7) ∧
    xs.sum=(N:ℚ)/2 ∧ (xs.map (fun x => x^2)).sum=55*(N:ℚ)/192 ∧
    (xs.map (fun x => x^3)).sum=23*(N:ℚ)/128 ∧
    (xs.map (fun x => x^4)).sum=2449*(N:ℚ)/20480

private def quarticFrame : List ℚ :=
  List.replicate 460148 (clock 7 9) ++
  List.replicate 30850 (clock 3 4) ++
  List.replicate 149526 (clock 2 3) ++
  List.replicate 394533 (clock 4 7) ++
  List.replicate 200234 (clock 1 2) ++
  List.replicate 224800 (clock 11 23) ++
  List.replicate 173225 (clock 6 17) ++
  List.replicate 136156 (clock 1 3)

private theorem quartic_frame1769472 : QuarticPopulation 1769472 := by
  refine ⟨quarticFrame,by simp only [quarticFrame,List.length_append,List.length_replicate],?_,?_,?_,?_,?_⟩
  · intro x hx
    simp only [quarticFrame,List.mem_append,List.mem_replicate] at hx
    norm_num at hx
    rcases hx with (((((((h|h)|h)|h)|h)|h)|h)|h) <;> subst x
    all_goals
      refine ⟨⟨_, _, ?_, ?_, ?_, rfl⟩, ?_⟩ <;> norm_num [clock]
  all_goals
    simp only [quarticFrame,List.map_append,List.map_replicate,List.sum_append,List.sum_replicate,nsmul_eq_mul]
    norm_num [clock]

private theorem quartic_add {a b : ℕ} (ha : QuarticPopulation a) (hb : QuarticPopulation b) :
    QuarticPopulation (a+b) := by
  obtain ⟨xs,hx,hxs,hx1,hx2,hx3,hx4⟩ := ha
  obtain ⟨ys,hy,hys,hy1,hy2,hy3,hy4⟩ := hb
  refine ⟨xs++ys, by simp [hx,hy], ?_, ?_, ?_,?_,?_⟩
  · intro x h
    exact (List.mem_append.mp h).elim (hxs x) (hys x)
  · simp only [List.sum_append,hx1,hy1,Nat.cast_add]; ring
  · simp only [List.map_append,List.sum_append,hx2,hy2,Nat.cast_add]; ring
  · simp only [List.map_append,List.sum_append,hx3,hy3,Nat.cast_add]; ring
  · simp only [List.map_append,List.sum_append,hx4,hy4,Nat.cast_add]; ring

/-- The supported quartic population sizes are exactly the multiples of 1769472. -/
theorem native_quartic_population_iff (N : ℕ) : QuarticPopulation N ↔ 1769472 ∣ N := by
  constructor
  · rintro ⟨xs,_,h,_,h2,_,h4⟩
    exact native_quartic_count (fun x hx => (h x hx).1) h2 h4
  · rintro ⟨k,rfl⟩
    induction k with
    | zero => exact ⟨[],by simp,by simp,by simp,by simp,by simp,by simp⟩
    | succ k ih => simpa only [Nat.mul_succ] using quartic_add ih quartic_frame1769472

end D5.S3.Quantum.AURICOmega.OctarconNativeQuarticPopulation
