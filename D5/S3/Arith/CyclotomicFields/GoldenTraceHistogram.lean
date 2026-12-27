/- GID: D5/S3/Arith/CyclotomicFields/GoldenTraceHistogram
   generality: G
   mirror-B: D5/B/S3/Arith/CyclotomicFields/GoldenTraceHistogram
   mirror-E: none(waiver:exact-prime-scaled-square-finite-histogram)
   anchors: []
   utility: none
   digest: Literal trace collision and critical square identities, regular unit-cancellation injectivity, and exact all-prime scaled-square zero-fibre counting. -/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Coprime.Lemmas

namespace D5.S3.Arith.CyclotomicFields.GoldenTraceHistogram

/-- Exact collision factorization for a trace on two elements with specified
inverses, without a field assumption. -/
theorem trace_collision_factor {R : Type*} [CommRing R]
    (u ui v vi : R) (hu : u * ui = 1) (hv : v * vi = 1) :
    (u + ui - (v + vi)) * (u*v) = (u-v)*(u*v-1) := by
  calc
    _ = u*(u*v) - v*(u*v) + (u*ui)*v - (v*vi)*u := by ring
    _ = _ := by rw [hu,hv]; ring

/-- Unit difference of the product from one separates actual regular-branch
trace observations in arbitrary commutative residue algebras. -/
theorem regular_trace_injective {R : Type*} [CommRing R]
    (u ui v vi : R) (hu : u*ui=1) (hv : v*vi=1)
    (hreg : IsUnit (u*v-1))
    (heq : u+ui = v+vi) : u=v := by
  have h := trace_collision_factor u ui v vi hu hv
  rw [heq,sub_self,zero_mul] at h
  have hz : (u-v)*(u*v-1)=0 := h.symm
  have hz' : (u*v-1)*(u-v)=0 := by simpa [mul_comm] using hz
  have hcancel : u-v=0 := hreg.mul_left_cancel (by simpa using hz')
  exact sub_eq_zero.mp hcancel

/-- Critical sign chart: the quadratic invariant of the trace gap is precisely
the norm-one imaginary coordinate square after multiplying by twenty. -/
theorem critical_trace_square {R : Type*} [CommRing R]
    (U V t : R) (hnorm : U^2-5*V^2=1) (ht : t=2*U-2) :
    (t+2)^2-4=20*V^2 := by
  have h : U^2 = 1+5*V^2 := sub_eq_iff_eq_add.mp hnorm
  rw [ht, show (2*U-2+2)^2-4 = 4*(U^2-1) by ring,h]
  ring

/-- Universal prime-power square threshold, including all saturated precisions. -/
theorem pow_prime_dvd_scaled_square (p s e z : ℕ) (hp : p.Prime) :
    p^s ∣ p^e*z^2 ↔ p^((s-e+1)/2) ∣ z := by
  by_cases h : s ≤ e
  · rw [Nat.sub_eq_zero_of_le h]
    simp only [Nat.zero_add, show 1/2=0 by decide, pow_zero, one_dvd, iff_true]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ h) _
  · have hs : s = e+(s-e) := by omega
    nth_rw 1 [hs, pow_add]
    rw [Nat.mul_dvd_mul_iff_left (Nat.pow_pos hp.pos)]
    by_cases hz : z = 0
    · simp [hz]
    have hz2 : z^2 ≠ 0 := pow_ne_zero _ hz
    rw [(Nat.Prime.pow_dvd_iff_le_factorization hp hz2),
      (Nat.Prime.pow_dvd_iff_le_factorization hp hz),
      Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]
    omega

/-- Exact zero multiplicity for all prime-power scaled-square charts, with
the input and output precision parameters stated independently. -/
theorem critical_zero_card (p s e h : ℕ) (hp : p.Prime) (hs : s ≤ e+h) :
    (Finset.univ.filter (fun z : Fin (p^h) => p^s ∣ p^e*z.val^2)).card =
      p^(h-(s-e+1)/2) := by
  let k := (s-e+1)/2
  have hk : k ≤ h := by dsimp [k]; omega
  let M : ℕ := p^k
  let N : ℕ := p^(h-k)
  have hM : 0 < M := Nat.pow_pos hp.pos
  have hprod : p^h = M*N := by
    unfold M N
    rw [←pow_add, Nat.add_sub_of_le hk]
  change _ = N
  rw [←Finset.card_range N]
  apply Finset.card_bij (fun z _ => z.val/M)
  · intro z hz
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hM).mpr
    calc z.val < p^h := z.isLt
      _ = M*N := hprod
      _ = N*M := mul_comm _ _
  · intro z hz w hw eqv
    apply Fin.ext
    have hz' : M ∣ z.val := (pow_prime_dvd_scaled_square p s e z.val hp).mp
      (Finset.mem_filter.mp hz).2
    have hw' : M ∣ w.val := (pow_prime_dvd_scaled_square p s e w.val hp).mp
      (Finset.mem_filter.mp hw).2
    calc
      z.val = M*(z.val/M) := (Nat.mul_div_cancel' hz').symm
      _ = M*(w.val/M) := by rw [eqv]
      _ = w.val := Nat.mul_div_cancel' hw'
  · intro y hy
    have hlt : M*y < p^h := by
      rw [hprod]
      exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hy) hM
    let z : Fin (p^h) := ⟨M*y,hlt⟩
    refine ⟨z, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      apply (pow_prime_dvd_scaled_square p s e z.val hp).mpr
      change M ∣ M*y
      exact dvd_mul_right _ _
    · change (M*y)/M=y
      rw [Nat.mul_div_cancel_left _ hM]

end D5.S3.Arith.CyclotomicFields.GoldenTraceHistogram
