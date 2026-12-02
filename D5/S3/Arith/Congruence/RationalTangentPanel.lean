/- GID: D5/S3/Arith/Congruence/RationalTangentPanel
   generality: G
   mirror-B: D5/B/S3/Arith/Congruence/RationalTangentPanel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A rational tangent panel with zero fourth harmonic has size divisible by 2304, attained at radius five. -/

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace D5.S3.Arith.Congruence.RationalTangentPanel

private theorem square_mod_sixteen : ∀ x : ZMod 16,
    x ^ 2 = 0 ∨ x ^ 2 = 4 ∨ x ^ 2 = 1 ∨ x ^ 2 = 9 := by decide

private theorem pair_mod_sixteen : ∀ x y : ZMod 16,
    x ^ 2 + y ^ 2 = 1 ∨ x ^ 2 + y ^ 2 = 9 →
    4 * (x*y) = 0 ∧ 8 * (x^2-y^2-1) = 0 := by decide

private theorem radius_mod_sixteen : ∀ x : ZMod 16,
    x ^ 2 = 0 ∨ x ^ 2 = 4 → 8*x = 0 := by decide

private theorem pair_mod_three : ∀ x y z : ZMod 3,
    x^2+y^2=z^2 → x*y=0 := by decide

/-- The real and imaginary integral coordinates of the fourth power of a planar vector. -/
def harmonic (a b : ℤ) : ℤ × ℤ :=
  ((a*a-b*b)^2-(2*a*b)^2,4*(a*b)*(a*a-b*b))

private theorem row_congr (a b r : ℤ) (circle : a^2+b^2=r^2) (oddRadius : ¬ 2 ∣ r) :
    2304 ∣ r^4-(harmonic a b).1-24*(harmonic a b).2 := by
  have cast16 := congrArg (Int.castRingHom (ZMod 16)) circle
  simp only [map_add, map_pow, Int.coe_castRingHom] at cast16
  have cast3 := congrArg (Int.castRingHom (ZMod 3)) circle
  simp only [map_add, map_pow, Int.coe_castRingHom] at cast3
  have zero3 := pair_mod_three _ _ _ cast3
  have dvd3 : (3 : ℤ) ∣ a*b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by
    push_cast
    exact zero3)
  have unitSquare : (r : ZMod 16)^2=1 ∨ (r : ZMod 16)^2=9 := by
    rcases square_mod_sixteen (r : ZMod 16) with h | h | h
    all_goals try exact h
    all_goals
      exfalso
      have hz := radius_mod_sixteen (r : ZMod 16) (by first | exact Or.inl h | exact Or.inr h)
      have hd : (16 : ℤ) ∣ 8*r := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mp (by
        push_cast
        exact hz)
      omega
  have hz := pair_mod_sixteen _ _ (cast16 ▸ unitSquare)
  have dvd4 : (16 : ℤ) ∣ 4*(a*b) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mp (by
    push_cast
    exact hz.1)
  have odd : (16 : ℤ) ∣ 8*(a^2-b^2-1) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mp (by
    push_cast
    exact hz.2)
  obtain ⟨u,hu⟩ : (12 : ℤ) ∣ a*b := by omega
  obtain ⟨v,hv⟩ : (2 : ℤ) ∣ a^2-b^2-1 := by omega
  have eu : Even (u*(u-1)) := by
    simpa [Int.even_iff, Int.mul_emod, Int.sub_emod] using
      (show ((u % 2)*((u%2 - 1)%2))%2=0 by
        have := Int.emod_nonneg u (by decide : (2:ℤ) ≠ 0)
        have := Int.emod_lt_of_pos u (by decide : (0:ℤ) < 2)
        rcases (by omega : u%2=0 ∨ u%2=1) with h | h <;> rw [h] <;> decide)
  obtain ⟨k,hk⟩ := eu
  refine ⟨k-u*v, ?_⟩
  have aux : r^4-(harmonic a b).1-24*(harmonic a b).2 =
      8*(a*b)^2-96*(a*b)*(a^2-b^2) := by
    unfold harmonic
    simp only
    calc
      _ = (r^2)^2-(a^2-b^2)^2+(2*a*b)^2-96*(a*b)*(a^2-b^2) := by ring
      _ = _ := by rw [← circle]; ring
  rw [aux,hu,show a^2-b^2=2*v+1 by omega]
  linear_combination 1152*hk

/-- A rational tangent panel at a common radius coprime to the modulus. Repeated
labels may have the same coordinates. Both fourth harmonics vanish over the panel. -/
private theorem reduced_size {n : ℕ} (w : Fin n → ℕ) (a b : Fin n → ℤ) (r : ℤ)
    (cop : IsCoprime (2304:ℤ) r) (circle : ∀ i, (a i)^2+(b i)^2=r^2)
    (re : ∑ i, (w i:ℤ)*(harmonic (a i) (b i)).1=0)
    (im : ∑ i, (w i:ℤ)*(harmonic (a i) (b i)).2=0) : (2304:ℤ) ∣ ∑ i, (w i:ℤ) := by
  have odd : ¬ (2:ℤ) ∣ r := by
    obtain ⟨u,v,bez⟩ := cop
    rintro ⟨k,h⟩
    rw [h] at bez
    ring_nf at bez
    omega
  have total := Finset.dvd_sum (s := Finset.univ) (fun i _ =>
    dvd_mul_of_dvd_right (row_congr (a i) (b i) r (circle i) odd) (w i : ℤ))
  simp only [mul_sub, show ∀ i z : ℤ, i*(24*z)=24*(i*z) by intros; ring,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, re, im, mul_zero, sub_zero] at total
  exact cop.pow_right.dvd_of_dvd_mul_right total

private theorem divides_legs (a b r : ℤ) (h : a^2+b^2=r^2) (p : ℕ)
    (prime : p=2 ∨ p=3) (div : (p:ℤ) ∣ r) : (p:ℤ) ∣ a ∧ (p:ℤ) ∣ b := by
  rcases prime with rfl | rfl
  · obtain ⟨k,hk⟩ := div
    have cast4 := congrArg (Int.castRingHom (ZMod 4)) h
    rw [hk] at cast4
    simp only [map_add, map_pow, map_mul, Int.coe_castRingHom] at cast4
    push_cast at cast4
    have sq : ((2:ZMod 4)*(k:ZMod 4))^2=0 := by
      rw [mul_pow,show (2:ZMod 4)^2=0 by decide,zero_mul]
    rw [sq] at cast4
    have allPairs : ∀ x y : ZMod 4, x^2+y^2=0 → 2*x=0 ∧ 2*y=0 := by decide
    obtain ⟨ha,hb⟩ := allPairs _ _ cast4
    have step (x : ℤ) (hx : 2*(x:ZMod 4)=0) : (2:ℤ) ∣ x := by
      have d := (ZMod.intCast_zmod_eq_zero_iff_dvd (2*x) 4).mp (by push_cast; exact hx)
      omega
    exact ⟨step _ ha,step _ hb⟩
  · have cast3 := congrArg (Int.castRingHom (ZMod 3)) h
    simp only [map_add, map_pow, Int.coe_castRingHom] at cast3
    have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd r 3).mpr div
    rw [zero] at cast3
    have allPairs : ∀ x y : ZMod 3, x^2+y^2=0 → x=0 ∧ y=0 := by decide
    obtain ⟨ha,hb⟩ := allPairs _ _ (by simpa using cast3)
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp ha,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hb⟩

private theorem scale_harmonic (p a b : ℤ) :
    harmonic (p*a) (p*b) = (p^4*(harmonic a b).1,p^4*(harmonic a b).2) := by
  unfold harmonic
  apply Prod.ext <;> dsimp <;> ring

/-- Zero fourth harmonic of integral representatives on one positive common radius
forces the total rational tangent-panel multiplicity to be divisible by 2304. -/
private theorem panel_size {n : ℕ} (w : Fin n → ℕ) (a b : Fin n → ℤ) (r : ℕ) (hr : 0<r)
    (circle : ∀ i, (a i)^2+(b i)^2=(r:ℤ)^2)
    (re : ∑ i, (w i:ℤ)*(harmonic (a i) (b i)).1=0)
    (im : ∑ i, (w i:ℤ)*(harmonic (a i) (b i)).2=0) : (2304:ℤ) ∣ ∑ i, (w i:ℤ) := by
  induction r using Nat.strong_induction_on generalizing a b with
  | h r ih =>
    by_cases factor : 2 ∣ r ∨ 3 ∣ r
    · obtain ⟨p,hp,div⟩ : ∃ p : ℕ, (p=2 ∨ p=3) ∧ p ∣ r := by
        rcases factor with h | h
        · exact ⟨2,Or.inl rfl,h⟩
        · exact ⟨3,Or.inr rfl,h⟩
      obtain ⟨s,hs⟩ := div
      have hp' : 1<p := by omega
      have hspos : 0<s := Nat.pos_of_mul_pos_left (hs ▸ hr)
      have small : s<r := by simpa [hs] using Nat.mul_lt_mul_of_pos_right hp' hspos
      have pz : (p:ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (by omega : 0<p)
      have radius : (r:ℤ) = (p:ℤ)*(s:ℤ) := by exact_mod_cast hs
      have legs i := divides_legs (a i) (b i) r (circle i) p hp ⟨s,radius⟩
      choose u hu using fun i => (legs i).1
      choose v hv using fun i => (legs i).2
      have circ i : (u i)^2+(v i)^2=(s:ℤ)^2 := by
        have data:=circle i
        rw [hu i,hv i,radius,mul_pow,mul_pow,mul_pow,← mul_add] at data
        exact mul_left_cancel₀ (pow_ne_zero 2 pz) data
      rw [funext hu,funext hv] at re im
      simp only [scale_harmonic, mul_left_comm (w _ : ℤ) ((p:ℤ)^4), ← Finset.mul_sum] at re im
      exact ih s small u v hspos circ
        ((mul_eq_zero.mp re).resolve_left (pow_ne_zero 4 pz))
        ((mul_eq_zero.mp im).resolve_left (pow_ne_zero 4 pz))
    · have h2 := Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => factor (Or.inl h))
      have h3 := Nat.prime_three.coprime_iff_not_dvd.mpr (fun h => factor (Or.inr h))
      have cop : Nat.Coprime 2304 r := (h2.pow_left 8).mul_left (h3.pow_left 2)
      exact reduced_size w a b r cop.isCoprime circle re im

/-- Total number of equally likely labels, counted with their natural multiplicities. -/
def panelCount {n : ℕ} (w : Fin n → ℕ) : ℤ := ∑ i, (w i : ℤ)

/-- For a positive integral radius, a panel of rational unit tangent directions
with zero fourth harmonic has total multiplicity divisible by 2304. The bound is
attained by the three displayed directions and multiplicities at radius five. -/
theorem sharp_panel_size {n : ℕ} (w : Fin n → ℕ) (a b : Fin n → ℤ) (r : ℕ) (hr : 0<r)
    (circle : ∀ i, (a i)^2+(b i)^2=(r:ℤ)^2)
    (re : ∑ i, (w i:ℤ)*(harmonic (a i) (b i)).1=0)
    (im : ∑ i, (w i:ℤ)*(harmonic (a i) (b i)).2=0) :
    (2304:ℤ) ∣ panelCount w ∧
    (let weights : Fin 3 → ℕ := ![1054,625,625]
     let x : Fin 3 → ℤ := ![5,3,3]
     let y : Fin 3 → ℤ := ![0,4,-4]
     (∑ i, weights i)=2304 ∧ (∀ i, (x i)^2+(y i)^2=5^2) ∧
       (∑ i, (weights i:ℤ)*(harmonic (x i) (y i)).1)=0 ∧
       (∑ i, (weights i:ℤ)*(harmonic (x i) (y i)).2)=0) := by
  exact ⟨panel_size w a b r hr circle re im, by decide⟩

end D5.S3.Arith.Congruence.RationalTangentPanel
