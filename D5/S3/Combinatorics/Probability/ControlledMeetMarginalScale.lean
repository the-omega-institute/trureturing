/- GID: D5/S3/Combinatorics/Probability/ControlledMeetMarginalScale
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/ControlledMeetMarginalScale
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Actual controlled full iid meet observations realize exact numerical-semigroup integer scales for the prescribed sparse cyclic instance family. -/
import D5.S3.Combinatorics.Probability.MarginalScaleHoles
import D5.S3.Combinatorics.Probability.ControlledMeetObservation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.ControlledMeetMarginalScale
open D5.S3.Combinatorics.Probability.MarginalScaleHoles
open D5.S3.Combinatorics.Probability.ControlledMeetObservation
open D5.S3.Combinatorics.Probability.FixedAlphabetMarkov
noncomputable section

def singletonLabel {I T : Type*} (f : I → T) : I → Finset T := fun p => {f p}

def scaled {I : Type*} (d : ℤ) (x : I → ℤ) : I → ℝ := fun p => (x p : ℝ)/d

private theorem actual_singleton_obs_iff {I T : Type*} [Fintype I] [Fintype T] [DecidableEq T]
    (f : I → T) (x y : I → ℤ) (d e : ℤ) (hd : 0 < d) (he : 0 < e)
    (hx : ∀ p, 0 ≤ x p) (hy : ∀ p, 0 ≤ y p) (k : ℕ) (hk : 0 < k) :
    observation (singletonLabel f) (scaled d x) k =
      observation (singletonLabel f) (scaled e y) k ↔
    ∀ t, marginal f x t * e = marginal f y t * d := by
  classical
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have he' : (0:ℝ) < e := by exact_mod_cast he
  have hx' (p : I) : 0 ≤ scaled d x p :=
    div_nonneg (by exact_mod_cast hx p) hd'.le
  have hy' (p : I) : 0 ≤ scaled e y p :=
    div_nonneg (by exact_mod_cast hy p) he'.le
  rw [actual_observation_eq_iff_push _ _ _ hx' hy' k hk]
  have hp (z : I → ℤ) (c : ℤ) (t : T) :
      push (singletonLabel f) (scaled c z) {t} = (marginal f z t : ℝ)/c := by
    simp only [push,singletonLabel,scaled,marginal, Finset.singleton_inj,Int.cast_sum,
      Int.cast_ite,Int.cast_zero, div_eq_mul_inv, Finset.sum_mul, ite_mul, zero_mul]
  constructor
  · intro h t
    have H := congrFun h {t}
    rw [hp,hp] at H
    exact_mod_cast (div_eq_div_iff hd'.ne' he'.ne').mp H
  · intro h
    funext B
    by_cases ht : ∃ t : T, ({t} : Finset T) = B
    · obtain ⟨t,rfl⟩ := ht
      rw [hp,hp]
      apply (div_eq_div_iff hd'.ne' he'.ne').mpr
      exact_mod_cast h t
    · have hn (p : I) : singletonLabel f p ≠ B := fun hp => ht ⟨f p,hp⟩
      simp [push,hn]

def mass (l : ℕ) : ℤ := 2*(l+1 : ℤ)
def baseScale (l : ℕ) : ℤ := 2*(l:ℤ)+1
def refCounts (l : ℕ) := table l (baseScale l) 1 1

private theorem scale_cancel (a b M m T : ℤ) (hM : M ≠ 0) (hT : T ≠ 0) :
    a * (M*T) = (b*M)*(m*T) ↔ a = b*m := by
  rw [show (b*M)*(m*T) = (b*m)*(M*T) by ring]
  exact ⟨mul_right_cancel₀ (mul_ne_zero hM hT),fun h => congrArg (fun z => z*(M*T)) h⟩

/-- These are actual identical controlled full iid singleton meet observations,
at any positive horizon, on the same sparse atom carrier. The common target
law has every hidden cell strictly positive. -/
theorem actual_hole_observation_iff (l : ℕ) (hl : 1 ≤ l) (m : ℤ) (hm : 0 < m)
    (x : Carrier l → ℤ) (hx : ∀ p,0 ≤ x p) (k : ℕ) (hk : 0 < k) :
    let w := scaled (m*mass l) x
    let v := scaled (baseScale l*mass l) (refCounts l)
    (observation (singletonLabel first) w k = observation (singletonLabel first) v k ∧
     observation (singletonLabel second) w k = observation (singletonLabel second) v k ∧
     observation (singletonLabel (binary l)) w k = observation (singletonLabel (binary l)) v k)
    ↔ Target l m x := by
  dsimp
  have hp : 0 < mass l := by unfold mass; omega
  have hq : 0 < baseScale l := by unfold baseScale; omega
  have hr := strictly_positive_multiple l hl
  have ht : Target l (baseScale l) (refCounts l) := hr.1
  have hn : ∀ p,0 ≤ refCounts l p := fun p => le_of_lt (hr.2 p)
  have hmp := Int.mul_pos hm hp
  have hqp := Int.mul_pos hq hp
  rw [actual_singleton_obs_iff _ _ _ _ _ hmp hqp hx hn k hk,
      actual_singleton_obs_iff _ _ _ _ _ hmp hqp hx hn k hk,
      actual_singleton_obs_iff _ _ _ _ _ hmp hqp hx hn k hk]
  have h1 (a : Fin 2 × Local l) :
      (marginal first x a * (baseScale l * mass l) =
        marginal first (refCounts l) a * (m * mass l)) ↔ marginal first x a = m := by
    rw [ht.1.1 a]
    simpa only [one_mul] using scale_cancel (marginal first x a) 1 (baseScale l) m (mass l) hq.ne' hp.ne'
  have h2 (a : Fin 2 × Local l) :
      (marginal second x a * (baseScale l * mass l) =
        marginal second (refCounts l) a * (m * mass l)) ↔ marginal second x a = m := by
    rw [ht.1.2 a]
    simpa only [one_mul] using scale_cancel (marginal second x a) 1 (baseScale l) m (mass l) hq.ne' hp.ne'
  have h3 : (marginal (binary l) x true * (baseScale l*mass l) =
      marginal (binary l) (refCounts l) true * (m*mass l)) ↔
      marginal (binary l) x true = m := by
    rw [ht.2.1]
    simpa only [one_mul] using scale_cancel (marginal (binary l) x true) 1 (baseScale l) m (mass l) hq.ne' hp.ne'
  have h4 : (marginal (binary l) x false * (baseScale l*mass l) =
      marginal (binary l) (refCounts l) false * (m*mass l)) ↔
      marginal (binary l) x false = (2*(l+1 : ℤ)-1)*m := by
    rw [ht.2.2, scale_cancel _ _ _ _ _ hq.ne' hp.ne']
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨⟨fun t => (h1 t).mp (a t),fun t => (h2 t).mp (b t)⟩, h3.mp (c true), h4.mp (c false)⟩
  · rintro ⟨⟨a,b⟩,c,d⟩
    refine ⟨fun t => (h1 t).mpr (a t),fun t => (h2 t).mpr (b t),?_⟩
    intro t
    cases t
    · exact h4.mpr d
    · exact h3.mpr c


theorem reference_probability (l : ℕ) (hl : 1 ≤ l) :
    (∀ p, 0 < scaled (baseScale l*mass l) (refCounts l) p) ∧
    ∑ p, scaled (baseScale l*mass l) (refCounts l) p = 1 := by
  have hp : 0 < mass l := by unfold mass; omega
  have hq : 0 < baseScale l := by unfold baseScale; omega
  have hqp : (0:ℝ) < (baseScale l*mass l : ℤ) := by exact_mod_cast Int.mul_pos hq hp
  have hr := strictly_positive_multiple l hl
  constructor
  · intro p
    unfold scaled
    exact div_pos (by exact_mod_cast hr.2 p) hqp
  · have htotal : (∑ p, refCounts l p) = baseScale l*mass l := by
      unfold refCounts
      rw [total_table]
      unfold mass
      ring
    simp only [scaled,div_eq_mul_inv,← Finset.sum_mul,← Int.cast_sum,htotal]
    exact mul_inv_cancel₀ hqp.ne'

/-- The exact numerical-semigroup law for repeated integer realization of the
same actual controlled observations, not only a surrogate marginal equation. -/
theorem actual_scale_semigroup (l : ℕ) (hl : 1 ≤ l) (m : ℤ) (hm : 0 < m)
    (k : ℕ) (hk : 0 < k) :
    (∃ x : Carrier l → ℤ, (∀ p,0 ≤ x p) ∧
      let w := scaled (m*mass l) x
      let v := scaled (baseScale l*mass l) (refCounts l)
      observation (singletonLabel first) w k = observation (singletonLabel first) v k ∧
      observation (singletonLabel second) w k = observation (singletonLabel second) v k ∧
      observation (singletonLabel (binary l)) w k = observation (singletonLabel (binary l)) v k)
    ↔ ∃ a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ m = (l+1 : ℤ)*a + l*b := by
  rw [← scaled_feasible_iff l hl m]
  constructor
  · rintro ⟨x,hx,H⟩
    exact ⟨x,(actual_hole_observation_iff l hl m hm x hx k hk).mp H,hx⟩
  · rintro ⟨x,H,hx⟩
    exact ⟨x,hx,(actual_hole_observation_iff l hl m hm x hx k hk).mpr H⟩


end
end D5.S3.Combinatorics.Probability.ControlledMeetMarginalScale
