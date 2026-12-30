/- GID: D5/S3/Combinatorics/Probability/CategoricalFareyStrictCoin
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalFareyStrictCoin
   mirror-E: none(waiver:strict-farey-coin-conductor)
   anchors: []
   utility: none
   digest: One-unit strengthened noncoprime-pair gcd-one conductor and actual lifted stripe grid. -/
import D5.S3.Combinatorics.Probability.CategoricalFareyTerminalConductor
set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalFareyStrictCoin
open scoped BigOperators
open D5.S3.Combinatorics.Probability.CategoricalFareyResidueConductor
open D5.S3.Combinatorics.Probability.CategoricalNormalizedCoinConductor
open D5.S3.Combinatorics.Probability.CategoricalSimplexHeightConductor
open D5.S3.Combinatorics.Probability.CategoricalPrimitiveFacetDescent

/-- Save one further unit in the worst-case gcd-one conductor with
no coprime pair: a selected modulus can be strictly smaller than W. -/
theorem strict_no_coprime_pair_coin_conductor {ι : Type*} [Nonempty ι]
    (w : ι→ℕ) (hp : ∀ i,0<w i)
    (hg : Nat.setGcd (Set.range w)=1)
    (hpair : ∀ i j,2≤Nat.gcd (w i) (w j)) (W n : ℕ)
    (hW : ∀ i,w i≤W) (hn : W*W/2-W≤n) :
    ∃ L : List ι,coinSum w L=n := by
  classical
  have hex0 : ∃ i,w i<W := by
    by_contra! H
    have hdiv : W∣Nat.setGcd (Set.range w) := Nat.dvd_setGcd_iff.mpr (by
      rintro x ⟨i,rfl⟩
      have h : w i=W := le_antisymm (hW i) (H i)
      rw [h])
    rw [hg] at hdiv
    let i : ι := Classical.choice inferInstance
    have H2 : 2≤w i := by simpa using hpair i i
    have H3 := Nat.dvd_one.mp hdiv
    have H4 := hW i
    omega
  obtain ⟨i,hi⟩ := hex0
  let a := w i
  have ha : 2≤a := by simpa [a] using hpair i i
  have haW : a<W := hi
  have hW3 : 3≤W := by omega
  have hex : ∃ j,Nat.gcd a (w j)<a := by
    by_contra! H
    have hdiv : a∣Nat.setGcd (Set.range w) := Nat.dvd_setGcd_iff.mpr (by
      rintro x ⟨j,rfl⟩
      have hLe : Nat.gcd a (w j)≤a := Nat.le_of_dvd (by omega : 0<a) (Nat.gcd_dvd_left _ _)
      exact Nat.gcd_eq_left_iff_dvd.mp (le_antisymm hLe (H j)))
    rw [hg] at hdiv
    have hOne := Nat.dvd_one.mp hdiv
    omega
  obtain ⟨j,hj⟩ := hex
  have hh : (Nat.gcd a (w j)-1)+(a/Nat.gcd a (w j)-1)≤a/2 :=
    proper_gcd_half_length a (w j) (hpair i j) hj
  have hhalf : a/2*2≤a := Nat.div_mul_le_self _ _
  have hWW : W≤W*W/2 := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    nlinarith
  have hN : W*W/2≤n+W := by omega
  have hmod : W*W%2<2 := Nat.mod_lt _ (by omega)
  have hdiv := Nat.mod_add_div (W*W) 2
  have hNear : W*W≤2*(n+W)+1 := by omega
  -- W=3 is impossible: the selected modulus a is two, and
  -- every remaining coin is either two or three, with coprime pair forbidden.
  have hW4 : 4≤W := by
    by_contra! H
    have hW3' : W=3 := by omega
    have ha2 : a=2 := by omega
    have hAll (j : ι) : w j=2 := by
      have h2 : 2≤w j := by simpa using hpair j j
      have hle := hW j
      by_cases h3 : w j=3
      · have H' := hpair i j
        change 2≤Nat.gcd a (w j) at H'
        rw [ha2,h3] at H'
        norm_num at H'
      · omega
    have hdiv : 2∣Nat.setGcd (Set.range w) := Nat.dvd_setGcd_iff.mpr (by
      rintro x ⟨j,rfl⟩
      rw [hAll j])
    rw [hg] at hdiv
    omega
  have hpoly : a*W+2*W+2≤W*W+2*a := by
    have H1 : (1:ℤ)≤(W:ℤ)-a := by
      have H : (a:ℤ)<W := by exact_mod_cast haW
      omega
    have H2 : (2:ℤ)≤(W:ℤ)-2 := by omega
    have H3 : (2:ℤ)≤((W:ℤ)-a)*((W:ℤ)-2) := by
      have := mul_le_mul H1 H2 (by norm_num) (by omega)
      norm_num at this ⊢
      exact this
    have H4 : (a:ℤ)*W+2*W+2≤(W:ℤ)*W+2*a := by nlinarith
    exact_mod_cast H4
  have hsmall : (a/2)*W<n+a := by
    have := Nat.mul_le_mul_right W hhalf
    nlinarith
  exact two_stage_coin_conductor w hg W n hW i j (hp i)
    ((Nat.mul_le_mul_right W hh).trans_lt hsmall)

/-- Actual integral lifted ray completion at the improved height. -/
theorem strict_no_coprime_pair_simplex_grid {ι I : Type*} [Fintype ι] [Nonempty ι]
    {k : ℕ} (g : I→Fin k→ℤ) (l : I→ℤ) (R : ι→Fin (k+1)→ℤ)
    (hR : ∀ i,StripeGrid g l (R i 0) (Fin.tail (R i)))
    (w : ι→ℕ) (hp : ∀ i,0<w i) (hg : Nat.setGcd (Set.range w)=1)
    (hpair : ∀ i j,2≤Nat.gcd (w i) (w j)) (hd : ∀ i,R i 0=(w i:ℤ))
    (W n : ℕ) (hW : ∀ i,w i≤W) (hn : W*W/2-W≤n) :
    ∃ q : Fin k→ℤ,StripeGrid g l (n:ℤ) q := by
  classical
  obtain ⟨L,hL⟩ := strict_no_coprime_pair_coin_conductor w hp hg hpair W n hW hn
  obtain ⟨c,hc⟩ := coin_path_to_coefficients w L
  let p : Fin (k+1)→ℤ := fun j=>∑ i,(c i:ℤ)*R i j
  have hp0 : p 0=(n:ℤ) := by
    simp only [p,hd]
    exact_mod_cast hc.trans hL
  have hrep : ∀ j,(p j:ℝ)=∑ i,(c i:ℝ)*(R i j:ℝ) := by
    intro j
    simp [p]
  have H := stripe_grid_of_ray_combination g l R hR p (fun i=>(c i:ℝ))
    (fun i=>Nat.cast_nonneg _) hrep
  exact ⟨Fin.tail p,hp0 ▸ H⟩

#print axioms strict_no_coprime_pair_coin_conductor
#print axioms strict_no_coprime_pair_simplex_grid
end D5.S3.Combinatorics.Probability.CategoricalFareyStrictCoin
