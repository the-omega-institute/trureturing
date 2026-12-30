/- GID: D5/S3/Combinatorics/Probability/CategoricalFareyResidueConductor
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalFareyResidueConductor
   mirror-E: none(waiver:sharp-simplex-residue-thresholds)
   anchors: []
   utility: none
   digest: Two-stage residue paths, half-length bound without coprime pairs, and reflected even-height simplex completion. -/
import D5.S3.Combinatorics.Probability.CategoricalNormalizedCoinConductor
set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalFareyResidueConductor
open D5.S3.Combinatorics.Probability.CategoricalNormalizedCoinConductor
open D5.S3.Combinatorics.Probability.CategoricalSimplexHeightConductor
open D5.S3.Combinatorics.Probability.CategoricalPrimitiveFacetDescent
open scoped BigOperators
variable {ι : Type*}

/-- Combining the actual shortest residue path modulo the gcd with a
single-coin rotation of the residual subgroup. -/
theorem two_stage_residue_bound (w : ι → ℕ) (hg : Nat.setGcd (Set.range w) = 1)
    (i j : ι) (ha : 0 < w i) (n : ℕ) :
    ∃ L : List ι, coinSum w L ≡ n [MOD w i] ∧
      L.length ≤ (Nat.gcd (w i) (w j)-1) + (w i / Nat.gcd (w i) (w j)-1) := by
  let a := w i
  let e := w j
  let g := Nat.gcd a e
  have hgpos : 0<g := Nat.gcd_pos_of_pos_left e ha
  have hga : g ∣ a := Nat.gcd_dvd_left _ _
  have hge : g ∣ e := Nat.gcd_dvd_right _ _
  have hga' : g≤a := Nat.le_of_dvd ha hga
  have hqpos : 0<a/g := Nat.div_pos hga' hgpos
  have hc : (e/g).Coprime (a/g) := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_div hge hga, Nat.gcd_comm e a]
    exact Nat.div_self hgpos
  obtain ⟨L,hLen,hRes⟩ := shortest_residue_path_bound w g n hgpos
    (residue_path_exists w hg g n hgpos)
  let S := coinSum w L
  let d := a*S+n-S
  have hS : S≤a*S+n := by
    have hmul : S≤a*S := by simpa using Nat.mul_le_mul_right S (show 1≤a by omega)
    omega
  have hSN : S ≡ a*S+n [MOD g] := hRes.trans
    ((Nat.ModEq.modulus_mul_add (m:=a) (a:=S) (b:=n)).of_dvd hga).symm
  have hd : g ∣ d := (Nat.modEq_iff_dvd' hS).mp hSN
  obtain ⟨k,hk,heq⟩ := Nat.exists_mul_mod_eq_of_coprime (d/g) hc (Nat.ne_of_gt hqpos)
  have heq' : e*k ≡ d [MOD a] := by
    have H : (e/g)*k ≡ d/g [MOD a/g] := heq
    have HH := H.mul_left' g
    rw [← mul_assoc, Nat.mul_div_cancel' hge, Nat.mul_div_cancel' hd,
      Nat.mul_div_cancel' hga] at HH
    exact HH
  refine ⟨L++List.replicate k j,?_,?_⟩
  · have H : S+e*k ≡ n [MOD a] := by
      calc
        S+e*k ≡ S+d [MOD a] := heq'.add_left S
        _ = a*S+n := by dsimp [d]; omega
        _ ≡ n [MOD a] := Nat.ModEq.modulus_mul_add
    simpa [coinSum,S,e,List.map_replicate,List.sum_replicate,mul_comm] using H
  · simp only [List.length_append,List.length_replicate]
    change L.length + k ≤ (g-1)+(a/g-1)
    omega

/-- The two-stage residue bound gives a genuine semigroup completion at
the corresponding conductor threshold. -/
theorem two_stage_coin_conductor (w : ι → ℕ) (hg : Nat.setGcd (Set.range w)=1)
    (W n : ℕ) (hW : ∀ i, w i≤W) (i j : ι) (ha : 0<w i)
    (hn : ((Nat.gcd (w i) (w j)-1)+(w i / Nat.gcd (w i) (w j)-1))*W < n+w i) :
    ∃ L : List ι, coinSum w L=n := by
  let a := w i
  let g := Nat.gcd a (w j)
  obtain ⟨L,hRes,hLen⟩ := two_stage_residue_bound w hg i j ha n
  have hLen' : L.length ≤ (g-1)+(a/g-1) := hLen
  have hSum : coinSum w L≤L.length*W := by
    have H := List.sum_le_length_nsmul (L.map w) W
      (by intro x hx; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx; exact hW i)
    simpa [coinSum, nsmul_eq_mul] using H
  have hSum' := hSum.trans (Nat.mul_le_mul_right W hLen')
  have hS : coinSum w L≤n := by
    by_contra! hs
    have hD : a ∣ coinSum w L-n := (Nat.modEq_iff_dvd' hs.le).mp hRes.symm
    have hLess : coinSum w L-n<a := by
      change ((g-1)+(a/g-1))*W < n+a at hn
      omega
    have hZero := Nat.eq_zero_of_dvd_of_lt hD hLess
    omega
  have hD : a ∣ n-coinSum w L := (Nat.modEq_iff_dvd' hS).mp hRes
  obtain ⟨q,hq⟩ := hD
  refine ⟨L++List.replicate q i,?_⟩
  simp [coinSum,List.map_replicate,List.sum_replicate]
  change coinSum w L + q*a=n
  rw [mul_comm q a]
  omega

/-- A proper nontrivial common divisor halves the maximal residue path
length. The exact bound uses the product a=g*(a/g). -/
theorem proper_gcd_half_length (a e : ℕ) (hg2 : 2≤Nat.gcd a e)
    (hproper : Nat.gcd a e<a) :
    (Nat.gcd a e-1)+(a/Nat.gcd a e-1) ≤ a/2 := by
  let g := Nat.gcd a e
  let k := a/g
  have hg : 2≤g := hg2
  have hprod : g*k=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hk0 : k ≠ 0 := by
    intro hh
    have hp : g<a := hproper
    rw [← hprod,hh] at hp
    simp at hp
  have hk1 : k ≠ 1 := by
    intro hh
    have hp : g<a := hproper
    rw [← hprod,hh] at hp
    simp at hp
  have Haux (x : ℕ) (h0 : x≠0) (h1 : x≠1) : 2≤x := by omega
  have hk : 2≤k := Haux k hk0 hk1
  have H : 2*((g-1)+(k-1))≤a := by
    have h : 0≤(g-2)*(k-2) := Nat.zero_le _
    have hg' : g-2+2=g := by omega
    have hk' : k-2+2=k := by omega
    have hP : (g-2+2)*(k-2+2)=a := by rw [hg',hk',hprod]
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_add] at hP
    omega
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [g,k,mul_comm] using H)

/-- No coprime pair, but gcd one: the proper-gcd residue argument gives
the improved uniform conductor in terms of the maximum coin bound. -/
theorem no_coprime_pair_coin_conductor [Nonempty ι] (w : ι → ℕ)
    (hp : ∀ i, 0<w i) (hg : Nat.setGcd (Set.range w)=1)
    (hpair : ∀ i j, 2≤Nat.gcd (w i) (w j))
    (W n : ℕ) (hW : ∀ i, w i≤W)
    (hn : W*W/2-W+1≤n) :
    ∃ L : List ι, coinSum w L=n := by
  classical
  let i : ι := Classical.choice inferInstance
  let a := w i
  have ha : 2≤a := by simpa [a] using hpair i i
  have haW : a≤W := hW i
  have hW2 : 2≤W := ha.trans haW
  have hex : ∃ j : ι, Nat.gcd a (w j)<a := by
    by_contra! H
    have hdiv : a ∣ Nat.setGcd (Set.range w) := Nat.dvd_setGcd_iff.mpr (by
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
  have hN : W*W/2<n+W := by omega
  have hmod : W*W%2<2 := Nat.mod_lt _ (by omega)
  have hdiv := Nat.mod_add_div (W*W) 2
  have hStrict : W*W<2*(n+W) := by omega
  have hpoly : a*W+2*W≤W*W+2*a := by
    have h1 : 0≤((W:ℤ)-a)*((W:ℤ)-2) := mul_nonneg (sub_nonneg.mpr (by exact_mod_cast haW)) (sub_nonneg.mpr (by exact_mod_cast hW2))
    have h2 : (a:ℤ)*W+2*W≤W*W+2*a := by nlinarith
    exact_mod_cast h2
  have hsmall : (a/2)*W<n+a := by
    have H := Nat.mul_le_mul_right W hhalf
    nlinarith
  exact two_stage_coin_conductor w hg W n hW i j (hp i)
    ((Nat.mul_le_mul_right W hh).trans_lt hsmall)

/-- Improved actual simplex stripe completion in the gcd-one,
no-coprime-pair case, using the integral ray heights rather than an
assumed coin representation. -/
theorem no_coprime_pair_simplex_grid [Fintype ι] [Nonempty ι] {I : Type*} {k : ℕ}
    (g : I → Fin k → ℤ) (l : I → ℤ) (R : ι → Fin (k+1) → ℤ)
    (hR : ∀ i, StripeGrid g l (R i 0) (Fin.tail (R i)))
    (w : ι → ℕ) (hp : ∀ i, 0<w i)
    (hg : Nat.setGcd (Set.range w)=1)
    (hpair : ∀ i j, 2≤Nat.gcd (w i) (w j))
    (hd : ∀ i, R i 0=(w i:ℤ))
    (W n : ℕ) (hW : ∀ i, w i≤W)
    (hn : W*W/2-W+1≤n) :
    ∃ q : Fin k→ℤ, StripeGrid g l (n:ℤ) q := by
  classical
  obtain ⟨L,hL⟩ := no_coprime_pair_coin_conductor w hp hg hpair W n hW hn
  obtain ⟨c,hc⟩ := coin_path_to_coefficients w L
  let p : Fin (k+1) → ℤ := fun j=>∑ i,(c i:ℤ)*R i j
  have hp0 : p 0=(n:ℤ) := by
    simp only [p,hd]
    exact_mod_cast hc.trans hL
  have hrep : ∀ j, (p j:ℝ)=∑ i,(c i:ℝ)*(R i j:ℝ) := by
    intro j
    simp [p]
  have H := stripe_grid_of_ray_combination g l R hR p (fun i=>(c i:ℝ))
    (fun i=>Nat.cast_nonneg _) hrep
  exact ⟨Fin.tail p, hp0 ▸ H⟩

/-- Reflect the fractional coefficients of an integral ray representative.
Their sums in each coordinate are at most one, so for even ray heights
the smaller of the two representatives has at most half the total
height and the same parity as the original height. -/
theorem reflected_even_height_representative [Fintype ι] {k : ℕ}
    (R : ι → Fin (k+1) → ℤ) (z : Fin (k+1) → ℤ) (α : ι→ℝ)
    (hd : ∀ i, 0<R i 0) (hev : ∀ i, (2:ℤ) ∣ R i 0)
    (hα : ∀ c, (z c:ℝ)=∑ i, α i*(R i c:ℝ)) :
    ∃ p : Fin (k+1)→ℤ, ∃ β : ι→ℝ,
      (∀ i, 0≤β i ∧ β i<1) ∧ (∀ c, (p c:ℝ)=∑ i,β i*(R i c:ℝ)) ∧
      0≤p 0 ∧ p 0≤(∑ i,R i 0)/2 ∧ (2:ℤ) ∣ z 0-p 0 := by
  classical
  let p := floorRepresentative R z α
  let p' := floorRepresentative R (-z) (-α)
  let β : ι→ℝ := fun i=>α i-(⌊α i⌋:ℤ)
  let β' : ι→ℝ := fun i=>-α i-(⌊-α i⌋:ℤ)
  have hBounds (x : ℝ) : 0≤x-(⌊x⌋:ℤ) ∧ x-(⌊x⌋:ℤ)<1 :=
    ⟨sub_nonneg.mpr (Int.floor_le x), by linarith [Int.lt_floor_add_one x]⟩
  have hβ (i : ι) : 0≤β i ∧ β i<1 := hBounds (α i)
  have hβ' (i : ι) : 0≤β' i ∧ β' i<1 := hBounds (-α i)
  have hβsum (i : ι) : β i+β' i≤1 := by
    let D : ℤ := -⌊α i⌋-⌊-α i⌋
    have hD : (D:ℝ)=β i+β' i := by simp only [D,β,β',Int.cast_neg,Int.cast_sub]; ring
    have hDlt : (D:ℝ)<2 := by linarith [(hβ i).2,(hβ' i).2]
    have hDlt' : D<2 := by exact_mod_cast hDlt
    rw [←hD]
    exact_mod_cast (show D≤1 by omega)
  have hNeg : ∀ c, ((-z) c:ℝ)=∑ i,(-α) i*(R i c:ℝ) := by
    intro c
    simp only [Pi.neg_apply,Int.cast_neg,neg_mul,Finset.sum_neg_distrib,hα]
  have hp : ∀ c, (p c:ℝ)=∑ i,β i*(R i c:ℝ) :=
    floor_representative_exact R z α hα
  have hp' : ∀ c, (p' c:ℝ)=∑ i,β' i*(R i c:ℝ) :=
    floor_representative_exact R (-z) (-α) hNeg
  have hp0 : 0≤p 0 := by
    have H : 0≤(p 0:ℝ) := by
      rw [hp]
      exact Finset.sum_nonneg fun i _=>mul_nonneg (hβ i).1 (by exact_mod_cast (hd i).le)
    exact_mod_cast H
  have hp'0 : 0≤p' 0 := by
    have H : 0≤(p' 0:ℝ) := by
      rw [hp']
      exact Finset.sum_nonneg fun i _=>mul_nonneg (hβ' i).1 (by exact_mod_cast (hd i).le)
    exact_mod_cast H
  have hSum : p 0+p' 0≤∑ i,R i 0 := by
    have H : (p 0:ℝ)+(p' 0:ℝ)≤∑ i,(R i 0:ℝ) := by
      rw [hp,hp',←Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      rw [←add_mul]
      simpa using mul_le_mul_of_nonneg_right (hβsum i) (show 0≤(R i 0:ℝ) by exact_mod_cast (hd i).le)
    exact_mod_cast H
  have hdiv : (2:ℤ) ∣ z 0-p 0 := by
    dsimp [p,floorRepresentative]
    rw [show z 0-(z 0-∑ i,(⌊α i⌋:ℤ)*R i 0)=∑ i,(⌊α i⌋:ℤ)*R i 0 by ring]
    exact Finset.dvd_sum fun i _=>dvd_mul_of_dvd_right (hev i) _
  have hdiv' : (2:ℤ) ∣ z 0-p' 0 := by
    have H : (2:ℤ) ∣ -z 0-p' 0 := by
      dsimp [p',floorRepresentative]
      rw [show -z 0-(-z 0-∑ i,(⌊-α i⌋:ℤ)*R i 0)=∑ i,(⌊-α i⌋:ℤ)*R i 0 by ring]
      exact Finset.dvd_sum fun i _=>dvd_mul_of_dvd_right (hev i) _
    have H' : (2:ℤ) ∣ 2*z 0 := dvd_mul_right _ _
    convert dvd_add H H' using 1
    ring
  by_cases h : p 0≤p' 0
  · exact ⟨p,β,hβ,hp,hp0,by omega,hdiv⟩
  · exact ⟨p',β',hβ',hp',hp'0,by omega,hdiv'⟩

/-- Actual even-height simplex grid at the improved reflected threshold,
using the independently proved normalized coin conductor and an actual
nonsingular integral ray panel. -/
theorem even_height_simplex_grid {I : Type*} {k : ℕ}
    (g : I → Fin k→ℤ) (l : I→ℤ) (R : Fin (k+1)→Fin (k+1)→ℤ)
    (hR : ∀ i, StripeGrid g l (R i 0) (Fin.tail (R i)))
    (w : Fin (k+1)→ℕ) (hp : ∀ i, 0<w i)
    (hg : Nat.setGcd (Set.range w)=1)
    (hd : ∀ i, R i 0=2*(w i:ℤ))
    (hdet : (Matrix.of (fun c i=>R i c) : Matrix (Fin (k+1)) (Fin (k+1)) ℤ).det≠0)
    (W : ℕ) (hW : ∀ i,w i≤W) (m : ℤ)
    (hm : (∑ i,R i 0)/2+2*((W:ℤ)-1)*((W:ℤ)-2)-1≤m) :
    ∃ q : Fin k→ℤ, StripeGrid g l m q := by
  let z : Fin (k+1)→ℤ:=Fin.cons m (fun _=>0)
  obtain ⟨α,hα⟩ := integer_ray_span_of_det_ne_zero R hdet z
  have hpos (i : Fin (k+1)) : 0<R i 0 := by rw [hd]; exact mul_pos (by omega) (by exact_mod_cast hp i)
  have hdiv (i : Fin (k+1)) : (2:ℤ) ∣ R i 0 := ⟨w i,hd i⟩
  obtain ⟨p,β,hβ,hp',hp0,hpSum,hpDiv⟩ := reflected_even_height_representative R z α hpos hdiv hα
  have hdiv' : (2:ℤ) ∣ m-p 0 := by simpa [z] using hpDiv
  have hge : 2*(((W:ℤ)-1)*((W:ℤ)-2))≤m-p 0 := by
    obtain ⟨u,hu⟩ := hdiv'
    have H : 2*((W:ℤ)-1)*((W:ℤ)-2)-1≤m-p 0 := by omega
    have H' : 2*(((W:ℤ)-1)*((W:ℤ)-2))-1≤2*u := by
      rw [hu] at H
      linarith
    have H'' : ((W:ℤ)-1)*((W:ℤ)-2)≤u := by omega
    rw [hu]
    exact mul_le_mul_of_nonneg_left H'' (by omega)
  obtain ⟨c,hc,hC⟩ := normalized_integer_coin_conductor w hp hg W hW 2 (by omega)
    (fun i=>R i 0) hd (m-p 0) hdiv' hge
  let p' : Fin (k+1)→ℤ := fun j=>p j+∑ i,c i*R i j
  let β' : Fin (k+1)→ℝ := fun i=>β i+(c i:ℝ)
  have h0 : p' 0=m := by dsimp [p']; rw [hC]; ring
  have hnonneg (i : Fin (k+1)) : 0≤β' i :=
    add_nonneg (hβ i).1 (by exact_mod_cast hc i)
  have hrep (j : Fin (k+1)) : (p' j:ℝ)=∑ i,β' i*(R i j:ℝ) := by
    dsimp [p',β']
    push_cast
    rw [hp',←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  exact ⟨Fin.tail p',h0 ▸ stripe_grid_of_ray_combination g l R hR p' β' hnonneg hrep⟩

#print axioms even_height_simplex_grid
#print axioms reflected_even_height_representative
#print axioms no_coprime_pair_simplex_grid
#print axioms no_coprime_pair_coin_conductor
#print axioms two_stage_residue_bound
#print axioms two_stage_coin_conductor
#print axioms proper_gcd_half_length
end D5.S3.Combinatorics.Probability.CategoricalFareyResidueConductor
