/- GID: D5/S3/Combinatorics/Probability/CategoricalNormalizedCoinConductor
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalNormalizedCoinConductor
   mirror-E: none(waiver:normalized-coin-conductor)
   anchors: []
   utility: none
   digest: General sharp normalized coin conductor by shortest residue paths and actual simplex grid composition. -/
import D5.S3.Combinatorics.Probability.CategoricalSimplexHeightConductor
import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Card

set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalNormalizedCoinConductor
open scoped BigOperators
open D5.S3.Combinatorics.Probability.CategoricalPrimitiveFacetDescent
open D5.S3.Combinatorics.Probability.CategoricalSimplexHeightConductor
open D5.S3.Combinatorics.Probability.FixedAlphabetMarkov

variable {ι : Type*}

/-- A list of coin indices is a path in the residue graph. -/
def coinSum (w : ι → ℕ) (L : List ι) : ℕ := (L.map w).sum

private theorem coinSum_append (w : ι → ℕ) (L K : List ι) :
    coinSum w (L++K) = coinSum w L + coinSum w K := by
  simp [coinSum]

private theorem coinSum_bound (w : ι → ℕ) (W : ℕ) (hW : ∀ i, w i≤W) (L : List ι) :
    coinSum w L ≤ L.length*W := by
  induction L with
  | nil => simp [coinSum]
  | cons i L ih =>
    simp only [coinSum, List.map_cons, List.sum_cons, List.length_cons] at *
    rw [Nat.add_mul, one_mul]
    have := hW i
    omega

private theorem closure_coin_path (w : ι → ℕ) {n : ℕ}
    (hn : n ∈ AddSubmonoid.closure (Set.range w)) :
    ∃ L : List ι, coinSum w L=n := by
  induction hn using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ⟨[i], by simp [coinSum]⟩
  | zero => exact ⟨[],rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨L,hL⟩ := hx
    obtain ⟨K,hK⟩ := hy
    exact ⟨L++K, by rw [coinSum_append,hL,hK]⟩

/-- Every residue has an attainable path, by the existing cofinite gcd-one
semigroup theorem. This only supplies existence, not the quantitative bound. -/
theorem residue_path_exists (w : ι → ℕ) (hg : Nat.setGcd (Set.range w)=1)
    (a n : ℕ) (ha : 0<a) :
    ∃ L : List ι, coinSum w L ≡ n [MOD a] := by
  obtain ⟨N,hN⟩ := Nat.exists_mem_closure_of_ge (s := Set.range w)
  have hgN : N≤n+N*a := by nlinarith
  have hmem := hN (n+N*a) hgN (by rw [hg]; exact one_dvd _)
  obtain ⟨L,hL⟩ := closure_coin_path w hmem
  refine ⟨L,?_⟩
  rw [hL, Nat.modEq_iff_dvd]
  refine ⟨-(N:ℤ), by push_cast; ring⟩

/-- A path with two equal prefix residues can be shortened by deleting the
intervening word, with exactly the same terminal residue. -/
theorem shorten_residue_path (w : ι → ℕ) (a : ℕ) (L : List ι)
    (i j : ℕ) (hij : i<j) (hj : j≤L.length)
    (he : coinSum w (L.take i) ≡ coinSum w (L.take j) [MOD a]) :
    ∃ K : List ι, K.length<L.length ∧ coinSum w K ≡ coinSum w L [MOD a] := by
  let K := L.take i ++ L.drop j
  refine ⟨K, ?_, ?_⟩
  · simp [K,List.length_take,List.length_drop,Nat.min_eq_left (hij.le.trans hj)]
    omega
  · unfold K
    rw [coinSum_append, ← List.take_append_drop j L, coinSum_append]
    -- The original suffix remains unchanged.
    simpa using he.add_right (coinSum w (L.drop j))

/-- Minimal-length residue paths never visit a residue twice, and hence have
at most a-1 coins. This supplies the quantitative improvement over mere
cofiniteness of a numerical semigroup. -/
theorem shortest_residue_path_bound (w : ι → ℕ) (a n : ℕ) (ha : 0<a)
    (hex : ∃ L : List ι, coinSum w L ≡ n [MOD a]) :
    ∃ L : List ι, L.length≤a-1 ∧ coinSum w L ≡ n [MOD a] := by
  classical
  let P := fun k : ℕ => ∃ L : List ι, L.length=k ∧ coinSum w L ≡ n [MOD a]
  have hP : ∃ k, P k := by
    obtain ⟨L,hL⟩ := hex
    exact ⟨L.length,L,rfl,hL⟩
  obtain ⟨L,hLen,hRes⟩ := Nat.find_spec hP
  refine ⟨L, ?_, hRes⟩
  let f : Fin (L.length+1) → Fin a := fun i =>
    ⟨(coinSum w (L.take i.val))%a,Nat.mod_lt _ ha⟩
  have hf : Function.Injective f := by
    intro u v huv
    by_contra hneq
    have he : coinSum w (L.take u.val) ≡ coinSum w (L.take v.val) [MOD a] :=
      congrArg Fin.val huv
    have hne : u.val≠v.val := fun h => hneq (Fin.ext h)
    have H : ∃ K : List ι, K.length<L.length ∧ coinSum w K ≡ coinSum w L [MOD a] := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact shorten_residue_path w a L u.val v.val hlt (by omega) he
      · exact shorten_residue_path w a L v.val u.val hgt (by omega) he.symm
    obtain ⟨K,hK,hKRes⟩ := H
    have hpK : P K.length := ⟨K,rfl,hKRes.trans hRes⟩
    have hmin := Nat.find_min' hP hpK
    omega
  have hcard := Fintype.card_le_of_injective f hf
  simp at hcard
  omega

/-- Given any available coin a, a shortest residue path bounded by W reaches
every n at or above (a-1)(W-1) by appending copies of a. -/
theorem normalized_coin_bound_from_one (w : ι → ℕ) (hg : Nat.setGcd (Set.range w)=1)
    (W n : ℕ) (hW : ∀ i, w i≤W) (i₀ : ι) (ha : 0<w i₀)
    (hn : (w i₀-1)*(W-1)≤n) :
    ∃ L : List ι, coinSum w L=n := by
  let a := w i₀
  obtain ⟨L,hLen,hRes⟩ :=
    shortest_residue_path_bound w a n ha (residue_path_exists w hg a n ha)
  have hSum : coinSum w L≤(a-1)*W :=
    (coinSum_bound w W hW L).trans (Nat.mul_le_mul_right W hLen)
  have hAW : a≤W := hW i₀
  have hS : coinSum w L≤n := by
    by_contra! hs
    have hD : a ∣ coinSum w L-n := (Nat.modEq_iff_dvd' hs.le).mp hRes.symm
    have hLess : coinSum w L-n<a := by
      have hA1 : a-1+1=a := by omega
      have hW1 : W-1+1=W := by omega
      have hP : (a-1)*W=(a-1)*(W-1)+(a-1) := by
        calc
          _ = (a-1)*(W-1+1) := by rw [hW1]
          _ = _ := by rw [Nat.mul_add,Nat.mul_one]
      have hn' : (a-1)*(W-1)≤n := hn
      omega
    have hZero := Nat.eq_zero_of_dvd_of_lt hD hLess
    omega
  have hD : a ∣ n-coinSum w L := (Nat.modEq_iff_dvd' hS).mp hRes
  obtain ⟨q,hq⟩ := hD
  refine ⟨L++List.replicate q i₀,?_⟩
  rw [coinSum_append]
  simp [coinSum,List.map_replicate,List.sum_replicate]
  change coinSum w L + q*a=n
  rw [mul_comm q a]
  omega

/-- Sharp general normalized coin upper bound depending only on the largest
allowed positive coin, including W=1 and W=2. -/
theorem normalized_coin_conductor [Nonempty ι] (w : ι → ℕ)
    (hp : ∀ i, 0<w i) (hg : Nat.setGcd (Set.range w)=1)
    (W n : ℕ) (hW : ∀ i, w i≤W) (hn : (W-1)*(W-2)≤n) :
    ∃ L : List ι, coinSum w L=n := by
  classical
  let i₀ : ι := Classical.choice inferInstance
  have hWp : 0<W := (hp i₀).trans_le (hW i₀)
  by_cases hW1 : W=1
  · have h1 : w i₀=1 := by have := hW i₀; have := hp i₀; omega
    refine ⟨List.replicate n i₀,?_⟩
    simp [coinSum,List.map_replicate,List.sum_replicate,h1]
  · have hex : ∃ i : ι, w i<W := by
      by_contra! hAll
      have hD : W ∣ Nat.setGcd (Set.range w) := Nat.dvd_setGcd_iff.mpr (by
        rintro x ⟨i,rfl⟩
        rw [show w i=W by exact le_antisymm (hW i) (hAll i)])
      rw [hg] at hD
      exact hW1 (Nat.dvd_one.mp hD)
    obtain ⟨i,hi⟩ := hex
    have hI : (w i-1)*(W-1) ≤ (W-1)*(W-2) := by
      rw [mul_comm (W-1) (W-2)]
      exact Nat.mul_le_mul_right _ (by omega)
    exact normalized_coin_bound_from_one w hg W n hW i (hp i) (hI.trans hn)

/-- The finite-index nonnegative coefficient version of the list representation. -/
theorem coin_path_to_coefficients [Fintype ι] [DecidableEq ι] (w : ι → ℕ) (L : List ι) :
    ∃ c : ι → ℕ, ∑ i, c i*w i=coinSum w L := by
  induction L with
  | nil => exact ⟨fun _ => 0, by simp [coinSum]⟩
  | cons i L ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨fun j => c j + if j=i then 1 else 0,?_⟩
    simp_rw [add_mul,Finset.sum_add_distrib]
    rw [hc]
    simp [coinSum,add_comm]

/-- Integer version for positive heights equal to a common divisor times the
normalized finite weights. This is precisely the simplex coin hypothesis. -/
theorem normalized_integer_coin_conductor [Fintype ι] [Nonempty ι]
    (w : ι → ℕ) (hp : ∀ i, 0<w i) (hg : Nat.setGcd (Set.range w)=1)
    (W : ℕ) (hW : ∀ i, w i≤W) (h : ℤ) (hh : 0<h)
    (d : ι → ℤ) (hd : ∀ i, d i=h*(w i : ℤ))
    (a : ℤ) (ha : h ∣ a) (hbound : h*(((W:ℤ)-1)*((W:ℤ)-2))≤a) :
    ∃ c : ι → ℤ, (∀ i, 0≤c i) ∧ ∑ i,c i*d i=a := by
  classical
  obtain ⟨u,hu⟩ := ha
  have hCW : (((W-1)*(W-2) : ℕ) : ℤ)=((W:ℤ)-1)*((W:ℤ)-2) := by
    let i₀ : ι := Classical.choice inferInstance
    have hWp : 0<W := (hp i₀).trans_le (hW i₀)
    by_cases hW1 : W=1
    · simp [hW1]
    · push_cast [Nat.cast_sub (by omega : 1≤W),Nat.cast_sub (by omega : 2≤W)]
      rfl
  have hU : ((W:ℤ)-1)*((W:ℤ)-2)≤u := by
    apply le_of_not_gt
    intro H
    have H' := mul_lt_mul_of_pos_left H hh
    nlinarith
  have hu0 : 0≤u := by
    rw [← hCW] at hU
    exact (Int.natCast_nonneg _).trans hU
  have hn : (W-1)*(W-2)≤u.toNat := by
    rw [← hCW, ← Int.toNat_of_nonneg hu0] at hU
    exact_mod_cast hU
  obtain ⟨L,hL⟩ := normalized_coin_conductor w hp hg W u.toNat hW hn
  obtain ⟨c,hc⟩ := coin_path_to_coefficients w L
  refine ⟨fun i => c i,fun i => by positivity,?_⟩
  simp_rw [hd, show ∀ i, (c i : ℤ)*(h*(w i : ℤ))=h*((c i:ℤ)*(w i:ℤ)) by intro i; ring]
  rw [← Finset.mul_sum,hu]
  congr 1
  rw [← Int.toNat_of_nonneg hu0]
  exact_mod_cast (hc.trans hL)

/-- Combine the exact normalized coin theorem with the prior simplex-height
theorem. No coin-threshold hypothesis remains in this determinant-grid result.
The positive lifted ray panel and its denominator bound are explicit geometric certificates. -/
theorem normalized_coin_large_determinant_grid {I : Type*} {k : ℕ}
    (g : I → Fin k → ℤ) (l : I → ℤ) (R : Fin (k+1) → Fin (k+1) → ℤ)
    (hR : ∀ a, StripeGrid g l (R a 0) (Fin.tail (R a)))
    (w : Fin (k+1) → ℕ) (hp : ∀ i, 0<w i) (hg : Nat.setGcd (Set.range w)=1)
    (W : ℕ) (hW : ∀ i, w i≤W) (Δ h j₀ m : ℤ) (hh : 0<h)
    (hj : 2≤j₀) (hdim : (k : ℤ)≤j₀) (hScale : h*(W:ℤ)≤Δ) (hΔ : 2*j₀+2≤Δ)
    (hd : ∀ i, R i 0=h*(w i : ℤ))
    (hdet : (Matrix.of (fun c i => R i c) : Matrix (Fin (k+1)) (Fin (k+1)) ℤ).det ≠ 0)
    (hm : (Δ-1)*(Δ-2)≤m) :
    ∃ q : Fin k → ℤ, StripeGrid g l m q := by
  have hWp : 1≤(W:ℤ) := by exact_mod_cast (hp 0).trans_le (hW 0)
  have hpos : ∀ i, 0<R i 0 := by
    intro i; rw [hd]; exact mul_pos hh (by exact_mod_cast hp i)
  have hdiv : ∀ i, h ∣ R i 0 := fun i => ⟨w i,hd i⟩
  have hcap : ∀ i, R i 0≤h*(W:ℤ) := by
    intro i; rw [hd]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hW i) hh.le
  exact stripe_grid_large_determinant_all_heights g l R hR Δ h W j₀ m
    (by omega) hWp hj hdim hScale hΔ hpos hdiv hcap hdet
    (normalized_integer_coin_conductor w hp hg W hW h hh (fun i => R i 0) hd) hm

/-- Actual scaled bounded categorical table from the independently verified
normalized weights and lifted simplex grid, not an assumed coin threshold.
This composes the two previous native modules with the general coin theorem. -/
theorem actual_capped_marginal_large_determinant_grid {I : Type*} [Fintype I] {C : Type*}
    {A : C → Type*} [∀ c, DecidableEq (A c)] {k : ℕ} (lab : ∀ c, I → A c)
    (g : I → Fin (k+1) → ℤ) (T : Matrix (Fin (k+1)) (Fin (k+1)) ℤ)
    (z₀ l U : I → ℤ) (m b : ℤ) (hm : 0≤m)
    (hlo : ∀ i, 0≤z₀ i+l i) (hhi : ∀ i, z₀ i+l i+1≤U i)
    (hker : ∀ c a v, marginal (lab c) (fun i => g i a) v=0)
    (R : Fin (k+1) → Fin (k+1) → ℤ)
    (hR : ∀ a, StripeGrid (projected g T) (restrictedLower g T l b) (R a 0) (Fin.tail (R a)))
    (w : Fin (k+1) → ℕ) (hp : ∀ i, 0<w i) (hg : Nat.setGcd (Set.range w)=1)
    (W : ℕ) (hW : ∀ i, w i≤W) (Δ h j₀ : ℤ) (hh : 0<h)
    (hj : 2≤j₀) (hdim : (k : ℤ)≤j₀) (hScale : h*(W:ℤ)≤Δ) (hΔ : 2*j₀+2≤Δ)
    (hd : ∀ i, R i 0=h*(w i : ℤ))
    (hdet : (Matrix.of (fun c i => R i c) : Matrix (Fin (k+1)) (Fin (k+1)) ℤ).det ≠ 0)
    (hsharp : (Δ-1)*(Δ-2)≤m) :
    ∃ z : I → ℤ, (∀ i, 0≤z i ∧ z i≤m*U i) ∧
      ∀ c v, marginal (lab c) z v=m*marginal (lab c) z₀ v := by
  obtain ⟨q,hq⟩ := normalized_coin_large_determinant_grid (projected g T)
    (restrictedLower g T l b) R hR w hp hg W hW Δ h j₀ m hh hj hdim hScale hΔ hd hdet hsharp
  exact actual_capped_marginal_facet_lift lab g T z₀ l U m b hm hlo hhi hker q hq

#print axioms shortest_residue_path_bound
#print axioms normalized_coin_conductor
#print axioms normalized_integer_coin_conductor
#print axioms normalized_coin_large_determinant_grid
#print axioms actual_capped_marginal_large_determinant_grid

end D5.S3.Combinatorics.Probability.CategoricalNormalizedCoinConductor
