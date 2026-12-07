/- GID: D5/S3/Combinatorics/SpectralGraph/SuilODistanceSpectrum/Refutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/SuilODistanceSpectrum/Refutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/SpectralGraph/SuilODistanceSpectrum/Refutation.claim; result=D5/S3/Combinatorics/SpectralGraph/SuilODistanceSpectrum/Refutation.result; claim=D5/S3/Combinatorics/SpectralGraph/SuilODistanceSpectrum/Refutation.claim
   digest: A finite connected graph beyond the two examples in Suil O's Section 4. -/

module

import all D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum.AffineLayers
import all D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum.CubeMetric
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.NormNum
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-! # A finite connected graph beyond the two examples in Suil O's Section 4 -/

namespace D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum.Constants

def d : ℤ := 256
def L : ℤ := d * (d - 1)
def a : ℤ := 2 ^ 44
def b : ℤ := 255
def z : ℤ := 2 ^ 160 - 65 * 2 ^ 122 + 5 * 256
def n : ℤ := (d * a ^ 2 + b ^ 2) * z
def T : ℤ := (d + 1) * a * b * z
def u : ℤ := (d + 1) * b ^ 2 * z
def X : ℤ := (2 ^ 256 - n) / L
def Y : ℤ := (T / (d - 1) - 16 * X) / 4
def Z : ℤ := (-u - 128 * Y) / 16
def k122 : ℤ := (Z - Y) / 2
def k120 : ℤ := X - Z
def k118 : ℤ := (Z + Y) / 2

theorem moments :
    L * (k122 + k120 + k118) = 2 ^ 256 - n ∧
    L * (12 * k122 + 16 * k120 + 20 * k118) = d * T ∧
    L * ((12 ^ 2 - d) * k122 + (16 ^ 2 - d) * k120 + (20 ^ 2 - d) * k118) =
      -L * u ∧
    d * (-T) ^ 2 = (d * n + (n - u)) * u := by decide

theorem signs_and_bounds :
    257 < n ∧ u < n ∧ 0 < T ∧
    0 < k122 ∧ 0 < k120 ∧ 0 < k118 ∧
    L * (k122 + k120 + k118) < 2 ^ 225 := by decide

def layerNumerator (w : ℕ) : ℤ :=
  (256 : ℕ).choose w + 255 * (-1 : ℤ) ^ (w / 2) * (128 : ℕ).choose (w / 2)

set_option maxRecDepth 4096 in
theorem capacities :
    256 * (L * k122 + (L - 1) * 2 ^ 128) < layerNumerator 122 ∧
    256 * (L * k120 + (L - 1) * 2 ^ 128) < layerNumerator 120 ∧
    256 * (L * k118 + (L - 1) * 2 ^ 128) < layerNumerator 118 := by
  simp only [layerNumerator, Nat.choose_eq_descFactorial_div_factorial]
  decide

end D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum.Constants

open Finset Matrix Polynomial

namespace D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum

structure AffineLayer (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (w : ℕ) (k : ℤ) where
  words : Finset (F → Bool)
  weight : ∀ x ∈ words, (support x).card = w
  code : ∀ x ∈ words, x ∈ extendedCode
  invariant : ∀ (a : Fˣ) (b : F) (x : F → Bool), x ∘ affinePerm a b ∈ words ↔ x ∈ words
  card_eq : (words.card : ℤ) = Constants.L * k

def Counterexample : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
    G.Connected ∧ 257 < Fintype.card V ∧
    ∃ c : ℝ, 0 < c ∧
      (realDistanceMatrix G).charpoly =
        X ^ (Fintype.card V - 257) * ((X + C c) ^ 256 * (X - C (256 * c))) ∧
      spectrum ℝ (realDistanceMatrix G) = {0, -c, 256 * c} ∧
      ∃ x y : V, transmission G x ≠ transmission G y

set_option maxRecDepth 4096 in
theorem counterexample_of_layers
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (hF : Fintype.card F = 256)
    (A : AffineLayer F 122 Constants.k122) (B : AffineLayer F 120 Constants.k120)
    (C₀ : AffineLayer F 118 Constants.k118) :
    Counterexample := by
  classical
  let deleted := (A.words ∪ B.words) ∪ C₀.words
  let S : Set (F → Bool) := deleted
  let V := survivors S
  let fV : Fintype V := Fintype.ofFinite {x : F → Bool // x ∉ S}
  let : DecidableEq V := Classical.decEq V
  let n : ℝ := (Constants.n : ℤ)
  let t : ℝ := (-Constants.T : ℤ)
  let u : ℝ := (Constants.u : ℤ)
  have hAB : Disjoint A.words B.words := Finset.disjoint_left.mpr fun {_} hx hy => by
    have h := A.weight _ hx
    have h' := B.weight _ hy
    omega
  have hAC : Disjoint A.words C₀.words := Finset.disjoint_left.mpr fun {_} hx hy => by
    have h := A.weight _ hx
    have h' := C₀.weight _ hy
    omega
  have hBC : Disjoint B.words C₀.words := Finset.disjoint_left.mpr fun {_} hx hy => by
    have h := B.weight _ hx
    have h' := C₀.weight _ hy
    omega
  have hABC : Disjoint (A.words ∪ B.words) C₀.words := disjoint_union_left.mpr ⟨hAC, hBC⟩
  have hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 3 ≤ hammingDist x y := by
    have hsub : ∀ x ∈ S, x ∈ extendedCode := by
      intro x hx
      change x ∈ deleted at hx
      rcases mem_union.mp hx with hab | hc
      · rcases mem_union.mp hab with ha | hb
        · exact A.code x ha
        · exact B.code x hb
      · exact C₀.code x hc
    intro x hx y hy hxy
    exact le_trans (by decide) (extendedCode_separated x (hsub x hx) y (hsub y hy) hxy)
  have hsubmem (x : F → Bool) :
      x ∈ (univ \ deleted) ↔ x ∉ S := by simp [S]
  have hcubecard : Fintype.card (F → Bool) = 2 ^ 256 := by
    rw [Fintype.card_fun, hF]
    rfl
  have hcardInt : (Fintype.card V : ℤ) = Constants.n := by
    have h : Fintype.card V = (univ \ deleted).card :=
      @Fintype.card_of_subtype _ _ (univ \ deleted) hsubmem fV
    have hdel : (deleted.card : ℤ) = 2 ^ 256 - Constants.n := by
      dsimp [deleted]
      rw [card_union_of_disjoint hABC, card_union_of_disjoint hAB]
      push_cast
      rw [A.card_eq, B.card_eq, C₀.card_eq, ← mul_add, ← mul_add, Constants.moments.1]
      rfl
    have hsum := card_sdiff_add_card_eq_card (subset_univ deleted)
    rw [← h, card_univ, hcubecard] at hsum
    have hi : (Fintype.card V : ℤ) + (deleted.card : ℤ) = (2 : ℤ) ^ 256 := by
      exact_mod_cast hsum
    rw [hdel] at hi
    linear_combination hi
  have hcardReal : (Fintype.card V : ℝ) = n := by
    dsimp [n]
    exact_mod_cast hcardInt
  have hc : 257 < Fintype.card V := by
    have hh : (257 : ℤ) < (Fintype.card V : ℤ) := hcardInt.symm ▸ Constants.signs_and_bounds.1
    exact_mod_cast hh
  have hparts (f : (F → Bool) → ℝ) :
      (∑ x : V, f x.val) + (∑ x ∈ A.words, f x) + (∑ x ∈ B.words, f x) +
        (∑ x ∈ C₀.words, f x) = ∑ x, f x := by
    have h := Finset.sum_sdiff (f := f) (subset_univ deleted)
    rw [Finset.sum_subtype (univ \ deleted) hsubmem f] at h
    change (∑ x : V, f x.val) + _ = _ at h
    dsimp [deleted] at h
    rw [Finset.sum_union hABC, Finset.sum_union hAB] at h
    simpa only [add_assoc] using h
  have layer (w : ℕ) (k : ℤ) (layer : AffineLayer F w k) :=
    uniform_layer_moments layer.words w layer.weight
      (fun i j i' j' h₁ h₂ => by
        obtain ⟨a, b, h₃, h₄⟩ := affine_two_transitive h₁ h₂
        exact ⟨affinePerm a b, h₃, h₄, layer.invariant a b⟩) (by omega)
  have hA := layer _ _ A
  have hB := layer _ _ B
  have hC := layer _ _ C₀
  have hsizeA : (A.words.card : ℝ) = (Constants.L * Constants.k122 : ℤ) := by exact_mod_cast A.card_eq
  have hsizeB : (B.words.card : ℝ) = (Constants.L * Constants.k120 : ℤ) := by exact_mod_cast B.card_eq
  have hsizeC : (C₀.words.card : ℝ) = (Constants.L * Constants.k118 : ℤ) := by exact_mod_cast C₀.card_eq
  have hcol : ∀ i, ∑ x : V, cubeSigns S x i = t := by
    intro i
    have hh := hparts (fun x => sign (x i))
    rw [full_column_zero] at hh
    have ha := hA.1 i
    have hb := hB.1 i
    have hc' := hC.1 i
    rw [hF, hsizeA] at ha
    rw [hF, hsizeB] at hb
    rw [hF, hsizeC] at hc'
    have hm := congrArg (Int.cast (R := ℝ)) Constants.moments.2.1
    push_cast at hm ha hb hc'
    norm_num [Constants.d] at hm ha hb hc'
    change (∑ x : V, sign (x.val i)) = _
    dsimp [t]
    push_cast
    linarith only [hh, ha, hb, hc', hm]
  have hgram : ∀ i j, ∑ x : V, cubeSigns S x i * cubeSigns S x j =
      (if i = j then (Fintype.card V : ℝ) - u else 0) + u := by
    intro i j
    change (∑ x : V, sign (x.val i) * sign (x.val j)) = _
    by_cases h : i = j
    · subst j
      simp [sign_sq]
    · rw [ite_eq_right h, zero_add]
      have hh := hparts (fun x => sign (x i) * sign (x j))
      rw [full_pair_zero h] at hh
      have ha := hA.2 i j h
      have hb := hB.2 i j h
      have hc' := hC.2 i j h
      rw [hF, hsizeA] at ha
      rw [hF, hsizeB] at hb
      rw [hF, hsizeC] at hc'
      have hm := congrArg (Int.cast (R := ℝ)) Constants.moments.2.2.1
      push_cast at hm ha hb hc'
      norm_num [Constants.L, Constants.d] at hm ha hb hc'
      dsimp [u]
      linarith only [hh, ha, hb, hc', hm]
  have hrel : (Fintype.card F : ℝ) * t ^ 2 =
      ((Fintype.card F : ℝ) * Fintype.card V + ((Fintype.card V : ℝ) - u)) * u := by
    rw [hF, hcardReal]
    dsimp [t, n, u]
    have hh := congrArg (Int.cast (R := ℝ)) Constants.moments.2.2.2
    push_cast at hh
    simpa only [Constants.d, Int.cast_ofNat, Int.cast_pow, Int.cast_sub, Int.cast_neg] using hh
  have hpos : u < (Fintype.card V : ℝ) := by
    rw [hcardReal]
    dsimp [u, n]
    exact_mod_cast Constants.signs_and_bounds.2.1
  have ht : t ≠ 0 := by
    dsimp [t]
    exact_mod_cast (neg_ne_zero.mpr Constants.signs_and_bounds.2.2.1.ne')
  let x : F → Bool := fun _ => false
  let y : F → Bool := fun i => decide (i = 0)
  have hwx : (support x).card = 0 := by simp [support, x]
  have hwy : (support y).card = 1 := by
    have hy : support y = {0} := by ext i; simp [support, y]
    rw [hy, card_singleton]
  have hsurvive (f : F → Bool) (hf : (support f).card < 118) : f ∉ S := by
    intro h
    change f ∈ deleted at h
    rcases mem_union.mp h with hab | hC'
    · rcases mem_union.mp hab with hA' | hB'
      · have := A.weight f hA'
        omega
      · have := B.weight f hB'
        omega
    · have := C₀.weight f hC'
      omega
  let vx : V := ⟨x, hsurvive x (by omega)⟩
  let vy : V := ⟨y, hsurvive y (by omega)⟩
  let : Nonempty V := ⟨vx⟩
  have hxy : (∑ i, cubeSigns S vx i) ≠ ∑ i, cubeSigns S vy i := by
    change (∑ i, sign (x i)) ≠ ∑ i, sign (y i)
    rw [rowSign_weight, rowSign_weight, hwx, hwy]
    push_cast
    linarith
  have hc' : Fintype.card F + 1 < Fintype.card (survivors S) := by
    rw [hF]
    exact hc
  obtain ⟨hg, hpoly, hspec, htran⟩ := survivingCube_exact S hsep t u hcol hgram hrel hpos
      hc' (by omega) ht vx vy hxy
  refine ⟨V, inferInstance, inferInstance, survivingCube S, hg, hc, ((Fintype.card V : ℝ) - u) / 2,
    by positivity, ?_, ?_, vx, vy, htran⟩
  · simpa only [hF, Nat.reduceAdd, Nat.cast_ofNat] using hpoly
  · simpa only [hF, Nat.cast_ofNat] using hspec

end D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum

namespace D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum

abbrev Field256 := GaloisField 2 8

theorem card_field256 : Nat.card Field256 = 256 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact GaloisField.card 2 8 (by decide)

@[instance_reducible] noncomputable def field256Fintype : Fintype Field256 := Fintype.ofFinite Field256

open scoped Classical in
theorem field256_fintype_card : @Fintype.card Field256 field256Fintype = 256 := by
  let _ := field256Fintype
  exact (Nat.card_eq_fintype_card (α := Field256)).symm.trans card_field256

theorem layer_of_free_capacity {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (hF : Fintype.card F = 256) (w : ℕ) (k : ℤ) (hk : 0 ≤ k)
    (hcap : Constants.L * k ≤ ((freeLayer F w).card : ℤ)) :
    Nonempty (AffineLayer F w k) := by
  have hcap' : Fintype.card F * (Fintype.card F - 1) * k.toNat ≤ (freeLayer F w).card := by
    rw [hF]
    have hh : ((256 * 255 : ℕ) : ℤ) * (k.toNat : ℤ) ≤ ((freeLayer F w).card : ℤ) := by
      rw [Int.toNat_of_nonneg hk]
      exact hcap
    exact_mod_cast hh
  obtain ⟨A, hA, hcard, hInv⟩ := select_affine_orbits (freeLayer F w)
    (fun x hx => (mem_freeLayer.mp hx).2.2) (freeLayer_invariant w) k.toNat hcap'
  refine ⟨⟨A, fun x hx => (mem_freeLayer.mp (hA hx)).1,
    fun x hx => (mem_freeLayer.mp (hA hx)).2.1, hInv, ?_⟩⟩
  rw [hF] at hcard
  rw [hcard]
  push_cast
  rw [Int.toNat_of_nonneg hk]
  rfl

open scoped Classical in
theorem counterexample_of_free_capacity
    [Fintype Field256] (hF : Fintype.card Field256 = 256)
    (h122 : Constants.L * Constants.k122 ≤ ((freeLayer Field256 122).card : ℤ))
    (h120 : Constants.L * Constants.k120 ≤ ((freeLayer Field256 120).card : ℤ))
    (h118 : Constants.L * Constants.k118 ≤ ((freeLayer Field256 118).card : ℤ)) :
    Counterexample := by
  obtain ⟨A⟩ := layer_of_free_capacity hF 122 Constants.k122
    Constants.signs_and_bounds.2.2.2.1.le h122
  obtain ⟨B⟩ := layer_of_free_capacity hF 120 Constants.k120
    Constants.signs_and_bounds.2.2.2.2.1.le h120
  obtain ⟨C⟩ := layer_of_free_capacity hF 118 Constants.k118
    Constants.signs_and_bounds.2.2.2.2.2.1.le h118
  exact counterexample_of_layers hF A B C

end D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum

open Finset

namespace D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum

section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

noncomputable def codeLayer (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (w : ℕ) : Finset (F → Bool) := by
  classical
  exact univ.filter (fun x => (support x).card = w ∧ x ∈ extendedCode)

theorem codeLayer_le_free_plus_bad (hF : Fintype.card F = 256) (w : ℕ) :
    (codeLayer F w).card ≤ (freeLayer F w).card + (256 * 255 - 1) * 2 ^ 128 := by
  classical
  let pairs : Finset (Fˣ × F) := univ.erase (1, 0)
  let fixed (p : Fˣ × F) : Finset (F → Bool) :=
    univ.filter (fun x => x ∘ affinePerm p.1 p.2 = x)
  let bad := pairs.biUnion fixed
  have hpairs : pairs.card = 256 * 255 - 1 := by
    dsimp [pairs]
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_prod, Fintype.card_units, hF]
  have hbnd : bad.card ≤ (256 * 255 - 1) * 2 ^ 128 := by
    calc
      _ ≤ ∑ p ∈ pairs, (fixed p).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ pairs, 2 ^ 128 := by
        apply Finset.sum_le_sum
        intro p hp
        have hne : p ≠ (1, 0) := (mem_erase.mp hp).1
        have hf (x y : F) (hx : affinePerm p.1 p.2 x = x) (hy : affinePerm p.1 p.2 y = y) :
            x = y := by
          by_contra hh
          have ⟨ha, hb⟩ := affine_two_fixed hh hx hy
          exact hne (Prod.ext ha hb)
        have hh := card_fixed_words_le (affinePerm p.1 p.2) hf (by rw [hF]; decide)
        rw [hF] at hh
        let fe : Fintype {x : F → Bool // x ∘ affinePerm p.1 p.2 = x} :=
          Fintype.ofFinite _
        have hfe : Nat.card {x : F → Bool // x ∘ affinePerm p.1 p.2 = x} = (fixed p).card :=
          (@Nat.card_eq_fintype_card _ fe).trans
            (@Fintype.card_of_subtype _ _ (fixed p) (by simp [fixed]) fe)
        rw [hfe] at hh
        exact hh
      _ = _ := by simp [hpairs, Nat.mul_comm]
  have hsub : codeLayer F w ⊆ freeLayer F w ∪ bad := by
    intro x hx
    have hx' : (support x).card = w ∧ x ∈ extendedCode := by simpa [codeLayer] using hx
    by_cases hfree : FreeAffineWord x
    · exact mem_union_left _ (mem_freeLayer.mpr ⟨hx'.1,hx'.2,hfree⟩)
    · apply mem_union_right
      simp only [FreeAffineWord, not_forall] at hfree
      obtain ⟨a,b,hfix,hne⟩ := hfree
      apply mem_biUnion.mpr
      refine ⟨(a,b), ?_, ?_⟩
      · exact mem_erase.mpr ⟨fun h => hne ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, mem_univ _⟩
      · simp [fixed, hfix]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hbnd _))

end

open scoped Classical in
theorem counterexample_of_codeLayer_count
    [Fintype Field256] (hF : Fintype.card Field256 = 256)
    (hcount : ∀ w ∈ ({122, 120, 118} : Finset ℕ),
      256 * ((codeLayer Field256 w).card : ℤ) = Constants.layerNumerator w) :
    Counterexample := by
  have hc (w : ℕ) (k : ℤ) (hw : w ∈ ({122, 120, 118} : Finset ℕ))
      (hcap : 256 * (Constants.L * k + (Constants.L - 1) * 2 ^ 128) <
        Constants.layerNumerator w) :
      Constants.L * k ≤ ((freeLayer Field256 w).card : ℤ) := by
    have hb := codeLayer_le_free_plus_bad hF w
    have hb' : ((codeLayer Field256 w).card : ℤ) ≤ ((freeLayer Field256 w).card : ℤ) +
        (Constants.L - 1) * 2 ^ 128 := by
      norm_num [Constants.L, Constants.d] at hb ⊢
      exact_mod_cast hb
    rw [← hcount w hw] at hcap
    linarith only [hcap, hb']
  exact counterexample_of_free_capacity hF
    (hc 122 _ (by simp) Constants.capacities.1)
    (hc 120 _ (by simp) Constants.capacities.2.1)
    (hc 118 _ (by simp) Constants.capacities.2.2)

end D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum

open Finset Polynomial

namespace D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum

theorem codeLayer_card_subsets {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (w : ℕ) (hw : Even w) :
    (codeLayer F w).card =
      (((univ : Finset F).powersetCard w).filter fun t => ∑ a ∈ t, a = 0).card := by
  classical
  let e : (F → Bool) ≃ Finset F :=
    { toFun := support
      invFun := fun s i => decide (i ∈ s)
      left_inv := fun x => by
        funext i
        cases h : x i <;> simp [support, h]
      right_inv := fun s => by ext i; simp [support] }
  let T := ((univ : Finset F).powersetCard w).filter fun t => ∑ a ∈ t, a = 0
  have h (x : F → Bool) : x ∈ codeLayer F w ↔ e x ∈ T := by
    change x ∈ codeLayer F w ↔ support x ∈ T
    simp only [codeLayer, mem_filter, mem_univ, true_and, T, mem_powersetCard, subset_univ]
    change ((support x).card = w ∧ Even (support x).card ∧ (∑ i ∈ support x, i) = 0) ↔ _
    constructor
    · rintro ⟨hcard, _, hsum⟩
      exact ⟨hcard, hsum⟩
    · rintro ⟨hcard, hsum⟩
      exact ⟨hcard, hcard.symm ▸ hw, hsum⟩
  have he := Equiv.subtypeEquiv e h
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr he

end D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum

open Finset Polynomial

namespace D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum

def binarySign (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

theorem binarySign_add (a b : ZMod 2) :
    binarySign (a + b) = binarySign a * binarySign b := by
  have h : ∀ a b : ZMod 2, binarySign (a + b) = binarySign a * binarySign b := by decide
  exact h a b

theorem binarySign_one : binarySign 1 = -1 := by decide

theorem sign_fibers {F : Type} [Fintype F] (hF : Fintype.card F = 256)
    (χ : F → ℤ) (hsign : ∀ x, χ x = 1 ∨ χ x = -1) (hcancel : ∑ x, χ x = 0) :
    (univ.filter fun x => χ x = 1).card = 128 ∧
      (univ.filter fun x => χ x ≠ 1).card = 128 := by
  let p := (univ.filter fun x => χ x = 1).card
  let n := (univ.filter fun x => χ x ≠ 1).card
  have hcard : p + n = 256 :=
    (Finset.card_filter_add_card_filter_not (s := univ) (fun x => χ x = 1)).trans
      (Finset.card_univ.trans hF)
  have hsum : (∑ x, χ x) = (p : ℤ) - (n : ℤ) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun x => χ x = 1)]
    have hp : (∑ x ∈ univ.filter (fun x => χ x = 1), χ x) = p := by
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) (fun x hx => (mem_filter.mp hx).2)]
      simp [p]
    have hn : (∑ x ∈ univ.filter (fun x => χ x ≠ 1), χ x) = -(n : ℤ) := by
      rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℤ))
        (fun x hx => (hsign x).resolve_left (mem_filter.mp hx).2)]
      simp [n]
    rw [hp, hn, sub_eq_add_neg]
  rw [hcancel] at hsum
  change p = 128 ∧ n = 128
  omega

open scoped Classical in
theorem field256_codeLayer_count [Fintype Field256]
    (hF : Fintype.card Field256 = 256) (w : ℕ) (hw : Even w) :
    256 * ((codeLayer Field256 w).card : ℤ) = Constants.layerNumerator w := by
  classical
  let basis := Module.finBasisOfFinrankEq (R := ZMod 2) (M := Field256)
    (GaloisField.finrank 2 (n := 8) (by decide))
  let index : Fin 8 := 0
  let coordinate := basis.coord index
  let χ (x : Field256) := binarySign (coordinate x)
  have hχ (x y : Field256) : χ (x + y) = χ x * χ y := by
    dsimp only [χ]
    rw [map_add, binarySign_add]
  have hzero : χ 0 = 1 := by simp [χ, binarySign]
  have hsign (x : Field256) : χ x = 1 ∨ χ x = -1 := by
    unfold χ binarySign
    split <;> simp
  have hflip : χ (basis index) = -1 := by
    change binarySign (basis.coord index (basis index)) = -1
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
    exact binarySign_one
  have hcancel : ∑ x, χ x = 0 := by
    have h := Equiv.sum_comp (Equiv.addRight (basis index)) χ
    change (∑ x, χ (x + basis index)) = ∑ x, χ x at h
    simp_rw [hχ, hflip, mul_neg_one, Finset.sum_neg_distrib] at h
    omega
  obtain ⟨hpos, hneg⟩ := sign_fibers hF χ hsign hcancel
  let P (b : Field256) := ∏ x : Field256, (1 + C (χ (b * x)) * X : ℤ[X])
  have hcount := character_count_indicator χ hχ hzero hcancel univ w
  change (∑ b : Field256, (P b).coeff w) = _ at hcount
  rw [← codeLayer_card_subsets (F := Field256) w hw, hF] at hcount
  have hPzero : P 0 = (1 + X) ^ 256 := by
    simp [P, hzero, hF]
  have hPnonzero (b : Field256) (hb : b ≠ 0) : P b = (1 - X ^ 2) ^ 128 := by
    calc
      P b = ∏ x : Field256, (1 + C (χ x) * X : ℤ[X]) :=
        Equiv.prod_comp (Equiv.mulLeft₀ b hb) (fun x => 1 + C (χ x) * X)
      _ = _ := balanced_sign_product χ 128 hsign hpos hneg
  have hsplit : (∑ b : Field256, (P b).coeff w) =
      ((P 0).coeff w) + ∑ b ∈ (univ : Finset Field256).erase 0, (P b).coeff w := by
    rw [add_comm, Finset.sum_erase_add _ _ (mem_univ _)]
  have hrest : (∑ b ∈ (univ : Finset Field256).erase 0, (P b).coeff w) =
      255 * (((1 - X ^ 2 : ℤ[X]) ^ 128).coeff w) := by
    rw [Finset.sum_congr rfl
      (g := fun _ => ((1 - X ^ 2 : ℤ[X]) ^ 128).coeff w)
      (fun b hb => by rw [hPnonzero b (mem_erase.mp hb).1])]
    simp [Finset.card_erase_of_mem (mem_univ _), hF]
  have hweight : 2 * (w / 2) = w := by
    obtain ⟨k, hk⟩ := hw
    omega
  have hevenCoeff : ((1 - X ^ 2 : ℤ[X]) ^ 128).coeff w =
      (-1 : ℤ) ^ (w / 2) * (128 : ℕ).choose (w / 2) := by
    nth_rw 1 [← hweight]
    exact coeff_one_sub_X_sq_pow 128 (w / 2)
  rw [hsplit, hPzero, hrest, coeff_one_add_X_pow, hevenCoeff] at hcount
  simpa [Constants.layerNumerator, mul_assoc] using hcount.symm

theorem section4_counterexample : Counterexample := by
  let _ := field256Fintype
  apply counterexample_of_codeLayer_count field256_fintype_card
  intro w hw
  apply field256_codeLayer_count field256_fintype_card
  simp only [mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl | rfl <;> decide

end D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum

namespace D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum

open Matrix

open scoped Classical in
noncomputable def seidelSwitch {V : Type} (G : SimpleGraph V) (part : V → Prop) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y =>
    if part x ↔ part y then G.Adj x y else ¬ G.Adj x y

def gridGraph : SimpleGraph (Fin 6 × Fin 6) :=
  SimpleGraph.fromRel fun x y => x.1 = y.1 ∨ x.2 = y.2

abbrev TriangleVertex := {p : Fin 11 × Fin 11 // p.1 < p.2}

def triangularGraph : SimpleGraph TriangleVertex :=
  SimpleGraph.fromRel fun x y =>
    x.val.1 = y.val.1 ∨ x.val.1 = y.val.2 ∨ x.val.2 = y.val.1 ∨ x.val.2 = y.val.2

noncomputable def graph36 : SimpleGraph (Fin 6 × Fin 6) :=
  seidelSwitch gridGraph fun x => x.2 = 0

noncomputable def graph55 : SimpleGraph TriangleVertex :=
  seidelSwitch triangularGraph fun x => x.val.1 = 0 ∨ x.val.2 = 0

/-- The proposed classification of finite connected graphs with a zero middle distance
eigenvalue and unequal transmissions, as stated in Section 4. -/
public def claim : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected →
    (∃ a b : ℝ, a < 0 ∧ 0 < b ∧ spectrum ℝ (realDistanceMatrix G) = {0, a, b}) →
    (∃ x y : V, transmission G x ≠ transmission G y) →
    Nonempty (G ≃g graph36) ∨ Nonempty (G ≃g graph55)

/-- The surviving cube gives a counterexample to the Section 4 classification. -/
public theorem result : ¬ claim := by
  intro classify
  obtain ⟨V, fintypeV, decEqV, G, hG, horder, c, hc, _, hspectrum, htransmission⟩ :=
    section4_counterexample
  let := fintypeV
  let := decEqV
  rcases classify V G hG ⟨-c, 256 * c, neg_lt_zero.mpr hc, by positivity, hspectrum⟩
      htransmission with h36 | h55
  · obtain ⟨iso⟩ := h36
    have hcard : Fintype.card V = 36 := iso.card_eq.trans (by decide)
    omega
  · obtain ⟨iso⟩ := h55
    have hcard : Fintype.card V = 55 := iso.card_eq.trans (by decide)
    omega

end D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum
