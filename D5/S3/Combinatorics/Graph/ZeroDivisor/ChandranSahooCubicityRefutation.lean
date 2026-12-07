/- GID: D5/S3/Combinatorics/Graph/ZeroDivisor/ChandranSahooCubicityRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/ZeroDivisor/ChandranSahooCubicityRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Basic]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/ZeroDivisor/ChandranSahooCubicityRefutation.claim; result=D5/S3/Combinatorics/Graph/ZeroDivisor/ChandranSahooCubicityRefutation.result; claim=D5/S3/Combinatorics/Graph/ZeroDivisor/ChandranSahooCubicityRefutation.claim
   digest: An induced complete multipartite family refutes the uniform cubicity upper bound. -/

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Refutation of the proposed eventual cubicity upper bound in Question 3.1 of
Chandran and Sahoo, *Boxicity of Zero Divisor Graphs*, arXiv:2505.12376v1. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.ZeroDivisor.ChandranSahooCubicityRefutation

universe u

open scoped BigOperators

abbrev Vertex (N : ℕ) :=
  {x : ZMod N // x ≠ 0 ∧ ∃ y : ZMod N, y ≠ 0 ∧ x * y = 0}

/-- The graph on nonzero zero divisors of `ZMod N`. -/
def zeroDivisorGraph (N : ℕ) : SimpleGraph (Vertex N) where
  Adj u v := u ≠ v ∧ u.val * v.val = 0
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [mul_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {a : ℕ}

def P (p : Fin a → ℕ) : ℕ := ∏ i, p i

def b (p : Fin a → ℕ) (i : Fin a) : ℕ := ∏ j ∈ Finset.univ.erase i, p j

def x (p : Fin a → ℕ) (i : Fin a) (t : Fin (P p)) : ℕ := P p * b p i + P p ^ 2 * t

private theorem b_mul (p : Fin a → ℕ) (i : Fin a) : b p i * p i = P p :=
  Finset.prod_erase_mul _ _ (Finset.mem_univ i)

private theorem two_pow_le_P (p : Fin a → ℕ) (hp : ∀ i, (p i).Prime) : 2 ^ a ≤ P p := by
  simpa [P] using
    (Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin a => 2)
      (g := p) (fun _ _ => Nat.zero_le _) (fun i _ => (hp i).two_le))

private theorem P_pos (p : Fin a → ℕ) (hp : ∀ i, (p i).Prime) : 0 < P p :=
  Finset.prod_pos fun i _ => (hp i).pos

private theorem primeFactors_card (p : Fin a → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) : (P p ^ 3).primeFactors.card = a := by
  rw [Nat.primeFactors_pow _ (by decide : 3 ≠ 0)]
  have factors : (P p).primeFactors = Finset.univ.image p := by
    ext q
    rw [Nat.mem_primeFactors_of_ne_zero (P_pos p hp).ne', Finset.mem_image]
    constructor
    · rintro ⟨hq, hd⟩
      obtain ⟨i, hi, hdiv⟩ := ((Nat.prime_iff.mp hq).dvd_finsetProd_iff p).mp hd
      exact ⟨i, hi, ((Nat.prime_dvd_prime_iff_eq hq (hp i)).mp hdiv).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hp i, Finset.dvd_prod_of_mem p hi⟩
  rw [factors, Finset.card_image_of_injective _ hinj]
  simp

private theorem b_pos (p : Fin a → ℕ) (hp : ∀ i, (p i).Prime) (i : Fin a) :
    0 < b p i :=
  Finset.prod_pos fun j _ => (hp j).pos

private theorem residue_bounds (p : Fin a → ℕ) (hp : ∀ i, (p i).Prime)
    (i : Fin a) (t : Fin (P p)) : 0 < x p i t ∧ x p i t < P p ^ 3 := by
  have hP := P_pos p hp
  have hb : b p i < P p := by
    simpa only [mul_one, b_mul] using
      (Nat.mul_lt_mul_of_pos_left (hp i).one_lt (b_pos p hp i))
  refine ⟨lt_of_lt_of_le (Nat.mul_pos hP (b_pos p hp i)) (Nat.le_add_right ..), ?_⟩
  calc
    x p i t < P p ^ 2 + P p ^ 2 * t := by
      unfold x
      rw [pow_two]
      exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hb hP) _
    _ = P p ^ 2 * (t.val + 1) := by ring
    _ ≤ P p ^ 2 * P p := Nat.mul_le_mul_left _ t.isLt
    _ = P p ^ 3 := by ring

private theorem cast_ne_zero_of_bounds {z N : ℕ} (hz : 0 < z) (hN : z < N) :
    (z : ZMod N) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hN, ZMod.val_zero] at hv
  exact hz.ne' hv

private theorem annihilator (p : Fin a → ℕ) (hp : ∀ i, (p i).Prime)
    (i : Fin a) (t : Fin (P p)) :
    (↑(P p ^ 2) : ZMod (P p ^ 3)) ≠ 0 ∧
      (↑(x p i t) : ZMod (P p ^ 3)) * ↑(P p ^ 2) = 0 := by
  have hP : 1 < P p := lt_of_lt_of_le (hp i).one_lt
    (Nat.le_of_dvd (P_pos p hp) (Finset.dvd_prod_of_mem p (Finset.mem_univ i)))
  refine ⟨cast_ne_zero_of_bounds (pow_pos (P_pos p hp) _) ?_, ?_⟩
  · calc
      P p ^ 2 = P p ^ 2 * 1 := (mul_one _).symm
      _ < P p ^ 2 * P p := Nat.mul_lt_mul_of_pos_left hP (pow_pos (P_pos p hp) _)
      _ = P p ^ 3 := by ring
  · rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact ⟨b p i + P p * t, by unfold x; ring⟩

private theorem product_eq_zero_iff (p : Fin a → ℕ) (hp : ∀ i, (p i).Prime)
    (i j : Fin a) (t u : Fin (P p)) :
    (↑(x p i t) : ZMod (P p ^ 3)) * ↑(x p j u) = 0 ↔
      P p ∣ (b p i + P p * t) * (b p j + P p * u) := by
  have modulus : P p ^ 3 = P p ^ 2 * P p := by ring
  have product : x p i t * x p j u =
      P p ^ 2 * ((b p i + P p * t) * (b p j + P p * u)) := by unfold x; ring
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, product, modulus]
  exact mul_dvd_mul_iff_left (pow_ne_zero _ (P_pos p hp).ne')

private theorem within_mul_ne_zero (p : Fin a → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (i : Fin a) (t u : Fin (P p)) :
    (↑(x p i t) : ZMod (P p ^ 3)) * ↑(x p i u) ≠ 0 := by
  have hb : ¬p i ∣ b p i := (Nat.prime_iff.mp (hp i)).not_dvd_finsetProd fun j hj hd =>
    (Finset.mem_erase.mp hj).1 (hinj ((Nat.prime_dvd_prime_iff_eq (hp i) (hp j)).mp hd)).symm
  have hd : p i ∣ P p := Finset.dvd_prod_of_mem p (Finset.mem_univ i)
  have hterm (v : Fin (P p)) : ¬p i ∣ b p i + P p * v := by
    intro h
    exact hb ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hd v.val)).mpr h)
  intro h
  exact (hp i).not_dvd_mul (hterm t) (hterm u)
    (hd.trans ((product_eq_zero_iff p hp i i t u).mp h))

private theorem cross_mul_eq_zero (p : Fin a → ℕ) (hp : ∀ i, (p i).Prime)
    {i j : Fin a} (hij : i ≠ j) (t u : Fin (P p)) :
    (↑(x p i t) : ZMod (P p ^ 3)) * ↑(x p j u) = 0 := by
  have hpij : p i ∣ b p j := Finset.dvd_prod_of_mem p (by simp [hij])
  have hb : P p ∣ b p i * b p j := by
    rw [← b_mul p i]
    exact mul_dvd_mul_left _ hpij
  apply (product_eq_zero_iff p hp i j t u).mpr
  rw [show (b p i + P p * t) * (b p j + P p * u) =
    b p i * b p j + P p * (b p i * u + t * (b p j + P p * u)) by ring]
  exact dvd_add hb (dvd_mul_right _ _)

/-- The specified residues induce a complete multipartite graph. -/
private theorem induced_multipartite (p : Fin a → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) :
    ∃ f : Fin a × Fin (P p) ↪ Vertex (P p ^ 3),
      (∀ i t, (f (i, t)).val = (↑(x p i t) : ZMod (P p ^ 3))) ∧
      (∀ u v, (zeroDivisorGraph (P p ^ 3)).Adj (f u) (f v) ↔ u.1 ≠ v.1) := by
  let vertex (i : Fin a) (t : Fin (P p)) : Vertex (P p ^ 3) :=
    ⟨↑(x p i t), cast_ne_zero_of_bounds (residue_bounds p hp i t).1
        (residue_bounds p hp i t).2,
      ↑(P p ^ 2), (annihilator p hp i t).1, (annihilator p hp i t).2⟩
  let f : Fin a × Fin (P p) → Vertex (P p ^ 3) := fun u => vertex u.1 u.2
  have distinct {i j : Fin a} (hij : i ≠ j) (t u : Fin (P p)) :
      vertex i t ≠ vertex j u := by
    intro h
    have he := congrArg Subtype.val h
    have hz := cross_mul_eq_zero p hp hij t u
    change (↑(x p i t) : ZMod (P p ^ 3)) = ↑(x p j u) at he
    rw [← he] at hz
    exact within_mul_ne_zero p hp hinj i t t hz
  have hf : Function.Injective f := by
    rintro ⟨i, t⟩ ⟨j, u⟩ h
    have hij : i = j := of_not_not (fun hne => distinct hne t u h)
    subst j
    have hv := congrArg (fun v : Vertex (P p ^ 3) => v.val.val) h
    change (↑(x p i t) : ZMod (P p ^ 3)).val =
      (↑(x p i u) : ZMod (P p ^ 3)).val at hv
    rw [ZMod.val_natCast_of_lt (residue_bounds p hp i t).2,
      ZMod.val_natCast_of_lt (residue_bounds p hp i u).2] at hv
    have hmul : P p ^ 2 * t.val = P p ^ 2 * u.val := Nat.add_left_cancel hv
    have htu : t = u := Fin.ext
      (Nat.eq_of_mul_eq_mul_left (pow_pos (P_pos p hp) _) hmul)
    subst u
    rfl
  refine ⟨⟨f, hf⟩, fun _ _ => rfl, ?_⟩
  rintro ⟨i, t⟩ ⟨j, u⟩
  change (vertex i t ≠ vertex j u ∧
    (↑(x p i t) : ZMod (P p ^ 3)) * ↑(x p j u) = 0) ↔ i ≠ j
  constructor
  · rintro ⟨_, hz⟩ rfl
    exact within_mul_ne_zero p hp hinj i t u hz
  · intro hij
    exact ⟨distinct hij t u, cross_mul_eq_zero p hp hij t u⟩

noncomputable def firstPrimes (a : ℕ) (i : Fin a) : ℕ := Nat.nth Nat.Prime i

private theorem firstPrimes_family (a : ℕ) :
    2 ^ a ≤ P (firstPrimes a) ∧
    (P (firstPrimes a) ^ 3).primeFactors.card = a ∧
    ∃ f : Fin a × Fin (P (firstPrimes a)) ↪ Vertex (P (firstPrimes a) ^ 3),
      (∀ i t, (f (i, t)).val = (↑(x (firstPrimes a) i t) : ZMod (P (firstPrimes a) ^ 3))) ∧
      (∀ u v, (zeroDivisorGraph (P (firstPrimes a) ^ 3)).Adj (f u) (f v) ↔ u.1 ≠ v.1) := by
  have hp (i : Fin a) : (firstPrimes a i).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have hinj : Function.Injective (firstPrimes a) :=
    (Nat.nth_injective Nat.infinite_setOfPred_prime).comp Fin.val_injective
  exact ⟨two_pow_le_P _ hp, primeFactors_card _ hp hinj, induced_multipartite _ hp hinj⟩



/-- A normalized unit-cube representation of a complete multipartite graph.
    Each vertex is indexed by its part and its position within that part. -/
private def MultipartiteRepresentation {a P d : ℕ}
    (f : Fin a × Fin P → Fin d → ℝ) : Prop :=
  ∀ u v, u ≠ v →
    (u.1 ≠ v.1 ↔ ∀ k, |f u k - f v k| ≤ 1)

/-- Two pairs with all four cross distances at most one cannot both
    have distance greater than one. -/
private theorem not_two_separated {x y z w : ℝ}
    (hxz : |x - z| ≤ 1) (hxw : |x - w| ≤ 1)
    (hyz : |y - z| ≤ 1) (hyw : |y - w| ≤ 1)
    (hxy : 1 < |x - y|) (hzw : 1 < |z - w|) : False := by
  obtain ⟨hxz₁, hxz₂⟩ := abs_le.mp hxz
  obtain ⟨hxw₁, hxw₂⟩ := abs_le.mp hxw
  obtain ⟨hyz₁, hyz₂⟩ := abs_le.mp hyz
  obtain ⟨hyw₁, hyw₂⟩ := abs_le.mp hyw
  by_cases hxy' : 0 ≤ x - y
  · rw [abs_of_nonneg hxy'] at hxy
    by_cases hzw' : 0 ≤ z - w
    · rw [abs_of_nonneg hzw'] at hzw
      linarith
    · rw [abs_of_neg (lt_of_not_ge hzw')] at hzw
      linarith
  · rw [abs_of_neg (lt_of_not_ge hxy')] at hxy
    by_cases hzw' : 0 ≤ z - w
    · rw [abs_of_nonneg hzw'] at hzw
      linarith
    · rw [abs_of_neg (lt_of_not_ge hzw')] at hzw
      linarith

/-- Points in the same half of a radius-one interval have distance at most one. -/
private theorem same_bin_close {x y r : ℝ}
    (hx : |x - r| ≤ 1) (hy : |y - r| ≤ 1)
    (hbin : (x ≤ r ↔ y ≤ r)) : |x - y| ≤ 1 := by
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
  apply abs_le.mpr
  by_cases h : x ≤ r
  · have h' := hbin.mp h
    constructor <;> linarith
  · have h' : ¬ y ≤ r := fun hy' => h (hbin.mpr hy')
    have hx' := lt_of_not_ge h
    have hy' := lt_of_not_ge h'
    constructor <;> linarith

/-- Every normalized unit-cube representation of the complete a-partite
    graph with P vertices per part satisfies P^a ≤ 2^d. -/
private theorem multipartite_unitCube_bound {a P d : ℕ} (ha : 2 ≤ a)
    (f : Fin a × Fin P → Fin d → ℝ)
    (hf : MultipartiteRepresentation f) : P ^ a ≤ 2 ^ d := by
  classical
  by_cases hP : P = 0
  · subst P
    simp [Nat.zero_pow (by omega : 0 < a)]
  have hcross (i j : Fin a) (hij : i ≠ j) (s t : Fin P) (k : Fin d) :
      |f (i, s) k - f (j, t) k| ≤ 1 :=
    (hf (i, s) (j, t) (fun h => hij (congrArg Prod.fst h))).mp hij k
  let Used (i : Fin a) := {k : Fin d // ∃ s t : Fin P, 1 < |f (i, s) k - f (i, t) k|}
  have unique_part (i j : Fin a) (k : Fin d)
      (hi : ∃ s t : Fin P, 1 < |f (i, s) k - f (i, t) k|)
      (hj : ∃ s t : Fin P, 1 < |f (j, s) k - f (j, t) k|) : i = j := by
    by_contra hij
    obtain ⟨s, t, hs⟩ := hi
    obtain ⟨u, v, hu⟩ := hj
    exact not_two_separated (hcross i j hij s u k) (hcross i j hij s v k)
      (hcross i j hij t u k) (hcross i j hij t v k) hs hu
  let instUsed (i : Fin a) : Fintype (Used i) := Fintype.ofFinite _
  have card_part (i : Fin a) : P ≤ 2 ^ Fintype.card (Used i) := by
    have hother : ∃ j : Fin a, i ≠ j := by
      by_cases hi : i.val = 0
      · refine ⟨⟨1, by omega⟩, ?_⟩
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      · refine ⟨⟨0, by omega⟩, ?_⟩
        intro h
        exact hi (congrArg Fin.val h)
    obtain ⟨j, hij⟩ := hother
    let q : Fin P := ⟨0, Nat.pos_of_ne_zero hP⟩
    let code (s : Fin P) (k : Used i) : Bool := decide (f (i, s) k.val ≤ f (j, q) k.val)
    have hinj : Function.Injective code := by
      intro s t hst
      by_contra hne
      have hv : (i, s) ≠ (i, t) := fun h => hne (congrArg Prod.snd h)
      have hn : ¬ ∀ k, |f (i, s) k - f (i, t) k| ≤ 1 :=
        fun h => (hf (i, s) (i, t) hv).mpr h rfl
      push Not at hn
      obtain ⟨k, hk⟩ := hn
      let ku : Used i := ⟨k, s, t, hk⟩
      have hbit := congrFun hst ku
      have hbin : f (i, s) k ≤ f (j, q) k ↔ f (i, t) k ≤ f (j, q) k := by
        change decide (f (i, s) k ≤ f (j, q) k) =
          decide (f (i, t) k ≤ f (j, q) k) at hbit
        simpa only [decide_eq_decide] using hbit
      exact (not_le_of_gt hk) (same_bin_close
        (hcross i j hij s q k) (hcross i j hij t q k) hbin)
    have hc := Fintype.card_le_of_injective code hinj
    simpa only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] using hc
  let forget (u : Sigma Used) : Fin d := u.2.val
  have hforget : Function.Injective forget := by
    rintro ⟨i, k⟩ ⟨j, l⟩ h
    change k.val = l.val at h
    have hi := k.property
    have hj := l.property
    rw [← h] at hj
    have hij := unique_part i j k.val hi hj
    subst j
    have hkl : k = l := Subtype.ext h
    subst l
    rfl
  have hsum : (∑ i : Fin a, Fintype.card (Used i)) ≤ d := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using
      Fintype.card_le_of_injective forget hforget
  calc
    P ^ a = ∏ _i : Fin a, P := by simp
    _ ≤ ∏ i : Fin a, 2 ^ Fintype.card (Used i) :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i _ => card_part i)
    _ = 2 ^ (∑ i : Fin a, Fintype.card (Used i)) :=
      Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hsum



/-- Real normalized unit-cube representation of a simple graph in dimension d.
    The vertex positions are arbitrary real vectors. Adjacency of distinct
    vertices is exactly intersection of the associated closed unit cubes. -/
def UnitCubeRepresentation {V : Type u} (G : SimpleGraph V) {d : ℕ}
    (f : V → Fin d → ℝ) : Prop :=
  ∀ u v, u ≠ v → (G.Adj u v ↔ ∀ k, |f u k - f v k| ≤ 1)

/-- The first-prime family forces the dimension bound for every representation
    of the full zero-divisor graph, with the exact prime factor count. -/
private theorem firstPrimes_dimension_bound (a : ℕ) (ha : 2 ≤ a) :
    (P (firstPrimes a) ^ 3).primeFactors.card = a ∧
    ∀ (d : ℕ) (f : Vertex (P (firstPrimes a) ^ 3) → Fin d → ℝ),
      UnitCubeRepresentation (zeroDivisorGraph (P (firstPrimes a) ^ 3)) f →
      P (firstPrimes a) ^ a ≤ 2 ^ d := by
  obtain ⟨_, hc, e, _, he⟩ := firstPrimes_family a
  refine ⟨hc, fun d f hf => ?_⟩
  apply multipartite_unitCube_bound ha (f ∘ e)
  intro u v huv
  exact (he u v).symm.trans (hf (e u) (e v) (fun h => huv (e.injective h)))

/-- The ceiling base-two logarithm is within one binary digit of N. -/
private theorem pow_clog_le_twice (N : ℕ) (hN : 0 < N) :
    2 ^ Nat.clog 2 N ≤ 2 * N := by
  by_cases h : N ≤ 1
  · rw [Nat.clog_of_right_le_one h]
    omega
  · have hn : 1 < N := by omega
    have hp := Nat.pow_pred_clog_lt_self (b := 2) (by decide) hn
    have hc := Nat.clog_pos (b := 2) (by decide) hn
    have he : Nat.clog 2 N = (Nat.clog 2 N).pred + 1 :=
      (Nat.succ_pred_eq_of_pos hc).symm
    calc
      2 ^ Nat.clog 2 N = 2 ^ (Nat.clog 2 N).pred * 2 := by
        conv_lhs => rw [he, pow_succ]
      _ ≤ 2 * N := by omega

/-- Arbitrarily large moduli exceed every proposed uniform natural bound,
    for every real unit-cube representation and every dimension. -/
private theorem unbounded_ratio (C N₀ : ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ N₀ ≤ N ∧
      ∀ (d : ℕ) (f : Vertex N → Fin d → ℝ),
        UnitCubeRepresentation (zeroDivisorGraph N) f →
        C * (N.primeFactors.card + Nat.clog 2 N) < d := by
  let a := 5 * C + N₀ + 2
  let Q := P (firstPrimes a)
  have ha : 2 ≤ a := by dsimp [a]; omega
  have hC : 5 * C < a := by dsimp [a]; omega
  obtain ⟨hQ, _, _⟩ := firstPrimes_family a
  change 2 ^ a ≤ Q at hQ
  have hQ2 : 2 ≤ Q := le_trans (by
    calc
      2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)) hQ
  have hcut : N₀ ≤ Q ^ 3 := by
    calc
      N₀ ≤ a := by dsimp [a]; omega
      _ ≤ 2 ^ a := by exact Nat.le_of_lt (Nat.lt_pow_self (by decide))
      _ ≤ Q := hQ
      _ ≤ Q ^ 3 := by
        calc
          Q = Q ^ 1 := by simp
          _ ≤ Q ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hN : 2 ≤ Q ^ 3 := by
    calc
      2 ≤ Q := hQ2
      _ = Q ^ 1 := by simp
      _ ≤ Q ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  refine ⟨Q ^ 3, hN, hcut, ?_⟩
  obtain ⟨hc, hb⟩ := firstPrimes_dimension_bound a ha
  change (Q ^ 3).primeFactors.card = a at hc
  intro d f hf
  rw [hc]
  by_contra h
  have hd : d ≤ C * (a + Nat.clog 2 (Q ^ 3)) := by omega
  have htwice : 2 * Q ^ 3 ≤ Q ^ 4 := by
    rw [pow_succ Q 3, mul_comm (2 : ℕ)]
    exact Nat.mul_le_mul_left _ hQ2
  have hupper : 2 ^ d ≤ Q ^ (5 * C) := calc
    2 ^ d ≤ 2 ^ (C * (a + Nat.clog 2 (Q ^ 3))) :=
      Nat.pow_le_pow_right (by decide) hd
    _ = (2 ^ a) ^ C * (2 ^ Nat.clog 2 (Q ^ 3)) ^ C := by
      rw [Nat.mul_add, pow_add, mul_comm C a, mul_comm C (Nat.clog 2 (Q ^ 3)), pow_mul, pow_mul]
    _ ≤ Q ^ C * (Q ^ 4) ^ C :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hQ _) (Nat.pow_le_pow_left
        ((pow_clog_le_twice _ (by omega)).trans htwice) _)
    _ = Q ^ (5 * C) := by rw [← pow_mul, ← pow_add]; congr 1; omega
  have hlower : Q ^ a ≤ 2 ^ d := hb d f hf
  exact (not_le_of_gt (Nat.pow_lt_pow_right (by omega : 1 < Q) hC)) (hlower.trans hupper)

/-- The proposed uniform eventual upper bound in Question 3.1. -/
def claim : Prop :=
    ∃ C N₀ : ℕ, ∀ (N : ℕ), 2 ≤ N → N₀ ≤ N →
      ∃ (d : ℕ) (f : Vertex N → Fin d → ℝ),
        UnitCubeRepresentation (zeroDivisorGraph N) f ∧
        d ≤ C * (N.primeFactors.card + Nat.clog 2 N)

/-- The proposed uniform eventual upper bound is false. -/
theorem result : ¬ claim := by
  rintro ⟨C, N₀, h⟩
  obtain ⟨N, hn, hcut, hb⟩ := unbounded_ratio C N₀
  obtain ⟨d, f, hf, hd⟩ := h N hn hcut
  exact (not_le_of_gt (hb d f hf)) hd

end D5.S3.Combinatorics.Graph.ZeroDivisor.ChandranSahooCubicityRefutation
