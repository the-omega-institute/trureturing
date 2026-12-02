/- GID: D5/S3/Arith/NumericalSemigroups/ArslanInceNiceGluing
   generality: G
   mirror-B: D5/B/S3/Arith/NumericalSemigroups/ArslanInceNiceGluing
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Nice gluing with the natural numbers preserves and reflects gamma-rectangularity. -/
import Mathlib.Algebra.Group.Submonoid.Finsupp
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.Tactic.Ring

/-!
# Arslan–İnce, Question 2.7

We use natural coefficient vectors indexed by a finite type. For the gluing, the old
coordinates are indexed by `Sum.inl` and the new coordinate by `Sum.inr ()`.
-/

open scoped BigOperators
open Set

namespace ArslanInce

abbrev Coeff (ι : Type*) := ι → ℕ

def weight {ι : Type*} [Fintype ι] (c : Coeff ι) : ℕ := ∑ i, c i

def value {ι : Type*} [Fintype ι] (g : ι → ℕ) (c : Coeff ι) : ℕ :=
  ∑ i, c i * g i

noncomputable def pure {ι : Type*} (i : ι) (h : ℕ) : Coeff ι := by
  classical
  exact fun j ↦ if j = i then h else 0

@[simp] private theorem pure_same {ι : Type*} (i : ι) (h : ℕ) : pure i h i = h := by
  classical
  simp [pure]

@[simp] private theorem pure_other {ι : Type*} {i j : ι} (hji : j ≠ i) (h : ℕ) :
    pure i h j = 0 := by
  classical
  simp [pure, hji]

@[simp] private theorem pure_zero {ι : Type*} (i : ι) : pure i 0 = 0 := by
  classical
  funext j
  simp [pure]

section Coefficients

variable {ι : Type*} [Fintype ι]

@[simp] private theorem value_pure (g : ι → ℕ) (i : ι) (h : ℕ) :
    value g (pure i h) = h * g i := by
  classical
  unfold value
  rw [Finset.sum_eq_single i]
  · rw [pure_same]
  · intro j _ hji
    rw [pure_other hji, zero_mul]
  · simp

@[simp] private theorem weight_pure (i : ι) (h : ℕ) : weight (pure i h) = h := by
  simpa [value, weight] using value_pure (fun _ : ι ↦ 1) i h

@[simp] private theorem value_zero (g : ι → ℕ) : value g 0 = 0 := by
  simp [value]

private theorem weight_le_value {g : ι → ℕ} (pos : ∀ i, 0 < g i) (c : Coeff ι) :
    weight c ≤ value g c :=
  Finset.sum_le_sum fun i _ ↦ Nat.le_mul_of_pos_right _ (pos i)

private theorem value_eq_zero_coeff {g : ι → ℕ} (pos : ∀ i, 0 < g i)
    {c : Coeff ι} (hc : value g c = 0) : c = 0 := by
  funext i
  have hi : c i ≤ weight c :=
    Finset.single_le_sum (f := c) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hw := weight_le_value pos c
  change c i = 0
  omega

def generated (g : ι → ℕ) : AddSubmonoid ℕ := AddSubmonoid.closure (Set.range g)

private theorem mem_generated_iff {g : ι → ℕ} {x : ℕ} :
    x ∈ generated g ↔ ∃ c : Coeff ι, value g c = x := by
  simpa [generated, value, nsmul_eq_mul, eq_comm] using
    (AddSubmonoid.mem_closure_range_iff_of_fintype (f := g) (x := x))

def apery (T : AddSubmonoid ℕ) (m : ℕ) : Set ℕ :=
  {x | x ∈ T ∧ ¬ ∃ y ∈ T, x = m + y}

structure NumericalGenerators (g : ι → ℕ) (i₀ : ι) : Prop where
  positive : ∀ i, 0 < g i
  least : ∀ i, g i₀ ≤ g i
  minimal : ∀ i c, value g c = g i → c = pure i 1
  cofinite : ∃ N, ∀ x ≥ N, x ∈ generated g

end Coefficients

section Gluing

variable {ι : Type*}

def glued (g : ι → ℕ) (p q : ℕ) : ι ⊕ Unit → ℕ :=
  Sum.elim (fun i ↦ q * g i) (fun _ ↦ p)

private def join (c : Coeff ι) (b : ℕ) : Coeff (ι ⊕ Unit) :=
  Sum.elim c (fun _ ↦ b)

@[simp] private theorem join_old (c : Coeff ι) (b : ℕ) (i : ι) : join c b (.inl i) = c i := rfl

@[simp] private theorem join_new (c : Coeff ι) (b : ℕ) : join c b (.inr ()) = b := rfl

@[simp] private theorem glued_old (g : ι → ℕ) (p q : ℕ) (i : ι) :
    glued g p q (.inl i) = q * g i := rfl

@[simp] private theorem glued_new (g : ι → ℕ) (p q : ℕ) : glued g p q (.inr ()) = p := rfl

private theorem join_split (d : Coeff (ι ⊕ Unit)) :
    join (fun i ↦ d (.inl i)) (d (.inr ())) = d := by
  funext i
  cases i with
  | inl j => rfl
  | inr j => cases j; rfl

private theorem pure_old (i : ι) (h : ℕ) :
    pure (Sum.inl (β := Unit) i) h = join (pure i h) 0 := by
  classical
  funext j
  cases j <;> simp [pure, join]

private theorem pure_new (h : ℕ) :
    pure (Sum.inr (α := ι) ()) h = join 0 h := by
  classical
  funext j
  cases j <;> simp [pure, join]

variable [Fintype ι]

@[simp] private theorem value_join (g : ι → ℕ) (p q : ℕ) (c : Coeff ι) (b : ℕ) :
    value (glued g p q) (join c b) = q * value g c + b * p := by
  simp only [value, Fintype.sum_sum_type, join_old, glued_old, Fintype.sum_unique,
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] private theorem weight_join (c : Coeff ι) (b : ℕ) : weight (join c b) = weight c + b := by
  simp [weight, Fintype.sum_sum_type]

omit [Fintype ι] in
private theorem mem_glued_iff [Finite ι] {g : ι → ℕ} {p q x : ℕ} :
    x ∈ generated (glued g p q) ↔ ∃ u ∈ generated g, ∃ b : ℕ, x = q * u + b * p := by
  let _ := Fintype.ofFinite ι
  constructor
  · intro hx
    obtain ⟨d, hd⟩ := mem_generated_iff.mp hx
    rw [← join_split d, value_join] at hd
    exact ⟨_, mem_generated_iff.mpr ⟨_, rfl⟩, _, hd.symm⟩
  · rintro ⟨u, hu, b, rfl⟩
    obtain ⟨c, hc⟩ := mem_generated_iff.mp hu
    exact mem_generated_iff.mpr ⟨join c b, by rw [value_join, hc]⟩

/-- A witness for the inequality in the definition of a nice gluing with `ℕ₀`. -/
structure Nice (g : ι → ℕ) (p q : ℕ) where
  a : Coeff ι
  value_a : value g a = p
  length : q ≤ weight a
  coprime : Nat.Coprime p q
  q_pos : 0 < q

variable {g : ι → ℕ} {p q : ℕ}

private theorem value_expand (a c : Coeff ι) (k : ℕ) :
    value g (fun i ↦ c i + k * a i) = value g c + k * value g a := by
  simp only [value, Finset.mul_sum, add_mul, Finset.sum_add_distrib, mul_assoc]

private theorem weight_expand (a c : Coeff ι) (k : ℕ) :
    weight (fun i ↦ c i + k * a i) = weight c + k * weight a := by
  simp only [weight, Finset.mul_sum, Finset.sum_add_distrib]

omit [Fintype ι] in
private theorem generated_glued_one [Finite ι] (hp : p ∈ generated g) :
    generated (glued g p 1) = generated g := by
  ext x
  rw [mem_glued_iff]
  constructor
  · rintro ⟨u, hu, b, rfl⟩
    rw [one_mul]
    exact add_mem hu (by simpa [nsmul_eq_mul] using nsmul_mem hp b)
  · intro hx
    exact ⟨x, hx, 0, by simp⟩

private theorem modEq_coefficient (w : Nice g p q) {u v b r : ℕ}
    (h : q * v + b * p = q * u + r * p) : b ≡ r [MOD q] := by
  apply Nat.ModEq.cancel_right_of_coprime (Nat.coprime_comm.mp w.coprime)
  change (b * p) % q = (r * p) % q
  have hm := congrArg (fun x : ℕ ↦ x % q) h
  simpa [Nat.add_mod, Nat.mul_mod_right, Nat.mul_mod_left] using hm

private theorem normal_unique (w : Nice g p q) {u v r t : ℕ} (hr : r < q) (ht : t < q)
    (h : q * u + r * p = q * v + t * p) : u = v ∧ r = t := by
  have he := modEq_coefficient w h
  change r % q = t % q at he
  rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt ht] at he
  subst t
  exact ⟨(Nat.mul_left_cancel_iff w.q_pos).mp (Nat.add_right_cancel h), rfl⟩

private theorem normal_form (w : Nice g p q) {x : ℕ} :
    x ∈ generated (glued g p q) ↔
      ∃! z : {u // u ∈ generated g} × Fin q, x = q * z.1.val + z.2.val * p := by
  constructor
  · intro hx
    obtain ⟨u, hu, b, rfl⟩ := mem_glued_iff.mp hx
    obtain ⟨c, hc⟩ := mem_generated_iff.mp hu
    let v := u + (b / q) * p
    have hv : v ∈ generated g :=
      mem_generated_iff.mpr ⟨fun i ↦ c i + (b / q) * w.a i, by
        rw [value_expand, hc, w.value_a]⟩
    have he : q * u + b * p = q * v + (b % q) * p := by
      calc
        q * u + b * p = q * u + (b % q + q * (b / q)) * p := by rw [Nat.mod_add_div]
        _ = _ := by dsimp [v]; ring
    refine ⟨(⟨v, hv⟩, ⟨b % q, Nat.mod_lt _ w.q_pos⟩), he, ?_⟩
    intro z hz
    have eqs := normal_unique w z.2.isLt (Nat.mod_lt b w.q_pos) (hz.symm.trans he)
    exact Prod.ext (Subtype.ext eqs.1) (Fin.ext eqs.2)
  · rintro ⟨z, hz, _⟩
    exact mem_glued_iff.mpr ⟨z.1.val, z.1.property, z.2.val, hz⟩

private theorem apery_normal (w : Nice g p q) {m u r : ℕ} (hr : r < q) :
    q * u + r * p ∈ apery (generated (glued g p q)) (q * m) ↔
      u ∈ apery (generated g) m := by
  constructor
  · rintro ⟨hs, hNo⟩
    obtain ⟨z, hz, _⟩ := (normal_form w).mp hs
    have eqs := normal_unique w hr z.2.isLt hz
    refine ⟨eqs.1 ▸ z.1.property, ?_⟩
    rintro ⟨v, hv, huv⟩
    apply hNo
    refine ⟨q * v + r * p, mem_glued_iff.mpr ⟨v, hv, r, rfl⟩, ?_⟩
    rw [huv]
    ring
  · rintro ⟨hu, hNo⟩
    refine ⟨mem_glued_iff.mpr ⟨u, hu, r, rfl⟩, ?_⟩
    rintro ⟨s, hs, hEq⟩
    obtain ⟨z, hz, _⟩ := (normal_form w).mp hs
    have he : q * u + r * p = q * (m + z.1.val) + z.2.val * p := by
      rw [hEq, hz]
      ring
    exact hNo ⟨z.1.val, z.1.property, (normal_unique w hr z.2.isLt he).1⟩

/-- The Apéry decomposition holds for any natural modulus in the base. -/
private theorem mem_apery_glued_iff (w : Nice g p q) {m x : ℕ} :
    x ∈ apery (generated (glued g p q)) (q * m) ↔
      ∃ u ∈ apery (generated g) m, ∃ r < q, x = q * u + r * p := by
  constructor
  · intro hx
    obtain ⟨z, hz, _⟩ := (normal_form w).mp hx.1
    exact ⟨z.1.val, (apery_normal w z.2.isLt).mp (hz ▸ hx), z.2.val, z.2.isLt, hz⟩
  · rintro ⟨u, hu, r, hr, rfl⟩
    exact (apery_normal w hr).mpr hu

private theorem expand_rep (w : Nice g p q) {c : Coeff ι} {u b r : ℕ}
    (hr : r < q) (h : value (glued g p q) (join c b) = q * u + r * p) :
    ∃ k, b = r + k * q ∧ value g (fun i ↦ c i + k * w.a i) = u := by
  rw [value_join] at h
  have hm := modEq_coefficient w h
  change b % q = r % q at hm
  rw [Nat.mod_eq_of_lt hr] at hm
  have hb : b = r + (b / q) * q := by
    simpa [hm, mul_comm q] using (Nat.mod_add_div b q).symm
  refine ⟨b / q, hb, ?_⟩
  rw [value_expand, w.value_a]
  apply (Nat.mul_left_cancel_iff w.q_pos).mp
  apply Nat.add_right_cancel (m := r * p)
  calc
    q * (value g c + (b / q) * p) + r * p = q * value g c + (r + (b / q) * q) * p := by ring
    _ = q * u + r * p := by rw [← hb]; exact h

private theorem length_dominance (w : Nice g p q) (c : Coeff ι) (r k : ℕ) :
    weight (join c (r + k * q)) ≤ weight (fun i ↦ c i + k * w.a i) + r := by
  rw [weight_join, weight_expand]
  have h := Nat.mul_le_mul_left k w.length
  omega

private theorem q_not_dvd_p (w : Nice g p q) (hq : 2 ≤ q) : ¬ q ∣ p :=
  fun hd ↦ Nat.not_coprime_of_dvd_of_dvd (by omega) hd (dvd_refl q) w.coprime

private theorem glued_numericalGenerators {i₀ : ι} (base : NumericalGenerators g i₀)
    (w : Nice g p q) (hq : 2 ≤ q) : NumericalGenerators (glued g p q) (.inl i₀) := by
  have hbound : ∀ c : Coeff ι, weight c * g i₀ ≤ value g c := by
    intro c
    unfold weight value
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (base.least i)
  have hle : q * g i₀ ≤ p := by
    calc
      q * g i₀ ≤ weight w.a * g i₀ := Nat.mul_le_mul_right _ w.length
      _ ≤ value g w.a := hbound w.a
      _ = p := w.value_a
  have hlt : q * g i₀ < p := lt_of_le_of_ne hle fun he ↦
    q_not_dvd_p w hq ⟨g i₀, he.symm⟩
  have hp : 0 < p := Nat.zero_le _ |>.trans_lt hlt
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    cases i with
    | inl i => exact Nat.mul_pos w.q_pos (base.positive i)
    | inr i => exact hp
  · intro i
    cases i with
    | inl i => exact Nat.mul_le_mul_left _ (base.least i)
    | inr i => exact hlt.le
  · intro i d hd
    rw [← join_split d] at hd ⊢
    generalize (fun j ↦ d (.inl j)) = c at hd ⊢
    generalize d (.inr ()) = b at hd ⊢
    cases i with
    | inl i =>
      have he : value (glued g p q) (join c b) = q * g i + 0 * p := by simpa using hd
      obtain ⟨k, hb, hc⟩ := expand_rep w w.q_pos he
      have hvec := base.minimal i _ hc
      have hsum := congrArg weight hvec
      rw [weight_expand, weight_pure] at hsum
      have hk : k = 0 := by
        by_contra! hk
        have hlarge := Nat.le_mul_of_pos_left (weight w.a) (Nat.pos_of_ne_zero hk)
        have hq' := w.length
        omega
      subst k
      subst b
      rw [pure_old]
      have hc' : c = pure i 1 := by simpa using hvec
      simp [hc']
    | inr i =>
      cases i
      have he : value (glued g p q) (join c b) = q * 0 + 1 * p := by simpa using hd
      obtain ⟨k, hb, hc⟩ := expand_rep w (show 1 < q by omega) he
      rw [value_expand, w.value_a] at hc
      have hkp : k = 0 := by
        have hz : k * p = 0 := by omega
        exact (Nat.mul_eq_zero.mp hz).resolve_right hp.ne'
      subst k
      subst b
      rw [pure_new]
      have hc' : c = 0 := value_eq_zero_coeff base.positive (by simpa using hc)
      simp [hc']
  · let s := Set.range (glued g p q)
    have hdiv := Nat.setGcd_dvd_of_mem (Set.mem_range_self (f := glued g p q) (.inr ()))
    change Nat.setGcd s ∣ p at hdiv
    obtain ⟨N, hN⟩ := base.cofinite
    have hmultiple (u : ℕ) (hu : N ≤ u) : Nat.setGcd s ∣ q * u :=
      Nat.setGcd_dvd_of_mem_closure
        (mem_glued_iff.mpr ⟨u, hN u hu, 0, by simp⟩ :
          q * u ∈ generated (glued g p q))
    have hqdiv : Nat.setGcd s ∣ q := by
      have hnext := hmultiple (N + 1) (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hnext
      exact (Nat.dvd_add_iff_right (hmultiple N le_rfl)).mpr hnext
    have hone : Nat.setGcd s = 1 := by
      apply Nat.dvd_one.mp
      rw [← w.coprime.gcd_eq_one]
      exact Nat.dvd_gcd hdiv hqdiv
    obtain ⟨M, hM⟩ := Nat.exists_mem_closure_of_ge s
    exact ⟨M, fun x hx ↦ hM x hx (by rw [hone]; exact one_dvd x)⟩

end Gluing

section Maximal

variable {ι : Type*} [Fintype ι]

/-- The vector of weight `h` is the only representation of this value with weight at least `h`. -/
private def PureUnique (g : ι → ℕ) (i : ι) (h : ℕ) : Prop :=
  ∀ c : Coeff ι, value g c = h * g i → h ≤ weight c → c = pure i h

private def Admissible (g : ι → ℕ) (i₀ i : ι) (h : ℕ) : Prop :=
  h * g i ∈ apery (generated g) (g i₀) ∧ PureUnique g i h

variable {g : ι → ℕ} {i₀ : ι} {p q : ℕ}

/-- The equal-length case also forces the new coordinate to vanish in an old pure vector. -/
private theorem pureUnique_old (w : Nice g p q) (hq : 2 ≤ q) (i : ι) (h : ℕ) :
    PureUnique (glued g p q) (.inl i) h ↔ PureUnique g i h := by
  have hprod : h * glued g p q (.inl i) = q * (h * g i) + 0 * p := by
    rw [glued_old]
    ring
  constructor
  · intro hold c hc hw
    have he := hold (join c 0) (by rw [value_join, hc, hprod]) (by simpa using hw)
    rw [pure_old] at he
    exact funext fun j ↦ congrFun he (.inl j)
  · intro hold d hd hw
    rw [← join_split d] at hd hw ⊢
    generalize (fun j ↦ d (.inl j)) = c at hd hw ⊢
    generalize d (.inr ()) = b at hd hw ⊢
    rw [hprod] at hd
    obtain ⟨k, hb, he⟩ := expand_rep w w.q_pos hd
    rw [hb] at hw
    have hexp : h ≤ weight (fun j ↦ c j + k * w.a j) := by
      simpa using hw.trans (length_dominance w c 0 k)
    have hvec := hold _ he hexp
    have hk : k = 0 := by
      by_contra! hkn
      have hkp : 0 < k := Nat.pos_of_ne_zero hkn
      have hweight := congrArg weight hvec
      rw [weight_expand, weight_pure] at hweight
      have hle : k * weight w.a ≤ k * q := by
        rw [weight_join, zero_add] at hw
        omega
      have hlength : weight w.a = q :=
        le_antisymm ((Nat.mul_le_mul_left_iff hkp).mp hle) w.length
      have ha : w.a = pure i q := by
        have hzero : ∀ j, j ≠ i → w.a j = 0 := by
          intro j hj
          have hcoord := congrFun hvec j
          rw [pure_other hj] at hcoord
          have hmul : k * w.a j = 0 := by omega
          exact (Nat.mul_eq_zero.mp hmul).resolve_left hkn
        have haPure : w.a = pure i (w.a i) := by
          funext j
          by_cases hj : j = i
          · subst j
            simp
          · rw [pure_other hj, hzero j hj]
        have hi : weight w.a = w.a i := congrArg weight haPure |>.trans (weight_pure _ _)
        rw [← hi, hlength] at haPure
        exact haPure
      have hval := w.value_a
      rw [ha, value_pure] at hval
      exact q_not_dvd_p w hq ⟨g i, hval.symm⟩
    subst k
    subst b
    rw [pure_old]
    have hc : c = pure i h := by simpa using hvec
    simp [hc]

private theorem admissible_old (w : Nice g p q) (hq : 2 ≤ q) (i₀ i : ι) (h : ℕ) :
    Admissible (glued g p q) (.inl i₀) (.inl i) h ↔ Admissible g i₀ i h := by
  unfold Admissible
  rw [pureUnique_old w hq, glued_old, glued_old]
  rw [show h * (q * g i) = q * (h * g i) + 0 * p by ring]
  rw [apery_normal w w.q_pos]

private theorem admissible_new (base : NumericalGenerators g i₀) (w : Nice g p q)
    (hq : 2 ≤ q) (h : ℕ) :
    Admissible (glued g p q) (.inl i₀) (.inr ()) h ↔ h < q := by
  have hpos := glued_numericalGenerators base w hq |>.positive (.inr ())
  change 0 < p at hpos
  constructor
  · rintro ⟨_, hu⟩
    by_contra! hge
    have hd : value (glued g p q) (join w.a (h - q)) = h * p := by
      rw [value_join, w.value_a, ← Nat.add_mul, Nat.add_sub_of_le hge]
    have hw : h ≤ weight (join w.a (h - q)) := by
      rw [weight_join]
      have hL := w.length
      omega
    have he := hu _ hd hw
    rw [pure_new] at he
    have hb := congrFun he (.inr ())
    simp only [join_new] at hb
    have hqpos := w.q_pos
    omega
  · intro hlt
    constructor
    · have hzero : 0 ∈ apery (generated g) (g i₀) := by
        refine ⟨zero_mem _, ?_⟩
        rintro ⟨y, _, hy⟩
        have hi := base.positive i₀
        omega
      simpa using (apery_normal w hlt).mpr hzero
    · intro d hd _
      rw [← join_split d] at hd ⊢
      generalize (fun j ↦ d (.inl j)) = c at hd ⊢
      generalize d (.inr ()) = b at hd ⊢
      have he : value (glued g p q) (join c b) = q * 0 + h * p := by simpa using hd
      obtain ⟨k, hb, hc⟩ := expand_rep w hlt he
      rw [value_expand, w.value_a] at hc
      have hkp : k = 0 := by
        have hz : k * p = 0 := by omega
        exact (Nat.mul_eq_zero.mp hz).resolve_right hpos.ne'
      subst k
      subst b
      rw [pure_new]
      have hcz : c = 0 := value_eq_zero_coeff base.positive (by simpa using hc)
      simp [hcz]

end Maximal

section Gamma

variable {ι : Type*} [Fintype ι] {g : ι → ℕ} {i₀ : ι} {p q : ℕ}

private theorem admissible_zero (base : NumericalGenerators g i₀) (i : ι) :
    Admissible g i₀ i 0 := by
  constructor
  · rw [zero_mul]
    refine ⟨zero_mem _, ?_⟩
    rintro ⟨y, _, hy⟩
    have hi := base.positive i₀
    omega
  · intro c hc _
    rw [zero_mul] at hc
    simpa using value_eq_zero_coeff base.positive hc

private theorem exists_greatest_admissible (base : NumericalGenerators g i₀) (i : ι) :
    ∃ h, IsGreatest {k | Admissible g i₀ i k} h := by
  classical
  obtain ⟨N, hN⟩ := base.cofinite
  have bound (k : ℕ) (hk : Admissible g i₀ i k) : k ≤ g i₀ + N := by
    have hkg := Nat.le_mul_of_pos_right k (base.positive i)
    by_contra! hl
    have hNy : N ≤ k * g i - g i₀ := by omega
    exact hk.1.2 ⟨_, hN _ hNy, by omega⟩
  refine ⟨Nat.findGreatest (Admissible g i₀ i) (g i₀ + N), ?_, ?_⟩
  · exact Nat.findGreatest_spec (Nat.zero_le _) (admissible_zero base i)
  · intro k hk
    exact Nat.le_findGreatest (bound k hk) hk

/-- The greatest admissible exponent for a numerical generator family. -/
private noncomputable def gamma {g : ι → ℕ} {i₀ : ι} (base : NumericalGenerators g i₀)
    (i : ι) : ℕ :=
  Classical.choose (exists_greatest_admissible base i)

private theorem gamma_spec (base : NumericalGenerators g i₀) (i : ι) :
    IsGreatest {k | Admissible g i₀ i k} (gamma base i) :=
  Classical.choose_spec (exists_greatest_admissible base i)

private theorem gamma_old (base : NumericalGenerators g i₀) (w : Nice g p q)
    (hq : 2 ≤ q) (i : ι) :
    gamma (glued_numericalGenerators base w hq) (.inl i) = gamma base i := by
  have hs := gamma_spec (glued_numericalGenerators base w hq) (.inl i)
  have ht := gamma_spec base i
  exact le_antisymm
    (ht.2 ((admissible_old w hq i₀ i _).mp hs.1))
    (hs.2 ((admissible_old w hq i₀ i _).mpr ht.1))

private theorem gamma_new (base : NumericalGenerators g i₀) (w : Nice g p q) (hq : 2 ≤ q) :
    gamma (glued_numericalGenerators base w hq) (.inr ()) = q - 1 := by
  have hs := gamma_spec (glued_numericalGenerators base w hq) (.inr ())
  have hlt := (admissible_new base w hq _).mp hs.1
  have hle := hs.2 ((admissible_new base w hq _).mpr (by omega : q - 1 < q))
  omega

/-- The image of the gamma box, with the multiplicity coordinate set to zero. -/
private def gammaBox {g : ι → ℕ} {i₀ : ι} (base : NumericalGenerators g i₀) : Set ℕ :=
  {x | ∃ c : Coeff ι, c i₀ = 0 ∧ (∀ i, c i ≤ gamma base i) ∧ value g c = x}

private def GammaRectangular {g : ι → ℕ} {i₀ : ι} (base : NumericalGenerators g i₀) : Prop :=
  apery (generated g) (g i₀) = gammaBox base

private theorem mem_gammaBox_glued_iff (base : NumericalGenerators g i₀) (w : Nice g p q)
    (hq : 2 ≤ q) {x : ℕ} :
    x ∈ gammaBox (glued_numericalGenerators base w hq) ↔
      ∃ u ∈ gammaBox base, ∃ r < q, x = q * u + r * p := by
  constructor
  · rintro ⟨d, h₀, hbounds, hd⟩
    let c : Coeff ι := fun j ↦ d (.inl j)
    let r := d (.inr ())
    have hr : r < q := by
      have h := hbounds (.inr ())
      rw [gamma_new base w hq] at h
      change r ≤ q - 1 at h
      omega
    have hcBounds (i : ι) : c i ≤ gamma base i := by
      simpa only [gamma_old base w hq i] using hbounds (.inl i)
    refine ⟨value g c, ⟨c, h₀, hcBounds, rfl⟩, r, hr, ?_⟩
    rw [← hd, ← join_split d, value_join]
  · rintro ⟨u, ⟨c, hc₀, hbounds, hc⟩, r, hr, rfl⟩
    refine ⟨join c r, hc₀, ?_, by rw [value_join, hc]⟩
    intro j
    cases j with
    | inl j => simpa only [join_old, gamma_old base w hq j] using hbounds j
    | inr j =>
      cases j
      rw [join_new, gamma_new base w hq]
      omega

private theorem gammaRectangular_glued_iff (base : NumericalGenerators g i₀) (w : Nice g p q)
    (hq : 2 ≤ q) :
    GammaRectangular (glued_numericalGenerators base w hq) ↔ GammaRectangular base := by
  constructor
  · intro he
    ext u
    have hglue : q * u + 0 * p ∈ apery (generated (glued g p q)) (q * g i₀) ↔
        q * u + 0 * p ∈ gammaBox (glued_numericalGenerators base w hq) :=
      Set.ext_iff.mp he _
    rw [apery_normal w w.q_pos, mem_gammaBox_glued_iff base w hq] at hglue
    constructor
    · intro hu
      obtain ⟨v, hv, r, hr, hvEq⟩ := hglue.mp hu
      exact (normal_unique w w.q_pos hr hvEq).1.symm ▸ hv
    · intro hu
      exact hglue.mpr ⟨u, hu, 0, w.q_pos, rfl⟩
  · intro he
    ext x
    change x ∈ apery (generated (glued g p q)) (q * g i₀) ↔
      x ∈ gammaBox (glued_numericalGenerators base w hq)
    rw [mem_apery_glued_iff w, mem_gammaBox_glued_iff base w hq]
    rw [show apery (generated g) (g i₀) = gammaBox base from he]

end Gamma

universe v

/-- A numerical semigroup presented by its finite minimal generator family. -/
structure GeneratorFamily where
  Index : Type v
  finite : Fintype Index
  gens : Index → ℕ
  first : Index
  valid : @NumericalGenerators Index finite gens first

attribute [instance] GeneratorFamily.finite

def GeneratorFamily.semigroup (F : GeneratorFamily) : AddSubmonoid ℕ := generated F.gens

def GeneratorFamily.multiplicity (F : GeneratorFamily) : ℕ := F.gens F.first

noncomputable def GeneratorFamily.gammaBox (F : GeneratorFamily) : Set ℕ :=
  ArslanInce.gammaBox F.valid

def GeneratorFamily.gammaRectangular (F : GeneratorFamily) : Prop :=
  GammaRectangular F.valid

section Question

variable {p q : ℕ}

/-- The glued presentation keeps the original minimal generators when `q = 1`. -/
def gluingFamily (F : GeneratorFamily.{v}) (w : Nice F.gens p q) : GeneratorFamily.{v} :=
  if h : q = 1 then F
  else ⟨F.Index ⊕ Unit, inferInstance, glued F.gens p q, .inl F.first,
    glued_numericalGenerators F.valid w (by have := w.q_pos; omega)⟩

private theorem gluingFamily_generates (F : GeneratorFamily.{v}) (w : Nice F.gens p q) :
    (gluingFamily F w).semigroup = generated (glued F.gens p q) := by
  by_cases h : q = 1
  · subst q
    change generated F.gens = generated (glued F.gens p 1)
    exact (generated_glued_one (mem_generated_iff.mpr ⟨w.a, w.value_a⟩)).symm
  · rw [gluingFamily, dite_eq_right h]
    rfl

/-- Nice gluing with `ℕ₀` preserves and reflects gamma-rectangularity. -/
theorem question_2_7 (F : GeneratorFamily.{v}) (p q : ℕ) (w : Nice F.gens p q) :
    let S := gluingFamily F w
    apery (generated (glued F.gens p q)) S.multiplicity = S.gammaBox ↔ F.gammaRectangular := by
  dsimp only
  rw [← gluingFamily_generates F w]
  change (gluingFamily F w).gammaRectangular ↔ F.gammaRectangular
  by_cases h : q = 1
  · rw [gluingFamily, dite_eq_left h]
  · have hq : 2 ≤ q := by have := w.q_pos; omega
    rw [gluingFamily, dite_eq_right h]
    exact gammaRectangular_glued_iff F.valid w hq

end Question
end ArslanInce
