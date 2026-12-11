/- GID: D5/S3/Arith/CyclotomicFields/OrdinaryGoldenGenus
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/OrdinaryGoldenGenus
   mirror-E: none(waiver:ordinary-golden-genus-and-fixed-mark-socle)
   anchors: []
   utility: none
   digest: The ordinary split tower retains the full cyclotomic genus coordinate, while deleting invariant marked primes can remove only the final signed Jordan grade. -/
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel

namespace D5.S3.Arith.CyclotomicFields.OrdinaryGoldenGenus

section Trace
variable {A : Type*} [AddCommGroup A]

def power (s : A →+ A) : ℕ → A → A
  | 0, x => x
  | k + 1, x => s (power s k x)

def trace (s : A →+ A) : ℕ → A → A
  | 0, _ => 0
  | k + 1, x => trace s k x + power s k x

def potential (s : A →+ A) : ℕ → A → A
  | 0, _ => 0
  | k + 1, x => potential s k x + trace s k x

def delta (s : A →+ A) : A →+ A := s - AddMonoidHom.id A

theorem trace_is_difference (s : A →+ A) (k : ℕ) (x : A) :
    delta s (trace s k x) = power s k x - x := by
  induction k with
  | zero => simp [trace, power]
  | succ k ih =>
    rw [trace, map_add, ih, power]
    change (power s k x - x) + (s (power s k x) - power s k x) =
      s (power s k x) - x
    abel

/-- The ordinary (not prime-split) inertia generator has an exact integer
augmentation modulo the rotation-difference subgroup. -/
theorem trace_augmentation (s : A →+ A) (k : ℕ) (x : A) :
    trace s k x = k • x + delta s (potential s k x) := by
  induction k with
  | zero => simp [trace, potential]
  | succ k ih =>
    rw [trace, potential, map_add, trace_is_difference, ih, succ_nsmul]
    abel

def orbitWord (s : A →+ A) (b : A) (w : List (ℕ × ℤ)) : A :=
  (w.map (fun p => p.2 • power s p.1 b)).sum

def aug (w : List (ℕ × ℤ)) : ℤ := (w.map Prod.snd).sum

def orbitPotential (s : A →+ A) (b : A) (w : List (ℕ × ℤ)) : A :=
  (w.map (fun p => p.2 • trace s p.1 b)).sum

theorem orbit_word_augmentation (s : A →+ A) (b : A) (w : List (ℕ × ℤ)) :
    orbitWord s b w = aug w • b + delta s (orbitPotential s b w) := by
  induction w with
  | nil => simp [orbitWord, aug, orbitPotential]
  | cons a w ih =>
    simp only [orbitWord, aug, orbitPotential, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, map_add, map_zsmul, trace_is_difference, add_zsmul, smul_sub]
    abel

theorem trace_zero_yields_modulus_difference (s : A →+ A) (d : ℕ) (b : A)
    (ht : trace s d b = 0) :
    delta s (-(potential s d b)) = (d:ℤ) • b := by
  have W := trace_augmentation s d b
  rw [ht] at W
  rw [map_neg, natCast_zsmul]
  exact neg_eq_of_add_eq_zero_right (by simpa [add_comm] using W.symm)

theorem genus_on_power (s : A →+ A) {d : ℕ} (φ : A →+ ZMod d)
    (hσ : ∀ x, φ (s x) = φ x) (k : ℕ) (b : A) :
    φ (power s k b) = φ b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [power,hσ,ih]

theorem genus_delta_zero (s : A →+ A) {d : ℕ} (φ : A →+ ZMod d)
    (hσ : ∀ x, φ (s x) = φ x) (x : A) : φ (delta s x) = 0 := by
  change φ (s x - x) = 0
  rw [map_sub, hσ, sub_self]

/-- Given the cyclotomic genus map and the two-inertia orbit generator,
it is not merely a lower bound: its kernel is the entire ordinary
rotation-difference subgroup. No localized class datum is used. -/
theorem ordinary_genus_kernel (s : A →+ A) {d : ℕ} (φ : A →+ ZMod d)
    (hσ : ∀ x, φ (s x) = φ x) (b x : A) (hb : φ b = 1)
    (ht : trace s d b = 0) (hgen : ∃ w, x = orbitWord s b w) :
    φ x = 0 ↔ ∃ y, delta s y = x := by
  constructor
  · intro hx
    obtain ⟨w,rfl⟩ := hgen
    rw [orbit_word_augmentation, map_add, genus_delta_zero s φ hσ, add_zero, map_zsmul, hb] at hx
    rw [zsmul_eq_mul, mul_one] at hx
    obtain ⟨n, hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx
    use orbitPotential s b w + n • (-(potential s d b))
    rw [orbit_word_augmentation, map_add, map_zsmul, trace_zero_yields_modulus_difference s d b ht,
      smul_smul, hn, mul_comm n, add_comm]
  · rintro ⟨y,rfl⟩
    exact genus_delta_zero s φ hσ y

/-- A normalized genus generator supplies literal surjectivity. -/
theorem ordinary_genus_surjective {d : ℕ} (φ : A →+ ZMod d) (b : A)
    (hb : φ b = 1) : Function.Surjective φ := by
  intro a
  obtain ⟨k,rfl⟩ := ZMod.intCast_surjective a
  refine ⟨k • b, ?_⟩
  rw [map_zsmul,hb,zsmul_eq_mul,mul_one]

/-- When localization kills the entire class group, generation by the
two ordinary marked classes forces rotation to be trivial. The genus
map then detects every class, reflection is trivial, and the sum of
the two marks generates, assuming multiplication by two is surjective. -/
theorem depth_zero_ordinary_marked_cyclic (s τ : A →+ A) {d : ℕ}
    (φ : A →+ ZMod d) (b Q Q' : A)
    (hb : φ b = 1) (htr : trace s d b = 0)
    (hgen : ∀ x, ∃ w, x = orbitWord s b w)
    (hσ : ∀ x, φ (s x) = φ x) (hτ : ∀ x, φ (τ x) = φ x)
    (hq : s Q = Q) (hq' : s Q' = Q') (hswap : τ Q = Q')
    (hmarks : ∀ x, ∃ i j : ℤ, x = i • Q + j • Q')
    (hodd : ∀ x, ∃ y : A, y + y = x) :
    Function.Bijective φ ∧ (∀ x, τ x = x) ∧ (∀ x, ∃ m : ℤ, x = m • (Q + Q')) := by
  have hfix (x : A) : s x = x := by
    obtain ⟨i,j,rfl⟩ := hmarks x
    simp only [map_add, map_zsmul, hq, hq']
  have hinj : Function.Injective φ := by
    intro a c he
    have hzero : φ (a-c) = 0 := by rw [map_sub,he,sub_self]
    obtain ⟨z,hz⟩ := (ordinary_genus_kernel s φ hσ b (a-c) hb htr (hgen _)).mp hzero
    change s z - z = a-c at hz
    rw [hfix,sub_self] at hz
    exact sub_eq_zero.mp hz.symm
  have htfix (x : A) : τ x = x := hinj (hτ x)
  have heq : Q' = Q := hswap.symm.trans (htfix Q)
  refine ⟨⟨hinj,ordinary_genus_surjective φ b hb⟩, htfix, ?_⟩
  intro x
  obtain ⟨y,hy⟩ := hodd x
  obtain ⟨i,j,hij⟩ := hmarks y
  refine ⟨i+j,?_⟩
  rw [← hy, hij, heq, ← add_zsmul, smul_add]

/-- The lower-order rotation relations in the ordinary norm quotient are
already forced by the orbit trace. -/
theorem trace_kills_rotational_relation (s : A →+ A) (k : ℕ) (x : A)
    (N : A →+ A) (hN : ∀ y, N (trace s k y) = 0)
    (hc : ∀ y, N (delta s y) = delta s (N y)) :
    N (power s k x) = N x := by
  have h := congrArg N (trace_is_difference s k x)
  rw [hc, hN, map_zero, map_sub] at h
  exact sub_eq_zero.mp h.symm
/-- A half-turn inverts rotation. The invertible sum operator in the
odd-order Cayley transform gives literal anticommutation. -/
theorem reflection_anticommutes_with_cayley (σ : A ≃+ A) (τ U : A →+ A)
    (hconj : ∀ x, τ (σ x) = σ.symm (τ x))
    (hcayley : ∀ x, σ x - x = σ (U x) + U x)
    (hplus : Function.Injective (fun x => σ x + x)) (x : A) :
    τ (U x) = -U (τ x) := by
  have hh := congrArg (fun y => σ (τ y)) (hcayley x)
  simp only [map_sub,map_add,hconj,AddEquiv.apply_symm_apply] at hh
  apply hplus
  change σ (τ (U x)) + τ (U x) = σ (-U (τ x)) + -U (τ x)
  rw [map_neg]
  have hat := hcayley (τ x)
  rw [add_comm (σ (τ (U x))) (τ (U x))]
  rw [← hh]
  rw [← neg_add, ← hat]
  abel

/-- Every Cayley iterate of an actual reflection-even generator has its
literal alternating character, not merely an unsigned Jordan rank. -/
theorem iterated_even_generator_has_alternating_sign (τ U : A →+ A)
    (h : ∀ x, τ (U x) = -U (τ x))
    (b : A) (hb : τ b = b) (k : ℕ) :
    τ (power U k b) = ((-1 : ℤ)^k) • power U k b := by
  induction k with
  | zero => simpa [power] using hb
  | succ k ih =>
    rw [power, h, ih, map_zsmul, pow_succ, mul_comm _ (-1), mul_zsmul]
    simp
end Trace

section Socle
variable {K : Type*} [Field K]

/-- Any marked class fixed by the rotation is supported only at the last
coordinate of the cyclic Jordan block, even if two marked ideals survive. -/
theorem marked_fixed_supported_on_terminal (r : ℕ)
    (u : (Fin (r+1) → K) → (Fin (r+1) → K))
    (hshift : ∀ (v : Fin (r+1) → K) (i : Fin r), u v i.succ = v i.castSucc)
    (v : Fin (r+1) → K) (hv : u v = 0) :
    ∃ a : K, ∀ i : Fin (r+1), v i = if i = Fin.last r then a else 0 := by
  refine ⟨v (Fin.last r), ?_⟩
  intro i
  by_cases hi : i = Fin.last r
  · simp [hi]
  · have hil : i.val < r := by
      have hnon : i.val ≠ r := fun h => hi (Fin.ext h)
      omega
    let j : Fin r := ⟨i.val, hil⟩
    have hj : j.castSucc = i := Fin.ext rfl
    have hz := congrFun hv j.succ
    rw [hshift, hj] at hz
    simpa [hi] using hz

theorem marked_subspace_rank_one_dichotomy {V : Type*} [AddCommGroup V] [Module K V]
    (M : Submodule K V) (terminal : V)
    (hM : ∀ x ∈ M, ∃ a : K, x = a • terminal) :
    (∀ x ∈ M, x = 0) ∨ (∀ x, x ∈ M ↔ ∃ a : K, x = a • terminal) := by
  by_cases hz : ∀ x ∈ M, x = 0
  · exact Or.inl hz
  · push Not at hz
    obtain ⟨x,hx,h0⟩ := hz
    obtain ⟨a, rfl⟩ := hM x hx
    have ha : a ≠ 0 := by intro H; simp [H] at h0
    have ht : terminal ∈ M := by
      have hh := M.smul_mem a⁻¹ hx
      rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at hh
    exact Or.inr (fun x => ⟨hM x, fun ⟨a,h⟩ => h ▸ M.smul_mem a ht⟩)

/-- The rank loss is at most one in total, not one in each sign. -/
theorem ordinary_to_pSplit_rank_drop_at_most_one {V : Type*}
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (M : Submodule K V) (terminal : V)
    (hM : ∀ x ∈ M, ∃ a : K, x = a • terminal) :
    Module.finrank K (V ⧸ M) = Module.finrank K V ∨
      Module.finrank K (V ⧸ M) + 1 = Module.finrank K V := by
  have rank := M.finrank_quotient_add_finrank
  rcases marked_subspace_rank_one_dichotomy M terminal hM with hz | hf
  · left
    have hm : M = ⊥ := by
      ext x
      simp only [Submodule.mem_bot]
      exact ⟨hz x, fun h => h ▸ M.zero_mem⟩
    subst M
    simpa using rank
  · by_cases ht : terminal = 0
    · left
      have hm : M = ⊥ := by
        ext x
        rw [hf x]
        simp [ht]
      subst M
      simpa using rank
    · right
      have hm : M = Submodule.span K {terminal} := by
        ext x
        rw [hf x, Submodule.mem_span_singleton]
        exact ⟨fun ⟨a,h⟩ => ⟨a,h.symm⟩, fun ⟨a,h⟩ => ⟨a,h.symm⟩⟩
      subst M
      simpa [finrank_span_singleton ht] using rank

/-- If the marked subspace is nonzero, its sole deleted coordinate has
the character of the literal terminal iterate. -/
theorem marked_terminal_parity {V : Type*} [AddCommGroup V] [Module K V]
    (τ : V →ₗ[K] V) (M : Submodule K V) (v : V)
    (r : ℕ) (hv : τ v = (-1:K)^r • v)
    (hM : ∀ x ∈ M, ∃ a : K, x = a • v) :
    ∀ x ∈ M, τ x = (-1:K)^r • x := by
  intro x hx
  obtain ⟨a,rfl⟩ := hM x hx
  rw [map_smul,hv,smul_smul,smul_smul,mul_comm a]
/-- The canonical marked kernel on an actual Jordan-coordinate model
has zero or one dimension. This consumes the shift and the fixed
condition rather than assuming the rank bound. -/
theorem fixed_marks_total_rank_drop (r : ℕ)
    (U : (Fin (r+1) → K) →ₗ[K] (Fin (r+1) → K))
    (hshift : ∀ (v : Fin (r+1) → K) (i : Fin r), U v i.succ = v i.castSucc)
    (M : Submodule K (Fin (r+1) → K)) (hfix : ∀ x ∈ M, U x = 0) :
    Module.finrank K ((Fin (r+1) → K) ⧸ M) = r+1 ∨
      Module.finrank K ((Fin (r+1) → K) ⧸ M) + 1 = r+1 := by
  let e : Fin (r+1) → K := fun i => if i = Fin.last r then 1 else 0
  have hM : ∀ x ∈ M, ∃ a : K, x = a • e := by
    intro x hx
    obtain ⟨a,ha⟩ := marked_fixed_supported_on_terminal r U hshift x (hfix x hx)
    refine ⟨a,?_⟩
    funext i
    change x i = a * (if i = Fin.last r then 1 else 0)
    rw [ha]
    split <;> simp
  simpa using ordinary_to_pSplit_rank_drop_at_most_one M e hM

end Socle

end D5.S3.Arith.CyclotomicFields.OrdinaryGoldenGenus
