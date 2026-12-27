/- GID: D5/S3/Arith/CyclotomicFields/ExceptionalDeepHistogram
   generality: G
   mirror-B: D5/B/S3/Arith/CyclotomicFields/ExceptionalDeepHistogram
   mirror-E: none(waiver:exact-exceptional-deep-cayley-finite-histogram)
   anchors: []
   utility: none
   digest: Constructive ternary unit-square ratios, bijective square-class fibre transport, exact projected deep Cayley gap equality and zero-fibre count. -/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Coprime.Lemmas

namespace D5.S3.Arith.CyclotomicFields.ExceptionalDeepHistogram
private theorem unit_square_mod_three (a : ℤ) (ha : ¬ (3:ℤ) ∣ a) :
    a^2 ≡ 1 [ZMOD 3] := by
  have hn : a % 3 ≠ 0 := fun e => ha (Int.dvd_iff_emod_eq_zero.mpr e)
  have hr : a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases hr with h | h
  · have hm : a ≡ 1 [ZMOD 3] := by simp [Int.ModEq, h]
    simpa using hm.pow 2
  · have hm : a ≡ 2 [ZMOD 3] := by simp [Int.ModEq, h]
    exact (hm.pow 2).trans (by decide)

/-- Unit coefficients of the same ternary class differ by a square ratio
at every positive 3-power precision, constructively. -/
theorem exists_unit_square_ratio (a b : ℤ) (ha : ¬ (3:ℤ) ∣ a)
    (hab : a ≡ b [ZMOD 3]) (n : ℕ) :
    ∃ u : ℤ, u ≡ 1 [ZMOD 3] ∧ a*u^2 ≡ b [ZMOD (3:ℤ)^(n+1)] := by
  induction n with
  | zero =>
    exact ⟨1, by rfl, by simpa using hab⟩
  | succ n ih =>
    obtain ⟨u, hu, h⟩ := ih
    obtain ⟨c, hc⟩ := h.dvd
    let P : ℤ := 3^(n+1)
    let t : ℤ := 2*a*c
    have hP : (3:ℤ) ∣ P := by
      unfold P
      rw [pow_succ]
      exact dvd_mul_left _ _
    have ht : (2*a*u*t) ≡ c [ZMOD 3] := by
      have h4 : (4:ℤ) ≡ 1 [ZMOD 3] := by decide
      have hstep := ((h4.mul (unit_square_mod_three a ha)).mul hu).mul
        (Int.ModEq.refl c)
      change (4*a^2*u*c:ℤ) ≡ (1*1*1*c:ℤ) [ZMOD 3] at hstep
      rw [show (2*a*u*t:ℤ) = 4*a^2*u*c by unfold t; ring]
      simpa using hstep
    have hz : (3:ℤ) ∣ c - 2*a*u*t - a*P*t^2 := by
      apply dvd_sub ht.dvd
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hP a) _
    obtain ⟨z,hz'⟩ := hz
    refine ⟨u+P*t, ?_, ?_⟩
    · have hh : P*t ≡ 0 [ZMOD 3] :=
        Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hP t)
      simpa using hu.add hh
    · rw [Int.modEq_iff_dvd]
      refine ⟨z, ?_⟩
      calc
        b - a*(u+P*t)^2 = P*(c - 2*a*u*t - a*P*t^2) := by
          change b - a*u^2 = P*c at hc
          have he : b = a*u^2 + P*c := by omega
          rw [he]; ring
        _ = 3^(n+1+1)*z := by rw [hz', pow_succ]; unfold P; ring


private theorem unit_cast_three (u : ℤ) (hu : u ≡ 1 [ZMOD 3]) (N : ℕ) :
    IsUnit (u : ZMod (3^N)) := by
  obtain ⟨k,hk⟩ := hu.symm.dvd
  have hU : u = 1+3*k := by omega
  have hc : IsCoprime (3 : ℤ) u := ⟨-k, 1, by rw [hU]; ring⟩
  obtain ⟨a,b,he⟩ := hc.pow_left (m := N)
  have hz : (3 : ZMod (3^N))^N = 0 := by
    have hzero := ZMod.natCast_self (3^N)
    push_cast at hzero
    exact hzero
  have hh := congrArg (fun x : ℤ => (x : ZMod (3^N))) he
  push_cast at hh
  rw [hz,mul_zero,zero_add] at hh
  exact IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans hh)

/-- Exact same-square-class output fibre invariance: the reduced deep-square
experiment has identical counts after any common readout relabeling. -/
theorem square_class_observation_fibres {Y : Type*} [DecidableEq Y]
    (a b : ℤ) (ha : ¬ (3:ℤ) ∣ a) (hab : a ≡ b [ZMOD 3])
    (n : ℕ) (readout : ZMod (3^(n+1)) → Y) (g : Y) :
    (Finset.univ.filter (fun x : ZMod (3^(n+1)) => readout ((a:ZMod (3^(n+1)))*x^2)=g)).card =
    (Finset.univ.filter (fun x : ZMod (3^(n+1)) => readout ((b:ZMod (3^(n+1)))*x^2)=g)).card := by
  obtain ⟨u,hu,he⟩ := exists_unit_square_ratio a b ha hab n
  let R := ZMod (3^(n+1))
  let v : R := (u:ZMod (3^(n+1)))
  have hv : IsUnit v := unit_cast_three u hu (n+1)
  have he' : (a:R)*v^2 = (b:R) := by
    have hcast := (ZMod.intCast_eq_intCast_iff (a*u^2) b (3^(n+1))).mpr
      (by exact_mod_cast he)
    push_cast at hcast
    exact hcast
  symm
  apply Finset.card_bij (fun x _ => v*x)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [show (a:R)*(v*x)^2 = ((a:R)*v^2)*x^2 by ring, he']
    exact hx
  · intro x hx y hy eqv
    exact hv.mul_left_cancel eqv
  · intro y hy
    have hInv := ZMod.mul_inv_of_unit v hv
    have hxy : v*(v⁻¹*y) = y := by rw [←mul_assoc,hInv,one_mul]
    refine ⟨v⁻¹*y, ?_, hxy⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hy ⊢
    rw [←he', ←show (a:R)*(v*(v⁻¹*y))^2=((a:R)*v^2)*(v⁻¹*y)^2 by ring,hxy]
    exact hy


private theorem scaled_cast_val (s e h : ℕ) (hs : s ≤ e+h) (z : ℤ) :
    (3:ZMod (3^s))^e * (((z : ZMod (3^h)).val : ℕ) : ZMod (3^s)) =
      (3:ZMod (3^s))^e * (z : ZMod (3^s)) := by
  have hlo : ((((z : ZMod (3^h)).val : ℕ) : ℤ) : ZMod (3^h)) = (z : ZMod (3^h)) := by
    push_cast
    exact ZMod.natCast_zmod_val _
  obtain ⟨k,hk⟩ := ((ZMod.intCast_eq_intCast_iff _ z (3^h)).mp hlo).dvd
  push_cast at hk
  have hd : (3:ℤ)^s ∣ (3:ℤ)^e * z - (3:ℤ)^e * ((z : ZMod (3^h)).val : ℤ) := by
    rw [←mul_sub, hk, ←mul_assoc, ←pow_add]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ hs) _
  have hh : (3:ℤ)^e * ((z : ZMod (3^h)).val : ℤ) ≡ (3:ℤ)^e * z [ZMOD (3:ℤ)^s] :=
    Int.modEq_iff_dvd.mpr hd
  have hc := (ZMod.intCast_eq_intCast_iff _ _ (3^s)).mpr (by exact_mod_cast hh)
  push_cast at hc
  exact hc

/-- Readout of the deep projected slope z: the coefficient unit is eta,
and the vanished powers are accounted for by e=d+2J. -/
def deepGap (s e h : ℕ) (eta : ℤ) (z : ZMod (3^h)) : ZMod (3^s) :=
  let t : ZMod (3^s) := (3:ZMod (3^s))^e * (eta : ZMod (3^s)) * (z.val : ZMod (3^s))^2
  16*t * ((1-t)^2)⁻¹

/-- Every literal deep-gap fibre has the same size for two unit coefficients
with equal ternary square class, after any common precision truncation
s ≤ e+h. Includes the saturated and trivial-domain cases. -/
theorem deep_gap_same_unit_class
    (a b : ℤ) (ha : ¬ (3:ℤ) ∣ a) (hab : a ≡ b [ZMOD 3])
    (s e h : ℕ) (hs : s ≤ e+h) (g : ZMod (3^s)) :
    (Finset.univ.filter (fun z : ZMod (3^h) => deepGap s e h a z = g)).card =
    (Finset.univ.filter (fun z : ZMod (3^h) => deepGap s e h b z = g)).card := by
  cases h with
  | zero =>
    have he : ∀ z : ZMod (3^0), z.val = 0 := by
      intro z
      have hz : z.val < 3^0 := ZMod.val_lt z
      omega
    simp [deepGap,he]
  | succ h =>
    let readout : ZMod (3^(h+1)) → ZMod (3^s) := fun w =>
      let t := (3:ZMod (3^s))^e * (w.val : ZMod (3^s))
      16*t * ((1-t)^2)⁻¹
    have hf (a' : ℤ) (z : ZMod (3^(h+1))) :
        readout ((a':ZMod (3^(h+1))) * z^2) = deepGap s e (h+1) a' z := by
      have hval : ((a':ZMod (3^(h+1))) * z^2) =
          ((a'*(z.val:ℤ)^2 : ℤ) : ZMod (3^(h+1))) := by
        push_cast
        rw [ZMod.natCast_zmod_val]
      unfold readout deepGap
      simp only
      rw [hval, scaled_cast_val s e (h+1) hs]
      push_cast
      simp only [mul_assoc]
    have he := square_class_observation_fibres a b ha hab h readout g
    simpa only [hf] using he


private theorem unit_cast_coeff (a : ℤ) (ha : ¬ (3:ℤ) ∣ a) (s : ℕ) :
    IsUnit (a : ZMod (3^s)) := by
  have hr : a % 3 = 1 ∨ a % 3 = 2 := by
    have hn : a % 3 ≠ 0 := fun e => ha (Int.dvd_iff_emod_eq_zero.mpr e)
    omega
  rcases hr with h|h
  · exact unit_cast_three a (by simp [Int.ModEq,h]) s
  · have hh : -a ≡ 1 [ZMOD 3] := by
      change (-a)%3 = 1%3
      omega
    simpa using (unit_cast_three (-a) hh s).neg

private theorem pow_three_dvd_scaled_square (s e z : ℕ) :
    (3:ℕ)^s ∣ 3^e*z^2 ↔ 3^((s-e+1)/2) ∣ z := by
  by_cases h : s ≤ e
  · rw [Nat.sub_eq_zero_of_le h]
    simp only [Nat.zero_add, show 1/2=0 by decide, pow_zero, one_dvd, iff_true]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ h) _
  · have hs : s = e+(s-e) := by omega
    nth_rw 1 [hs, pow_add]
    rw [Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by decide : 0 < 3))]
    by_cases hz : z = 0
    · simp [hz]
    have hz2 : z^2 ≠ 0 := pow_ne_zero _ hz
    rw [(Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 3) hz2),
      (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 3) hz),
      Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]
    omega

private theorem deep_gap_zero_iff
    (eta : ℤ) (ha : ¬ (3:ℤ) ∣ eta)
    (s e h : ℕ) (he : 0 < e) (z : ZMod (3^h)) :
    deepGap s e h eta z = 0 ↔ 3^((s-e+1)/2) ∣ z.val := by
  let R := ZMod (3^s)
  let t : R := (3:R)^e*(eta:R)*(z.val:R)^2
  have hdv : (3:ℤ) ∣ (3:ℤ)^e * eta * (z.val:ℤ)^2 := by
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ he) _) _
  have hmod : (1:ℤ) - (3:ℤ)^e * eta * (z.val:ℤ)^2 ≡ 1 [ZMOD 3] := by
    simpa using (Int.ModEq.refl (1:ℤ)).sub (Int.modEq_zero_iff_dvd.mpr hdv)
  have hU : IsUnit (1-t) := by
    have hu := unit_cast_three _ hmod s
    push_cast at hu
    exact hu
  have hD : IsUnit ((1-t)^2) := hU.pow 2
  have hinv := ZMod.mul_inv_of_unit ((1-t)^2) hD
  have h16 : IsUnit (16:R) := by simpa using unit_cast_three 16 (by decide) s
  have hEta : IsUnit (eta:R) := unit_cast_coeff eta ha s
  change 16*t*((1-t)^2)⁻¹ = 0 ↔ _
  have hg : 16*t*((1-t)^2)⁻¹ = 0 ↔ t=0 := by
    constructor
    · intro hz
      have hh := congrArg (fun x : R => x*((1-t)^2)) hz
      rw [zero_mul, mul_assoc, mul_comm ((1-t)^2)⁻¹, hinv, mul_one] at hh
      exact h16.mul_left_cancel (by simpa using hh)
    · intro hz
      simp [hz]
  rw [hg]
  have ht : t=0 ↔ (3:R)^e*(z.val:R)^2=0 := by
    unfold t
    rw [show (3:R)^e*(eta:R)*(z.val:R)^2 = (eta:R)*((3:R)^e*(z.val:R)^2) by ring]
    constructor
    · intro hz
      exact hEta.mul_left_cancel (by simpa using hz)
    · intro hz
      rw [hz,mul_zero]
  rw [ht, ←show ((3^e*z.val^2:ℕ):R) = (3:R)^e*(z.val:R)^2 by dsimp [R]; push_cast; rfl,
    ZMod.natCast_eq_zero_iff]
  exact pow_three_dvd_scaled_square s e z.val


/-- The exact deep-zero fibre count includes every truncated and saturated
precision; no division by a nonunit is used. -/
theorem deep_zero_fibre_card
    (eta : ℤ) (ha : ¬ (3:ℤ) ∣ eta)
    (s e h : ℕ) (he : 0 < e) (hs : s ≤ e+h) :
    (Finset.univ.filter (fun z : ZMod (3^h) => deepGap s e h eta z = 0)).card =
      3^(h-(s-e+1)/2) := by
  let k := (s-e+1)/2
  have hk : k ≤ h := by
    dsimp [k]
    omega
  let M : ℕ := 3^k
  let N : ℕ := 3^(h-k)
  have hM : 0 < M := Nat.pow_pos (by decide)
  have hprod : 3^h = M*N := by
    unfold M N
    rw [←pow_add, Nat.add_sub_of_le hk]
  change _ = N
  rw [←Finset.card_range N]
  apply Finset.card_bij (fun z _ => z.val / M)
  · intro z hz
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hM).mpr
    calc z.val < 3^h := ZMod.val_lt z
      _ = M*N := hprod
      _ = N*M := mul_comm _ _
  · intro z hz w hw eqv
    apply ZMod.val_injective
    have hz' : M ∣ z.val := (deep_gap_zero_iff eta ha s e h he z).mp
      (Finset.mem_filter.mp hz).2
    have hw' : M ∣ w.val := (deep_gap_zero_iff eta ha s e h he w).mp
      (Finset.mem_filter.mp hw).2
    calc
      z.val = M*(z.val/M) := (Nat.mul_div_cancel' hz').symm
      _ = M*(w.val/M) := by rw [eqv]
      _ = w.val := Nat.mul_div_cancel' hw'
  · intro y hy
    let z : ZMod (3^h) := (M*y : ℕ)
    have hlt : M*y < 3^h := by
      rw [hprod]
      exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hy) hM
    have hval : z.val = M*y := ZMod.val_cast_of_lt hlt
    refine ⟨z, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      apply (deep_gap_zero_iff eta ha s e h he z).mpr
      change M ∣ z.val
      rw [hval]
      exact dvd_mul_right _ _
    · rw [hval, Nat.mul_div_cancel_left _ hM]
end D5.S3.Arith.CyclotomicFields.ExceptionalDeepHistogram
