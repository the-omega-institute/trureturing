/- GID: D5/S0/Automata/ReporterPairDelay
   generality: G
   mirror-B: D5/B/S0/Automata/ReporterPairDelay
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For nonconstant clocks, the longest phase agreement determines the worst pairwise delay. -/

import Batteries.Tactic.OpenPrivate
import D5.S0.Automata.ReporterTestSuite

/-! Distinguishing arbitrary pairs in the periodic occurrence reporter.
The worst delay counts consumed bits. Each pair has its own experiment.
An empty family of distinct residual pairs has worst delay zero. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open D5.S0.Automata.PeriodicReport
open D5.S0.Automata.ReporterTestSuite
namespace D5.S0.Automata.ReporterPairDelay
open private desiredTraceNat_getElem?_take desiredTraceNat_getElem?_suffix
  desiredTraceNat_getElem?_suffix_time from
  D5.S0.Automata.ReporterTestSuite

variable {Y : Type}
def Common (A : ℕ → Y) (a b n : ℕ) : Prop := ∀ i, i < n → A (a + i) = A (b + i)
def RotationLengths (A : ℕ → Y) : Set ℕ :=
  {n | ∃ a b : ℕ, Common A a b n ∧ A (a + n) ≠ A (b + n)}
def Bound (w : Word) (A : ℕ → Y) (blank : Y) (n : ℕ) : Prop :=
  ∀ u v : Word, (∀ x : Word, x.length ≤ n → desiredTraceNat w A blank u x = desiredTraceNat w A blank v x) →
     desiredTraceNat w A blank u = desiredTraceNat w A blank v

/-- Attained minima over all pairs with different future traces. Insert zero
for the one-residual case, where there is no pair to distinguish. -/
def Delays (w : Word) (A : ℕ → Y) (blank : Y) : Set ℕ :=
  insert 0 {n | ∃ u v : Word, IsLeast
    {m : ℕ | ∃ x : Word, x.length = m ∧
      desiredTraceNat w A blank u x ≠ desiredTraceNat w A blank v x} n}

private theorem greatest_of_least_bound
    (w : Word) (A : ℕ → Y) (blank : Y) {D : ℕ}
    (h : IsLeast {n : ℕ | Bound w A blank n} D) :
    IsGreatest (Delays w A blank) D := by
  have hb : Bound w A blank D := h.1
  constructor
  · by_cases hz : D = 0
    · exact Or.inl hz
    right
    have hbad : ¬ Bound w A blank (D - 1) := by
      intro hprev
      have : D ≤ D - 1 := h.2 hprev
      omega
    unfold Bound at hbad
    simp only [not_forall, not_imp] at hbad
    obtain ⟨u, v, hagree, hdiff⟩ := hbad
    have hwit : ∃ x : Word, x.length ≤ D ∧
        desiredTraceNat w A blank u x ≠ desiredTraceNat w A blank v x := by
      by_contra! hmiss
      exact hdiff (hb u v hmiss)
    have hmin (x : Word)
        (hx : desiredTraceNat w A blank u x ≠ desiredTraceNat w A blank v x) :
        D ≤ x.length := by
      by_contra! hlt
      exact hx (hagree x (by omega))
    obtain ⟨x, hx, hne⟩ := hwit
    refine ⟨u, v, ⟨x, le_antisymm hx (hmin x hne), hne⟩, ?_⟩
    rintro _ ⟨y, rfl, hy⟩
    exact hmin y hy
  · rintro k (hk | ⟨u, v, hk⟩)
    · change k = 0 at hk
      omega
    by_contra! hlt
    obtain ⟨x, _, hne⟩ := hk.1
    apply hne
    refine congrFun (hb u v ?_) x
    intro y hy
    by_contra hn
    have : k ≤ y.length := hk.2 ⟨y, rfl, hn⟩
    omega

private def rotationCount (f : ℕ → ℕ) (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => rotationCount f s k + f (s + k)

private theorem rotationCount_shift (f : ℕ → ℕ) (s k : ℕ) :
    rotationCount f (s + 1) k + f s =
      rotationCount f s k + f (s + k) := by
  induction k with
  | zero => simp [rotationCount]
  | succ k ih =>
      simp only [rotationCount]
      rw [show s + 1 + k = s + (k + 1) by omega]
      omega

private theorem rotationCount_periodic (f : ℕ → ℕ) (q : ℕ)
    (hp : ∀ i, f (i + q) = f i) (s : ℕ) :
    rotationCount f s q = rotationCount f 0 q := by
  induction s with
  | zero => rfl
  | succ s ih =>
      have h := rotationCount_shift f s q
      rw [hp s] at h
      omega

private theorem rotationCount_congr (f : ℕ → ℕ) (a b k : ℕ)
    (h : ∀ i, i < k → f (a + i) = f (b + i)) :
    rotationCount f a k = rotationCount f b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [rotationCount]
      rw [ih (fun i hi => h i (by omega)), h k (by omega)]

private theorem rotation_cap (q : ℕ) (hq : 2 ≤ q) (A : ℕ → Y)
    (hp : ∀ n, A (n + q) = A n) {n : ℕ}
    (hn : n ∈ RotationLengths A) : n ≤ q - 2 := by
  classical
  obtain ⟨a, b, hc, hne⟩ := hn
  by_contra h
  have hlen : q - 1 ≤ n := by omega
  let r := n - (q - 1)
  have hr : r + (q - 1) = n := Nat.sub_add_cancel hlen
  let f : ℕ → ℕ := fun i => if A i = A (a + n) then 1 else 0
  have hfp : ∀ i, f (i + q) = f i := by
    intro i
    simp only [f, hp i]
  have hfull :
      rotationCount f (a + r) q = rotationCount f (b + r) q :=
    (rotationCount_periodic f q hfp (a + r)).trans
      (rotationCount_periodic f q hfp (b + r)).symm
  have hpre :
      rotationCount f (a + r) (q - 1) =
        rotationCount f (b + r) (q - 1) := by
    apply rotationCount_congr
    intro i hi
    have he := hc (r + i) (by omega)
    simp only [f, Nat.add_assoc, he]
  have hlast :
      rotationCount f (a + r) (q - 1) + f (a + n) =
        rotationCount f (b + r) (q - 1) + f (b + n) := by
    have he :
        rotationCount f (a + r) ((q - 1) + 1) =
          rotationCount f (b + r) ((q - 1) + 1) := by
      rw [show q - 1 + 1 = q by omega]
      exact hfull
    simpa only [rotationCount, Nat.add_assoc, hr] using he
  rw [hpre] at hlast
  have heq := Nat.add_left_cancel hlast
  simp [f, Ne.symm hne] at heq

private theorem rotation_isGreatest
    (q : ℕ) (hq : 2 ≤ q) (A : ℕ → Y)
    (hp : ∀ n, A (n + q) = A n)
    (hnc : ∃ a b, A a ≠ A b) :
    ∃ C, IsGreatest (RotationLengths A) C := by
  have hne : (RotationLengths A).Nonempty := by
    obtain ⟨a, b, hab⟩ := hnc
    exact ⟨0, a, b, fun i hi => by omega, by simpa using hab⟩
  classical
  let S := (Finset.range (q - 1)).filter (fun i => i ∈ RotationLengths A)
  have member (i : ℕ) : i ∈ S ↔ i ∈ RotationLengths A := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun hi => ⟨by
      have := rotation_cap q hq A hp hi
      omega, hi⟩⟩
  have hs : S.Nonempty := ⟨hne.choose, (member _).mpr hne.choose_spec⟩
  exact ⟨S.max' hs, (member _).mp (S.max'_mem hs),
    fun i hi => Finset.le_max' S i ((member _).mpr hi)⟩

private theorem rotation_eq_of_common
    (A : ℕ → Y) {C : ℕ}
    (hC : IsGreatest (RotationLengths A) C)
    (a b : ℕ) (h : Common A a b (C + 1)) :
    ∀ i, A (a + i) = A (b + i) := by
  classical
  intro i
  by_contra hi
  have hex : ∃ n, A (a + n) ≠ A (b + n) := ⟨i, hi⟩
  have hmem : Nat.find hex ∈ RotationLengths A := by
    refine ⟨a, b, ?_, Nat.find_spec hex⟩
    intro j hj
    exact not_not.mp (Nat.find_min hex hj)
  have hle : Nat.find hex ≤ C := hC.2 hmem
  exact Nat.find_spec hex (h _ (Nat.lt_succ_of_le hle))

private theorem sub_two_mem_rotationLengths_of_single_nonblank
    (A : ℕ → Y) (blank : Y) {q r : ℕ}
    (hq : 2 ≤ q) (hr : r < q)
    (hA : ∀ n, A n ≠ blank ↔ n % q = r) :
    q - 2 ∈ RotationLengths A := by
  have hblank : ∀ k : ℕ, 0 < k → k < q → A (r + k) = blank := by
    intro k hk hkq
    by_contra h
    have hm := (hA (r + k)).mp h
    by_cases hlt : r + k < q
    · rw [Nat.mod_eq_of_lt hlt] at hm
      omega
    · have he : r + k = (r + k - q) + q := by omega
      have hs : r + k - q < q := by omega
      rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt hs] at hm
      omega
  refine ⟨r + 1, r + 2, ?_, ?_⟩
  · intro i hi
    rw [Nat.add_assoc, Nat.add_assoc,
      hblank (1 + i) (by omega) (by omega),
      hblank (2 + i) (by omega) (by omega)]
  · have hmark : A (r + q) ≠ blank := by
      apply (hA (r + q)).mpr
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    rw [show r + 1 + (q - 2) = r + (q - 1) by omega,
        show r + 2 + (q - 2) = r + q by omega,
        hblank (q - 1) (by omega) (by omega)]
    exact Ne.symm hmark

private theorem desiredTraceNat_length_pairDelay
    (w : Word) (A : ℕ → Y) (blank : Y) (u x : Word) :
    (desiredTraceNat w A blank u x).length = x.length := by
  induction x generalizing u with
  | nil => simp [desiredTraceNat]
  | cons b x ih =>
      simp [desiredTraceNat, ih]

open Classical in
private theorem bound_of_rotationLengths
    (w : Word) (A : ℕ → Y) (blank : Y) {C : ℕ}
    (hc : IsGreatest (RotationLengths A) C)
    :
    Bound w A blank (max 1 w.length + C) := by
  intro u v h
  let D := max 1 w.length
  have hD₁ : 1 ≤ D := le_max_left _ _
  have hDw : w.length ≤ D := le_max_right _ _
  have hprobe : ∀ k : ℕ, D ≤ k → k ≤ D + C →
      A (u.length + k) = A (v.length + k) := by
    intro k hdk hkc
    let p : Word := List.replicate (k - w.length) default
    let z : Word := p ++ w
    have hz : z.length = k := by
      simp only [z, p, List.length_append, List.length_replicate]
      omega
    have hs : w <:+ z.take k := by
      have ht : z.take k = z := List.take_of_length_le (by omega)
      rw [ht]
      exact ⟨p, rfl⟩
    have he := congrArg (fun l : List Y => l[k - 1]?)
      (h z (by change z.length ≤ D + C; omega))
    change (desiredTraceNat w A blank u z)[k - 1]? =
      (desiredTraceNat w A blank v z)[k - 1]? at he
    rw [desiredTraceNat_getElem?_suffix_time w A blank u z k
          (by omega) (by omega) (by omega),
        desiredTraceNat_getElem?_suffix_time w A blank v z k
          (by omega) (by omega) (by omega),
        if_pos hs, if_pos hs] at he
    exact Option.some.inj he
  have hcommon : Common A (u.length + D) (v.length + D) (C + 1) := by
    intro i hi
    rw [Nat.add_assoc, Nat.add_assoc]
    exact hprobe (D + i) (by omega) (by omega)
  have hclock := rotation_eq_of_common A hc (u.length + D) (v.length + D) hcommon
  have hlate : ∀ k : ℕ, D ≤ k →
      A (u.length + k) = A (v.length + k) := by
    intro k hk
    have he := hclock (k - D)
    rw [Nat.add_assoc, Nat.add_assoc, Nat.add_sub_of_le hk] at he
    exact he
  funext x
  apply List.ext_getElem?
  intro i
  by_cases hi : i < x.length
  · by_cases hd : D ≤ i + 1
    · rw [desiredTraceNat_getElem?_suffix w A blank u x i hi (by omega),
          desiredTraceNat_getElem?_suffix w A blank v x i hi (by omega),
          hlate (i + 1) hd]
    · let z := x.take (i + 1)
      have hz : z.length = i + 1 := by
        simp only [z, List.length_take, Nat.min_eq_left hi]
      have ht : z.take (i + 1) = z :=
        List.take_of_length_le (by omega)
      have he := congrArg (fun l : List Y => l[i]?)
        (h z (by change z.length ≤ D + C; omega))
      change (desiredTraceNat w A blank u z)[i]? =
        (desiredTraceNat w A blank v z)[i]? at he
      rw [desiredTraceNat_getElem?_take w A blank u z i (by omega),
          desiredTraceNat_getElem?_take w A blank v z i (by omega),
          ht] at he
      rw [desiredTraceNat_getElem?_take w A blank u x i hi,
          desiredTraceNat_getElem?_take w A blank v x i hi]
      exact he
  · have hu : (desiredTraceNat w A blank u x).length ≤ i := by
      rw [desiredTraceNat_length_pairDelay]
      omega
    have hv : (desiredTraceNat w A blank v x).length ≤ i := by
      rw [desiredTraceNat_length_pairDelay]
      omega
    rw [List.getElem?_eq_none hu, List.getElem?_eq_none hv]

private theorem replicate_no_early_suffix
    (w : Word) (m : ℕ) (z : Word) (hz : z.length < w.length) :
    ¬ w <:+ (List.replicate m (!(w.headD false)) ++ z) := by
  cases w with
  | nil => simp at hz
  | cons b w =>
      simp only [List.headD_cons]
      rintro ⟨s, hs⟩
      have hl := congrArg List.length hs
      simp only [List.length_append, List.length_cons,
        List.length_replicate] at hl
      simp only [List.length_cons] at hz
      have hsm : s.length < m := by omega
      have hbit := congrArg (fun r : Word => r[s.length]?) hs
      have hleft :
          (s ++ b :: w)[s.length]? = some b := by
        rw [List.getElem?_append_right (by omega)]
        simp
      have hright :
          (List.replicate m (!b) ++ z)[s.length]? = some (!b) := by
        rw [List.getElem?_append_left (by simpa using hsm)]
        rw [List.getElem?_eq_getElem (by simpa using hsm)]
        simp
      change (s ++ b :: w)[s.length]? =
        (List.replicate m (!b) ++ z)[s.length]? at hbit
      rw [hleft, hright] at hbit
      cases b <;> simp at hbit

private theorem desiredTraceNat_replicate_early
    (w : Word) (A : ℕ → Y) (blank : Y)
    (m l : ℕ) (x : Word) (i : ℕ)
    (hi : i < x.length) (hd : i + 1 < w.length) :
    (desiredTraceNat w A blank
      (List.replicate m (!(w.headD false))) x)[i]? =
    (desiredTraceNat w A blank
      (List.replicate l (!(w.headD false))) x)[i]? := by
  have ht : (x.take (i + 1)).length < w.length := by
    rw [List.length_take, Nat.min_eq_left hi]
    exact hd
  rw [desiredTraceNat_getElem?_take _ _ _ _ _ _ hi,
      desiredTraceNat_getElem?_take _ _ _ _ _ _ hi]
  unfold desiredNat
  rw [if_neg (replicate_no_early_suffix w m _ ht),
      if_neg (replicate_no_early_suffix w l _ ht)]

private theorem periodic_shift_mul_aux
    (A : ℕ → Y) {q : ℕ} (hp : ∀ i, A (i + q) = A i)
    (r k : ℕ) :
    A (r + k * q) = A r := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, hp, ih]

open Classical in
private theorem bound_ge_of_mem_rotationLengths
    {w : Word} {A : ℕ → Y} {blank : Y} {n C q : ℕ}
    (hb : Bound w A blank n)
    (hC : C ∈ RotationLengths A)
    (hq : 0 < q) (hp : ∀ i, A (i + q) = A i) :
    max 1 w.length + C ≤ n := by
  obtain ⟨a, b, hab, hne⟩ := hC
  let D := max 1 w.length
  have hD : 1 ≤ D := le_max_left _ _
  have hd : w.length ≤ D := le_max_right _ _
  have hmul : D ≤ D * q := by
    simpa using Nat.mul_le_mul_left D hq
  let m := a + D * q - D
  let l := b + D * q - D
  let u : Word := List.replicate m (!(w.headD false))
  let v : Word := List.replicate l (!(w.headD false))
  have hu : u.length + D = a + D * q := by
    simp only [u, List.length_replicate, m]
    omega
  have hv : v.length + D = b + D * q := by
    simp only [v, List.length_replicate, l]
    omega
  have hua (j : ℕ) :
      A (u.length + (D + j)) = A (a + j) := by
    rw [show u.length + (D + j) = (a + j) + D * q by omega]
    exact periodic_shift_mul_aux A hp _ _
  have hvb (j : ℕ) :
      A (v.length + (D + j)) = A (b + j) := by
    rw [show v.length + (D + j) = (b + j) + D * q by omega]
    exact periodic_shift_mul_aux A hp _ _
  by_contra h
  change ¬ D + C ≤ n at h
  have hall :
      desiredTraceNat w A blank u = desiredTraceNat w A blank v := by
    apply hb u v
    intro x hx
    apply List.ext_getElem?
    intro i
    by_cases hi : i < x.length
    · by_cases he : i + 1 < w.length
      · exact desiredTraceNat_replicate_early w A blank m l x i hi he
      · have hwi : w.length ≤ i + 1 := by omega
        have hDi : D ≤ i + 1 := by
          exact max_le (by omega) hwi
        have hj : i + 1 - D < C := by omega
        have hclock :
            A (u.length + (i + 1)) = A (v.length + (i + 1)) := by
          have ht : D + (i + 1 - D) = i + 1 := by omega
          calc
            A (u.length + (i + 1)) =
                A (a + (i + 1 - D)) := by
                  simpa only [ht] using hua (i + 1 - D)
            _ = A (b + (i + 1 - D)) := hab _ hj
            _ = A (v.length + (i + 1)) := by
                  simpa only [ht] using (hvb (i + 1 - D)).symm
        rw [desiredTraceNat_getElem?_suffix w A blank u x i hi hwi,
            desiredTraceNat_getElem?_suffix w A blank v x i hi hwi,
            hclock]
    · rw [List.getElem?_eq_none (by
            rw [desiredTraceNat_length_pairDelay]
            omega),
          List.getElem?_eq_none (by
            rw [desiredTraceNat_length_pairDelay]
            omega)]
  let x : Word := List.replicate (D + C - w.length) false ++ w
  have hx : x.length = D + C := by
    simp only [x, List.length_append, List.length_replicate]
    omega
  have hs : w <:+ x.take (D + C) := by
    rw [List.take_of_length_le (by omega)]
    exact ⟨List.replicate (D + C - w.length) false, rfl⟩
  have heq :
      (desiredTraceNat w A blank u x)[D + C - 1]? =
      (desiredTraceNat w A blank v x)[D + C - 1]? := by
    rw [hall]
  rw [desiredTraceNat_getElem?_suffix_time w A blank u x (D + C)
        (by omega) (by omega) (by omega),
      desiredTraceNat_getElem?_suffix_time w A blank v x (D + C)
        (by omega) (by omega) (by omega),
      if_pos hs, if_pos hs, hua C, hvb C] at heq
  exact hne (Option.some.inj heq)

private theorem isLeast_bound_of_constant_active
    (w : Word) (A : ℕ → Y) (blank : Y)
    (hconst : ∀ i j : ℕ, A i = A j)
    (hactive : ∃ m, A m ≠ blank) :
    IsLeast {n : ℕ | Bound w A blank n} (w.length - 1) := by
  classical
  constructor
  · intro u v huv
    funext x
    apply List.ext_getElem?
    intro i
    by_cases hi : i < x.length
    · by_cases hd : w.length ≤ i + 1
      · rw [desiredTraceNat_getElem?_suffix w A blank u x i hi hd,
            desiredTraceNat_getElem?_suffix w A blank v x i hi hd,
            hconst (u.length + (i + 1)) (v.length + (i + 1))]
      · have ht : (x.take (i + 1)).length = i + 1 := by
          rw [List.length_take, Nat.min_eq_left hi]
        have hi' : i < (x.take (i + 1)).length := by omega
        have he := congrArg (fun ys : List Y => ys[i]?)
          (huv (x.take (i + 1)) (by omega))
        change (desiredTraceNat w A blank u (x.take (i + 1)))[i]? =
          (desiredTraceNat w A blank v (x.take (i + 1)))[i]? at he
        rw [desiredTraceNat_getElem?_take w A blank u _ i hi',
            desiredTraceNat_getElem?_take w A blank v _ i hi',
            List.take_take, Nat.min_self] at he
        rw [desiredTraceNat_getElem?_take w A blank u x i hi,
            desiredTraceNat_getElem?_take w A blank v x i hi]
        exact he
    · have hu : (desiredTraceNat w A blank u x).length ≤ i := by
        rw [desiredTraceNat_length_pairDelay]
        omega
      have hv : (desiredTraceNat w A blank v x).length ≤ i := by
        rw [desiredTraceNat_length_pairDelay]
        omega
      rw [List.getElem?_eq_none hu, List.getElem?_eq_none hv]
  · intro n hn
    change Bound w A blank n at hn
    by_contra! hlt
    have ht : w.tail.length = w.length - 1 := by simp
    have htne : w.tail ≠ [] := by
      intro he
      rw [he, List.length_nil] at ht
      omega
    obtain ⟨m, hm⟩ := hactive
    have ha : A w.length ≠ blank := (hconst w.length m).trans_ne hm
    have hf := (forced_iff_active w A blank w.tail ⟨[], rfl⟩ htne).mpr
      ⟨w.length, le_rfl, ha⟩
    obtain ⟨u, v, huv⟩ := hf
    have hall := hn u v (by
      intro x hx
      by_contra hne
      have hlen := ((huv x).mp hne).length_le
      omega)
    exact ((huv w.tail).mpr ⟨[], by simp⟩) (congrFun hall w.tail)

/-- The maximum of the pairwise least lengths for a constant active table. -/
theorem constant_delay (w : Word) (A : ℕ → Y) (blank : Y)
    (hp : ∀ i, A (i + 1) = A i) (ha : ∃ n, A n ≠ blank) :
    IsGreatest (Delays w A blank) (w.length - 1) := by
  have he (n : ℕ) : A n = A 0 := by
    induction n with
    | zero => rfl
    | succ n ih => exact (hp n).trans ih
  exact greatest_of_least_bound w A blank
    (isLeast_bound_of_constant_active w A blank (fun i j => (he i).trans (he j).symm) ha)

/-- For a nonconstant table the first possible internal report and the longest
common prefix of different rotations determine the maximum pairwise delay. -/
theorem periodic_delay (w : Word) (A : ℕ → Y) (blank : Y)
    (q : ℕ) (hq : 2 ≤ q) (hp : ∀ n, A (n + q) = A n)
    (hnc : ∃ a b, A a ≠ A b) :
    ∃ C, IsGreatest (RotationLengths A) C ∧ C ≤ q - 2 ∧
      IsGreatest (Delays w A blank) (max 1 w.length + C) := by
  obtain ⟨C, hc⟩ := rotation_isGreatest q hq A hp hnc
  refine ⟨C, hc, rotation_cap q hq A hp hc.1, greatest_of_least_bound w A blank ?_⟩
  exact ⟨bound_of_rotationLengths w A blank hc, fun _ hn =>
    bound_ge_of_mem_rotationLengths hn hc.1 (by omega : 0 < q) hp⟩

/-- The bound on the common prefix is attained by every single marker. -/
theorem single_marker_delay (w : Word) (A : ℕ → Y) (blank : Y)
    (q r : ℕ) (hq : 2 ≤ q) (hr : r < q) (hp : ∀ n, A (n + q) = A n)
    (hA : ∀ n, A n ≠ blank ↔ n % q = r) :
    IsGreatest (RotationLengths A) (q - 2) ∧
      IsGreatest (Delays w A blank) (max 1 w.length + (q - 2)) := by
  have hmem := sub_two_mem_rotationLengths_of_single_nonblank A blank hq hr hA
  have hc : IsGreatest (RotationLengths A) (q - 2) :=
    ⟨hmem, fun _ hn => rotation_cap q hq A hp hn⟩
  refine ⟨hc, greatest_of_least_bound w A blank ?_⟩
  exact ⟨bound_of_rotationLengths w A blank hc, fun _ hn =>
    bound_ge_of_mem_rotationLengths hn hc.1 (by omega : 0 < q) hp⟩

end D5.S0.Automata.ReporterPairDelay
