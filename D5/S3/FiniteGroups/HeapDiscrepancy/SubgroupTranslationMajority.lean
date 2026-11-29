/- GID: D5/S3/FiniteGroups/HeapDiscrepancy/SubgroupTranslationMajority
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/HeapDiscrepancy/SubgroupTranslationMajority
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Correct subgroup translation rows to a unique homomorphism. -/

module

public import OmegaBuild.Commands
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import OmegaMath.Algebra.Group.Basic

/-!
# Majority correction for subgroup translation rows

All counts are over ordered samples. The finite-sample argument uses only a finite set of
inputs and equality on outputs. The group argument uses the whole source and its translations.
-/

compile_only_with_mathlib

@[expose] public section

namespace D5.S3.FiniteGroups.HeapDiscrepancy.SubgroupTranslationMajority

open Finset

section FiniteSample

variable {X Y : Type*} [DecidableEq Y]

/-- The number of sample points with value `a`. -/
def fiberCount (s : Finset X) (f : X → Y) (a : Y) : ℕ :=
  (s.filter fun x => f x = a).card

/-- The number of ordered sample pairs with unequal outputs. -/
def disagreementCount (s : Finset X) (f : X → Y) : ℕ :=
  ((s ×ˢ s).filter fun xy => f xy.1 ≠ f xy.2).card

/-- A value occurring at strictly more than two thirds of the sample points. -/
def StrictMajority (s : Finset X) (f : X → Y) (a : Y) : Prop :=
  2 * s.card < 3 * fiberCount s f a

private theorem exists_mem_of_three_majorities (s : Finset X)
    (P Q R : X → Prop) [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (hp : 2 * s.card < 3 * (s.filter P).card)
    (hq : 2 * s.card < 3 * (s.filter Q).card)
    (hr : 2 * s.card < 3 * (s.filter R).card) :
    ∃ x ∈ s, P x ∧ Q x ∧ R x := by
  classical
  by_contra! hn
  let a := s.filter fun x => ¬ P x
  let b := s.filter fun x => ¬ Q x
  let c := s.filter fun x => ¬ R x
  have cover : s ⊆ (a ∪ b) ∪ c := by
    intro x hx
    by_cases hpx : P x
    · by_cases hqx : Q x
      · have hrx : ¬ R x := hn x hx hpx hqx
        simp [c, hx, hrx]
      · simp [b, hx, hqx]
    · simp [a, hx, hpx]
  have hcard := card_le_card cover
  have hab := card_union_le a b
  have habc := card_union_le (a ∪ b) c
  have ha : (s.filter P).card + a.card = s.card := card_filter_add_card_filter_not _
  have hb : (s.filter Q).card + b.card = s.card := card_filter_add_card_filter_not _
  have hc : (s.filter R).card + c.card = s.card := card_filter_add_card_filter_not _
  omega

/-- A value above the threshold is unique. -/
private theorem StrictMajority.unique {s : Finset X} {f : X → Y} {a b : Y}
    (ha : StrictMajority s f a) (hb : StrictMajority s f b) : a = b := by
  have ⟨x, _, hxa, hxb, _⟩ :=
    exists_mem_of_three_majorities s (fun x => f x = a) (fun x => f x = b)
      (fun x => f x = b) ha hb hb
  exact hxa.symm.trans hxb

/-- The least disagreement count for a sample without a two-thirds majority when
there are at least two sample points. A singleton has automatic majority. -/
def majorityCutoff (n : ℕ) : ℕ :=
  if n = 1 then 1 else 2 * (2 * n / 3) * (n - 2 * n / 3)

/-- Below the exact finite-size cutoff for ordered disagreement, a two-thirds majority
exists and is unique. -/
theorem existsUnique_strictMajority_of_disagreement {s : Finset X} {f : X → Y}
    (h : disagreementCount s f < majorityCutoff s.card) :
    ∃! a, StrictMajority s f a := by
  classical
  have hs : s.Nonempty := by
    by_contra! hn
    simp [hn, majorityCutoff] at h
  obtain ⟨x, _, hx⟩ := exists_max_image s (fun x => fiberCount s f (f x)) hs
  let a := f x
  let t := s.filter fun y => f y = a
  let u := s.filter fun y => f y ≠ a
  have htu : t.card + u.card = s.card := card_filter_add_card_filter_not _
  let collisions := ((s ×ˢ s).filter fun xy => f xy.1 = f xy.2).card
  have htotal : collisions + disagreementCount s f = s.card ^ 2 := by
    simpa [collisions, disagreementCount, pow_two] using
      card_filter_add_card_filter_not (s := s ×ˢ s) (fun xy : X × X => f xy.1 = f xy.2)
  have hsum : collisions = ∑ y ∈ s, fiberCount s f (f y) := by
    simp only [collisions, fiberCount, card_eq_sum_ones, sum_filter, sum_product, eq_comm]
  have hmax : collisions ≤ s.card * t.card := by
    calc
      collisions = _ := hsum
      _ ≤ ∑ _y ∈ s, t.card := sum_le_sum hx
      _ = _ := by simp
  let n := s.card
  let m := 2 * n / 3
  have hpos : 0 < n := card_pos.mpr hs
  have hmn : m ≤ n := by dsimp [m]; omega
  have hhalf : n ≤ 2 * t.card := by
    have hcut : 2 * majorityCutoff n ≤ n ^ 2 + 1 := by
      by_cases hone : n = 1
      · simp [hone, majorityCutoff]
      · simp only [majorityCutoff, ite_eq_right hone]
        change 2 * (2 * m * (n - m)) ≤ n ^ 2 + 1
        zify [hmn]
        nlinarith only [sq_nonneg ((n : ℤ) - 2 * m)]
    by_contra! hn
    have hmul := Nat.mul_le_mul_left n (Nat.le_of_lt hn)
    rw [← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc, ← pow_two] at hmul
    change collisions ≤ n * t.card at hmax
    change collisions + disagreementCount s f = n ^ 2 at htotal
    change disagreementCount s f < majorityCutoff n at h
    omega
  have hsplit : collisions ≤ t.card ^ 2 + u.card ^ 2 := by
    rw [hsum, ← sum_filter_add_sum_filter_not s (fun y => f y = a)]
    apply Nat.add_le_add
    · calc
        _ = ∑ _y ∈ t, t.card := by
          apply sum_congr rfl
          intro y hy
          have hy' := (mem_filter.mp hy).2
          simp [hy', t, fiberCount]
        _ = t.card ^ 2 := by simp [pow_two]
        _ ≤ _ := le_rfl
    · calc
        _ ≤ ∑ _y ∈ u, u.card := by
          apply sum_le_sum
          intro y hy
          have hy' := (mem_filter.mp hy).2
          apply card_le_card
          intro z hz
          rcases mem_filter.mp hz with ⟨hzs, hz⟩
          exact mem_filter.mpr ⟨hzs, fun hza => hy' (hz.symm.trans hza)⟩
        _ = u.card ^ 2 := by simp [pow_two]
  have ha : StrictMajority s f a := by
    change 2 * n < 3 * t.card
    by_contra! hn
    have hone : n ≠ 1 := by omega
    have htm : t.card ≤ m := by dsimp [m]; omega
    have hfactor : 0 ≤ ((m : ℤ) - t.card) * ((m : ℤ) + t.card - n) := by
      apply mul_nonneg <;> omega
    have hsum_eq : (t.card : ℤ) + u.card = n := by omega
    have hbound : collisions + majorityCutoff n ≤ n ^ 2 := by
      simp only [majorityCutoff, ite_eq_right hone]
      change collisions + 2 * m * (n - m) ≤ n ^ 2
      zify [hmn] at hsplit ⊢
      have hu : (u.card : ℤ) = n - t.card := by omega
      rw [hu] at hsplit
      nlinarith only [hsplit, hfactor]
    change collisions + disagreementCount s f = n ^ 2 at htotal
    change disagreementCount s f < majorityCutoff n at h
    omega
  exact ⟨a, ha, fun _ hb => hb.unique ha⟩

end FiniteSample


section Groups

variable {G H : Type*} [Group G] [Group H]

/-- The left derivative of a map between groups. -/
def leftDerivative (p : G → H) (h x : G) : H :=
  p (h * x) * (p x)⁻¹

private def targetOperations : Omega.AddGroup H :=
  Omega.AddGroup.ofOperations 1 (· * ·) Inv.inv

private theorem targetOperations_laws : (targetOperations (H := H)).Laws :=
  ⟨mul_assoc, one_mul, inv_mul_cancel⟩

/-- The product rule for left derivatives. -/
private theorem leftDerivative_mul (p : G → H) (h k x : G) :
    leftDerivative p (h * k) x = leftDerivative p h (k * x) * leftDerivative p k x := by
  have cancel : leftDerivative p h (k * x) * p (k * x) = p (h * (k * x)) :=
    Omega.AddGroup.subAddCancel targetOperations_laws _ _
  calc
    leftDerivative p (h * k) x = (leftDerivative p h (k * x) * p (k * x)) * (p x)⁻¹ := by
      rw [cancel]
      simp only [leftDerivative, mul_assoc]
    _ = _ := by rw [mul_assoc]; rfl

private theorem leftDerivative_eq_one_iff (p : G → H) (h x : G) :
    leftDerivative p h x = 1 ↔ p (h * x) = p x :=
  Omega.sub_eq_zero targetOperations targetOperations_laws

variable [Fintype G] [DecidableEq H]

/-- Number of ordered source pairs on which row `h` changes value. -/
def rowDisagreements (p : G → H) (h : G) : ℕ :=
  disagreementCount univ (leftDerivative p h)

/-- Total row disagreement count over the subgroup. -/
def totalDisagreements (p : G → H) (K : Subgroup G) [Fintype K] : ℕ :=
  ∑ k : K, rowDisagreements p (k : G)

private theorem card_filter_comp_equiv {X : Type*} [Fintype X] (e : Equiv.Perm X)
    (P : X → Prop) [DecidablePred P] :
    (univ.filter fun x => P (e x)).card = (univ.filter P).card := by
  conv_rhs => rw [← map_univ_equiv e, filter_map, card_map]
  rfl

private theorem rowDisagreements_mul_le (p : G → H) (h k : G) :
    rowDisagreements p h ≤ rowDisagreements p (h * k) + rowDisagreements p k := by
  classical
  let e := Equiv.mulLeft k
  let s : Finset (G × G) := univ
  let a := s.filter fun xy => leftDerivative p h (k * xy.1) ≠ leftDerivative p h (k * xy.2)
  let b := s.filter fun xy => leftDerivative p (h * k) xy.1 ≠ leftDerivative p (h * k) xy.2
  let c := s.filter fun xy => leftDerivative p k xy.1 ≠ leftDerivative p k xy.2
  have ha : a.card = rowDisagreements p h := by
    simpa only [a, s, rowDisagreements, disagreementCount, univ_product_univ, Equiv.prodCongr_apply,
      e, Equiv.coe_mulLeft, Prod.map_fst, Prod.map_snd] using
      card_filter_comp_equiv (e.prodCongr e)
        (fun xy : G × G => leftDerivative p h xy.1 ≠ leftDerivative p h xy.2)
  have hb : b.card = rowDisagreements p (h * k) := by
    simp only [b, s, rowDisagreements, disagreementCount, univ_product_univ]
  have hc : c.card = rowDisagreements p k := by
    simp only [c, s, rowDisagreements, disagreementCount, univ_product_univ]
  have habc : a ⊆ b ∪ c := by
    intro xy hxy
    have hn := (mem_filter.mp hxy).2
    by_contra! hbc
    have h1 : leftDerivative p (h * k) xy.1 = leftDerivative p (h * k) xy.2 := by
      simpa [b, s] using (not_or.mp (fun hb => hbc (mem_union.mpr hb))).1
    have h2 : leftDerivative p k xy.1 = leftDerivative p k xy.2 := by
      simpa [c, s] using (not_or.mp (fun hb => hbc (mem_union.mpr hb))).2
    rw [leftDerivative_mul, leftDerivative_mul, h2] at h1
    exact hn (mul_right_cancel h1)
  rw [← ha, ← hb, ← hc]
  exact (card_le_card habc).trans (card_union_le b c)

/-- Each subgroup row costs at most twice the mean row cost, in cleared-denominator form. -/
theorem card_mul_rowDisagreements_le (K : Subgroup G) [Fintype K] (h : K) (p : G → H) :
    Fintype.card K * rowDisagreements p h ≤ 2 * totalDisagreements p K := by
  calc
    _ = ∑ _k : K, rowDisagreements p h := by simp
    _ ≤ ∑ k : K, (rowDisagreements p ((h * k : K) : G) + rowDisagreements p k) := by
      exact sum_le_sum fun k _ => rowDisagreements_mul_le p h k
    _ = _ := by
      rw [sum_add_distrib, totalDisagreements, two_mul]
      rw [show (∑ k : K, rowDisagreements p ((h * k : K) : G)) =
          ∑ k : K, rowDisagreements p k from
        Equiv.sum_comp (Equiv.mulLeft h) (fun k : K => rowDisagreements p k)]

private theorem row_majorities_of_exact_bound (p : G → H) (K : Subgroup G) [Fintype K]
    (hm : 2 * totalDisagreements p K < Fintype.card K * majorityCutoff (Fintype.card G)) :
    ∀ h : K, ∃! a, StrictMajority univ (leftDerivative p h) a := by
  intro h
  apply existsUnique_strictMajority_of_disagreement
  exact Nat.lt_of_mul_lt_mul_left <| lt_of_le_of_lt (card_mul_rowDisagreements_le K h p) hm

/-- Strict row majorities give a unique correcting homomorphism. This construction works
for any map. Injectivity is a separate consequence of injectivity of the given map. -/
theorem existsUnique_majorityHom (p : G → H) (K : Subgroup G)
    (hm : ∀ h : K, ∃ a, StrictMajority univ (leftDerivative p h) a) :
    ∃! φ : K →* H, ∀ h : K, StrictMajority univ (leftDerivative p h) (φ h) := by
  classical
  choose mode hmode using hm
  have hmul (h k : K) : mode (h * k) = mode h * mode k := by
    let P (x : G) := leftDerivative p h (k * x) = mode h
    let Q (x : G) := leftDerivative p k x = mode k
    let R (x : G) := leftDerivative p ((h * k : K) : G) x = mode (h * k)
    have hp : 2 * (univ : Finset G).card < 3 * (univ.filter P).card := by
      rw [show (univ.filter P).card = fiberCount univ (leftDerivative p h) (mode h) from
        card_filter_comp_equiv (Equiv.mulLeft (k : G))
          (fun x => leftDerivative p h x = mode h)]
      exact hmode h
    obtain ⟨x, _, hp', hq', hr'⟩ :=
      exists_mem_of_three_majorities univ P Q R hp (hmode k) (hmode (h * k))
    change leftDerivative p h ((k : G) * x) = mode h at hp'
    change leftDerivative p k x = mode k at hq'
    change leftDerivative p ((h : G) * (k : G)) x = mode (h * k) at hr'
    rwa [leftDerivative_mul, hp', hq', eq_comm] at hr'
  have hone : mode 1 = 1 := by
    have he : mode 1 * mode 1 = mode 1 * 1 := by
      simpa only [one_mul, mul_one] using (hmul 1 1).symm
    exact mul_left_cancel he
  let φ : K →* H :=
    { toFun := mode
      map_one' := hone
      map_mul' := hmul }
  exact ⟨φ, hmode, fun ψ hψ => MonoidHom.ext fun h => (hψ h).unique (hmode h)⟩

/-- An injective map gives an injective majority correction on the subgroup. -/
private theorem majorityHom_injective (p : G → H) (K : Subgroup G) (hp : Function.Injective p)
    (φ : K →* H) (hm : ∀ h : K, StrictMajority univ (leftDerivative p h) (φ h)) :
    Function.Injective φ := by
  apply (injective_iff_map_eq_one φ).mpr
  intro h hh
  have hr := hm h
  rw [hh] at hr
  have hpos : 0 < fiberCount univ (leftDerivative p h) (1 : H) := by
    unfold StrictMajority at hr
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  have hy := hp ((leftDerivative_eq_one_iff p h x).mp (mem_filter.mp hx).2)
  apply Subtype.ext
  change (h : G) = 1
  apply mul_right_cancel (b := x)
  simpa only [one_mul] using hy

/-- The exact finite-size average bound gives a unique modal homomorphism.
Injectivity of the input implies injectivity of the modal homomorphism. -/
theorem majority_correction (K : Subgroup G) [Fintype K] (p : G → H)
    (hm : 2 * totalDisagreements p K < Fintype.card K * majorityCutoff (Fintype.card G)) :
    ∃! φ : K →* H, (∀ h : K, StrictMajority univ (leftDerivative p h) (φ h)) ∧
      (Function.Injective p → Function.Injective φ) := by
  obtain ⟨φ, hφ, hu⟩ := existsUnique_majorityHom p K
    fun h => (row_majorities_of_exact_bound p K hm h).exists
  exact ⟨φ, ⟨hφ, fun hp => majorityHom_injective p K hp φ hφ⟩, fun ψ hψ => hu ψ hψ.1⟩

end Groups

end D5.S3.FiniteGroups.HeapDiscrepancy.SubgroupTranslationMajority
