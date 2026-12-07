/- GID: D5/S3/Geometry/UnitQuaternions/UnequalDeletionGains
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/UnequalDeletionGains
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Unequal deletion gains bound parity error with sharp coefficients on the exposure cube. -/
import D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity

noncomputable section
open scoped BigOperators symmDiff
namespace D5.S3.Geometry.UnitQuaternions.UnequalDeletionGains
open D5.S3.Geometry.UnitQuaternions.BilateralPuncturedParity (Route antisym pageMass toggle toggleInv)
open D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity

namespace Slice

variable {m : ℕ}

/-- Complement a mask when necessary so that the path leaves `k` fixed. -/
private def avoid (k : Fin m) (u : Route m) : Route m :=
  if k ∈ u then uᶜ else u

private theorem avoid_subset (k : Fin m) (u : Route m) :
    avoid k u ⊆ Finset.univ.erase k := by
  have hk : k ∉ avoid k u := by
    by_cases h : k ∈ u <;> simp [avoid, h]
  intro i hi
  exact Finset.mem_erase.mpr ⟨fun h => hk (h ▸ hi), Finset.mem_univ i⟩

private theorem mem_avoid_tau (k i : Fin m) (hik : i ≠ k) (u : Route m) :
    i ∈ avoid k (toggle i u) ↔ i ∉ avoid k u := by
  by_cases hk : k ∈ u <;> by_cases hi : i ∈ u <;> simp [avoid, toggle, hk, hi, Ne.symm hik]

private theorem sum_avoid_indicator (k i : Fin m) (hik : i ≠ k) (a : ℝ) :
    (∑ u : Route m, if i ∈ avoid k u then a else 0) =
      (Fintype.card (Route m) : ℝ) * (a / 2) := by
  let w (u : Route m) : ℝ := if i ∈ avoid k u then a else 0
  change (∑ u : Route m, w u) = _
  have hperm : (∑ u : Route m, w (toggle i u)) = ∑ u : Route m, w u :=
    Equiv.sum_comp ((toggleInv i).toPerm (toggle i)) w
  have hpoint (u : Route m) : w u + w (toggle i u) = a := by
    simp only [w, mem_avoid_tau k i hik]
    by_cases h : i ∈ avoid k u <;> simp [h]
  have htotal : (∑ u : Route m, w u) + (∑ u : Route m, w u) =
      (Fintype.card (Route m) : ℝ) * a := by
    calc
      (∑ u : Route m, w u) + (∑ u : Route m, w u) =
          (∑ u : Route m, w u) + (∑ u : Route m, w (toggle i u)) :=
        congrArg (fun t : ℝ => (∑ u : Route m, w u) + t) hperm.symm
      _ = ∑ u : Route m, (w u + w (toggle i u)) := by rw [Finset.sum_add_distrib]
      _ = _ := by simp only [hpoint, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

/-- The total over ordered pairs is bounded by the average path cost times the cube size. -/
private theorem sum_pairwise_le (e : Experiment) (hf : ∀ x, twist e.masses xᶜ = twist e.masses x)
    (k : Fin e.length) :
    (∑ x, ∑ y, |twist e.masses x - twist e.masses y|) ≤ (Fintype.card (Route e.length) : ℝ) *
      ((∑ i ∈ Finset.univ.erase k, 4*measured e i) / 2) := by
  classical
  let f := twist e.masses
  let edge := fun i => 4*measured e i
  let cost (u : Route e.length) (i : Fin e.length) : ℝ := if i ∈ avoid k u then edge i else 0
  have hvalue (u x : Route e.length) : f (x ∆ avoid k u) = f (x ∆ u) := by
    by_cases mem : k ∈ u
    · rw [avoid,ite_eq_left mem]
      have flip : x ∆ uᶜ = (x ∆ u)ᶜ := by
        ext i
        simp only [Finset.mem_symmDiff,Finset.mem_compl]
        tauto
      exact (congrArg f flip).trans (hf _)
    · rw [avoid,ite_eq_right mem]
  have hpath (u : Route e.length) :
      (∑ x, |f x - f (x ∆ u)|) ≤ ∑ i ∈ Finset.univ.erase k, cost u i := by
    have hfilter : (Finset.univ.erase k).filter (fun i => i ∈ avoid k u) = avoid k u := by
      ext i
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun hi => ⟨avoid_subset k u hi, hi⟩⟩
    simp only [cost, ← Finset.sum_filter, hfilter]
    have bound := (twist_translation_readout e).2.2.2 (avoid k u)
    change (∑ x, |f x - f (x ∆ avoid k u)|) ≤ ∑ i ∈ avoid k u, edge i at bound
    simpa only [hvalue] using bound
  calc
    (∑ x, ∑ y, |f x - f y|) = ∑ x, ∑ u, |f x - f (x ∆ u)| := by
      apply Finset.sum_congr rfl
      intro x _
      let add : Route e.length ≃ Route e.length :=
        ⟨fun u => x ∆ u, fun u => x ∆ u, fun u => symmDiff_symmDiff_cancel_left x u,
          fun u => symmDiff_symmDiff_cancel_left x u⟩
      exact (add.sum_comp (fun y => |f x - f y|)).symm
    _ = ∑ u, ∑ x, |f x - f (x ∆ u)| := Finset.sum_comm
    _ ≤ ∑ u, ∑ i ∈ Finset.univ.erase k, cost u i :=
      Finset.sum_le_sum fun u _ => hpath u
    _ = ∑ i ∈ Finset.univ.erase k, ∑ u, cost u i := Finset.sum_comm
    _ = ∑ i ∈ Finset.univ.erase k, (Fintype.card (Route e.length) : ℝ) * (edge i / 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact sum_avoid_indicator k i (Finset.ne_of_mem_erase hi) (edge i)
    _ = _ := by rw [← Finset.mul_sum, ← Finset.sum_div]

/-- A complement-invariant function has a center controlled by the edges outside `k`. -/
private theorem exists_center (e : Experiment) (hf : ∀ x, twist e.masses xᶜ = twist e.masses x)
    (k : Fin e.length) :
    ∃ c : ℝ, (∑ x, |twist e.masses x - c|) ≤ (∑ i ∈ Finset.univ.erase k, 4*measured e i)/2 := by
  classical
  let f := twist e.masses
  let bound : ℝ := (∑ i ∈ Finset.univ.erase k, 4*measured e i) / 2
  change ∃ c : ℝ, (∑ x : Route e.length, |f x - c|) ≤ bound
  by_contra! h
  have hlt : (∑ _y : Route e.length, bound) < ∑ y : Route e.length, ∑ x : Route e.length, |f x - f y| :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun y _ => h (f y)
  rw [Finset.sum_comm] at hlt
  exact (not_lt_of_ge (sum_pairwise_le e hf k)) (by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hlt)

end Slice

namespace BestCenter
private theorem exists_best_center_mem {X : Type*} (s : Finset X) (hs : s.Nonempty) (f : X → ℝ) :
    ∃ x ∈ s, ∀ d : ℝ, (∑ y ∈ s, |f y - f x|) ≤ ∑ y ∈ s, |f y - d| := by
  classical
  revert hs
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs
    obtain ⟨lo, hlo, hmin⟩ := Finset.exists_min_image s f hs
    obtain ⟨hi, hhi, hmax⟩ := Finset.exists_max_image s f hs
    by_cases hlt : f lo < f hi
    · have hne : hi ≠ lo := fun h => hlt.ne (congrArg f h.symm)
      have hhi' : hi ∈ s.erase lo := Finset.mem_erase.mpr ⟨hne, hhi⟩
      let rest := (s.erase lo).erase hi
      have hrest : rest ⊂ s := Finset.ssubset_of_subset_of_ssubset
        (Finset.erase_subset hi _) (Finset.erase_ssubset hlo)
      have hsplit (d : ℝ) :
          (∑ y ∈ s, |f y - d|) = |f lo - d| + |f hi - d| + ∑ y ∈ rest, |f y - d| := by
        dsimp only [rest]
        rw [add_assoc, Finset.add_sum_erase (s.erase lo) (fun y => |f y - d|) hhi',
          Finset.add_sum_erase s (fun y => |f y - d|) hlo]
      have hcenter : ∃ x ∈ s, ∀ d : ℝ,
          (∑ y ∈ rest, |f y - f x|) ≤ ∑ y ∈ rest, |f y - d| := by
        by_cases hr : rest.Nonempty
        · obtain ⟨x, hx, hopt⟩ := ih rest hrest hr
          exact ⟨x, hrest.subset hx, hopt⟩
        · exact ⟨lo, hlo, by simp [Finset.not_nonempty_iff_eq_empty.mp hr]⟩
      obtain ⟨x, hx, hopt⟩ := hcenter
      refine ⟨x, hx, fun d => ?_⟩
      -- Between the extreme observations, the sum of the two distances is their difference.
      have hpair : |f lo - f x| + |f hi - f x| ≤ |f lo - d| + |f hi - d| := by
        rw [abs_of_nonpos (sub_nonpos.mpr (hmin x hx)),
          abs_of_nonneg (sub_nonneg.mpr (hmax x hx))]
        have htriangle := abs_sub_le (f hi) d (f lo)
        rw [abs_of_nonneg (sub_nonneg.mpr hlt.le), abs_sub_comm d (f lo)] at htriangle
        linarith only [htriangle]
      rw [hsplit (f x), hsplit d]
      exact add_le_add hpair (hopt d)
    · refine ⟨lo, hlo, fun d => Finset.sum_le_sum ?_⟩
      intro x hx
      have heq : f x = f lo := le_antisymm ((hmax x hx).trans (le_of_not_gt hlt)) (hmin x hx)
      rw [heq, sub_self, abs_zero]
      exact abs_nonneg _

/-- The total absolute deviation on a nonempty finite type attains its global minimum. -/
private theorem exists_best_center {X : Type*} [Fintype X] [Nonempty X] (f : X → ℝ) :
    ∃ c : ℝ, ∀ d : ℝ, (∑ x, |f x - c|) ≤ ∑ x, |f x - d| := by
  obtain ⟨x, _, hopt⟩ := exists_best_center_mem Finset.univ Finset.univ_nonempty f
  exact ⟨f x, hopt⟩

end BestCenter

namespace WeightWitness

open D5.S3.Geometry.UnitQuaternions.BilateralPuncturedParity (Route antisym pageMass)
open D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity
  (deletionTV fullTV parityError spin twist)

local notation "χ" => D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity.Walsh.character

/-- The uniform weight on the routes with positive Walsh character at mode `A`. -/
def weight {m : ℕ} (A s : Route m) : ℝ :=
  (1 + χ A s) / (2 : ℝ) ^ m

private theorem abs_character {m : ℕ} (A s : Route m) : |χ A s| = 1 := by
  simp [Walsh.character, abs_pow]

private theorem sum_const_routes (m : ℕ) (a : ℝ) :
    (∑ _ : Route m, a) = (2 : ℝ) ^ m * a := by
  simp [Fintype.card_finset, nsmul_eq_mul]

private theorem weight_nonneg {m : ℕ} (A s : Route m) : 0 ≤ weight A s := by
  have lower := (abs_le.mp (le_of_eq (abs_character A s))).1
  apply div_nonneg _ (by positivity)
  linarith only [lower]

private theorem sum_weight {m : ℕ} (A : Route m) (hA : Odd A.card) :
    (∑ s : Route m, weight A s) = 1 := by
  have hsum : (∑ s : Route m, χ A s) = 0 := by
    let flip : Route m ≃ Route m := ⟨fun s => sᶜ,fun s => sᶜ,compl_compl,compl_compl⟩
    have h : (∑ s : Route m, χ A sᶜ) = ∑ s : Route m, χ A s := flip.sum_comp _
    simp_rw [Walsh.character_compl,hA.neg_one_pow,neg_one_mul,Finset.sum_neg_distrib] at h
    linarith only [h]
  simp only [weight, ← Finset.sum_div, Finset.sum_add_distrib, sum_const_routes, mul_one,
    hsum, add_zero]
  exact div_self (by positivity)

private theorem antisym_weight {m : ℕ} (A : Route m) (hA : Odd A.card) (s : Route m) :
    antisym (weight A) s = 2 * χ A s / (2 : ℝ) ^ m := by
  have hcompl : χ A sᶜ = -χ A s := by
    rw [Walsh.character_compl, hA.neg_one_pow, neg_one_mul]
  unfold antisym weight
  rw [hcompl, ← sub_div]
  congr 1
  ring

private theorem abs_antisym_weight {m : ℕ} (A : Route m) (hA : Odd A.card) (s : Route m) :
    |antisym (weight A) s| = 2 / (2 : ℝ) ^ m := by
  rw [antisym_weight A hA, abs_div, abs_mul, abs_character, mul_one,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2), abs_of_nonneg (by positivity)]

private theorem fullTV_weight {m : ℕ} (A : Route m) (hA : Odd A.card) :
    fullTV (weight A) = 1 := by
  change (∑ s : Route m, |antisym (weight A) s|) / 2 = 1
  simp_rw [abs_antisym_weight A hA]
  rw [sum_const_routes]
  field_simp

private def toggleEquiv {m : ℕ} (i : Fin m) : Route m ≃ Route m :=
  ⟨toggle i, toggle i, toggleInv i, toggleInv i⟩

private theorem sum_missing_coordinate {m : ℕ} (i : Fin m) (a : ℝ) :
    (∑ s : Route m, if i ∈ s then 0 else a) = (2 : ℝ) ^ m * a / 2 := by
  let f (s : Route m) := if i ∈ s then 0 else a
  have pair (s : Route m) : f s + f (toggle i s) = a := by
    by_cases hs : i ∈ s <;> simp [f, toggle, hs]
  have reindex : (∑ s : Route m, f (toggle i s)) = ∑ s : Route m, f s :=
    (toggleEquiv i).sum_comp f
  have total : (∑ s : Route m, f s) + (∑ s : Route m, f s) = (2 : ℝ) ^ m * a := by
    calc
      _ = ∑ s : Route m, (f s + f (toggle i s)) := by
        rw [Finset.sum_add_distrib, reindex]
      _ = _ := by simp_rw [pair, sum_const_routes]
  change (∑ s : Route m, f s) = _
  linarith only [total]

private theorem deletionTV_weight {m : ℕ} (A : Route m) (hA : Odd A.card) (i : Fin m) :
    deletionTV (weight A) i = if i ∈ A then 0 else 1 := by
  let w := weight A
  have pageDifference (s : Route m) :
      (pageMass w false s + pageMass w false (insert i s)) -
          (pageMass w true s + pageMass w true (insert i s)) =
        antisym w s + antisym w (insert i s) := by
    simp only [pageMass, Bool.false_eq_true, ite_false, ite_true, antisym]
    ring
  have characterInsert (s : Route m) (hs : i ∉ s) :
      χ A (insert i s) = if i ∈ A then -χ A s else χ A s := by
    simpa only [toggle, ite_eq_right hs] using Walsh.character_tau A s i
  change (∑ s : Route m, if i ∈ s then 0 else
    |(pageMass w false s + pageMass w false (insert i s)) -
      (pageMass w true s + pageMass w true (insert i s))|) / 2 = _
  simp_rw [pageDifference]
  change (∑ s : Route m, if i ∈ s then 0 else
    |antisym (weight A) s + antisym (weight A) (insert i s)|) / 2 = _
  by_cases hi : i ∈ A
  · have point (s : Route m) :
        (if i ∈ s then 0 else |antisym (weight A) s + antisym (weight A) (insert i s)|) =
          0 := by
      by_cases hs : i ∈ s
      · simp [hs]
      · simp [hs, antisym_weight A hA, characterInsert s hs, hi, mul_neg, neg_div]
    simp [point, hi]
  · have point (s : Route m) :
        (if i ∈ s then 0 else |antisym (weight A) s + antisym (weight A) (insert i s)|) =
          if i ∈ s then 0 else 4 / (2 : ℝ) ^ m := by
      by_cases hs : i ∈ s
      · simp [hs]
      · rw [ite_eq_right hs, ite_eq_right hs, antisym_weight A hA, antisym_weight A hA,
          characterInsert s hs, ite_eq_right hi, ← add_div, ← add_mul]
        rw [abs_div, abs_mul, abs_character, mul_one, abs_of_nonneg (by positivity),
          abs_of_nonneg (by positivity)]
        norm_num
    simp_rw [point, sum_missing_coordinate, ite_eq_right hi]
    field_simp
    norm_num

private theorem spin_mul_character {m : ℕ} (A s : Route m) :
    spin s * χ A s = χ Aᶜ s := by
  have hsdiff : s \ A = Aᶜ ∩ s := by
    rw [Finset.sdiff_eq_inter_compl, Finset.inter_comm]
  have hcard : (Aᶜ ∩ s).card + (A ∩ s).card = s.card := by
    rw [← hsdiff, Finset.inter_comm A s, Finset.card_sdiff_add_card_inter]
  have hspin : χ Aᶜ s * χ A s = spin s := by
    change (-1 : ℝ) ^ (Aᶜ ∩ s).card * (-1 : ℝ) ^ (A ∩ s).card = (-1 : ℝ) ^ s.card
    rw [← pow_add, hcard]
  have hsq : χ A s ^ 2 = 1 := Walsh.character_sq A s
  rw [← hspin, mul_assoc, ← pow_two, hsq, mul_one]

/-- Twisting the full signed page difference gives the complementary Walsh character. -/
private theorem twist_weight {m : ℕ} (A : Route m) (hA : Odd A.card) (s : Route m) :
    twist (weight A) s = 2 * χ Aᶜ s / (2 : ℝ) ^ m := by
  rw [twist, antisym_weight A hA, ← mul_div_assoc, mul_left_comm, spin_mul_character]

private theorem parityError_weight_zero {m : ℕ} (A : Route m) (hA : Odd A.card) :
    parityError (weight A) 0 = 1 := by
  simp only [parityError, zero_mul, sub_zero]
  change fullTV (weight A) = 1
  exact fullTV_weight A hA

private theorem parityError_weight_ge_one {m : ℕ} (A : Route m) (hA : Odd A.card)
    (hB : Aᶜ.Nonempty) (c : ℝ) : 1 ≤ parityError (weight A) c := by
  obtain ⟨i, hi⟩ := hB
  let t := twist (weight A)
  let loss (s : Route m) := |t s - c|
  -- Toggling a coordinate in the complementary mode pairs opposite twist signs.
  have opposite (s : Route m) : t (toggle i s) = -t s := by
    have hflip : χ Aᶜ (toggle i s) = -χ Aᶜ s := by
      simpa only [ite_eq_left hi] using Walsh.character_tau Aᶜ s i
    simp only [t, twist_weight A hA, hflip, mul_neg, neg_div]
  have magnitude (s : Route m) : |t s| = 2 / (2 : ℝ) ^ m := by
    change |twist (weight A) s| = _
    rw [twist_weight A hA, abs_div, abs_mul, abs_character, mul_one,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2), abs_of_nonneg (by positivity)]
  have pair (s : Route m) : 2 * (2 / (2 : ℝ) ^ m) ≤ loss s + loss (toggle i s) := by
    calc
      _ = |t s - t (toggle i s)| := by
        rw [opposite, sub_neg_eq_add, ← two_mul, abs_mul, abs_of_nonneg (by positivity),
          magnitude]
      _ ≤ _ := by
        simpa only [loss, abs_sub_comm c (t (toggle i s))] using
          (abs_sub_le (t s) c (t (toggle i s)))
  have reindex : (∑ s : Route m, loss (toggle i s)) = ∑ s : Route m, loss s :=
    (toggleEquiv i).sum_comp loss
  have total := Finset.sum_le_sum (s := Finset.univ) (fun s _ => pair s)
  rw [sum_const_routes, Finset.sum_add_distrib, reindex] at total
  have scale : (2 : ℝ) ^ m * (2 * (2 / (2 : ℝ) ^ m)) = 4 := by
    field_simp
    norm_num
  rw [scale] at total
  rw [(twist_translation_readout ⟨_,_⟩).1]
  change 1 ≤ (∑ s : Route m, loss s) / 2
  linarith only [total]

/-- An odd Walsh mode gives a normalized witness whose deletion TVs are the indicator
of its complement and whose minimum parity error is one. -/
private theorem parityWitness {m : ℕ} (A : Route m) (hA : Odd A.card) (hB : Aᶜ.Nonempty) :
    (∀ s, 0 ≤ weight A s) ∧
    (∑ s : Route m, weight A s) = 1 ∧
    fullTV (weight A) = 1 ∧
    (∀ i, deletionTV (weight A) i = if i ∈ A then 0 else 1) ∧
    parityError (weight A) 0 = 1 ∧
    (∀ c : ℝ, 1 ≤ parityError (weight A) c) :=
  ⟨weight_nonneg A, sum_weight A hA, fullTV_weight A hA, deletionTV_weight A hA,
    parityError_weight_zero A hA, parityError_weight_ge_one A hA hB⟩

end WeightWitness

private theorem deletion_nonneg {m : ℕ} (w : Route m → ℝ) (i : Fin m) : 0 ≤ deletionTV w i := by
  unfold deletionTV
  apply div_nonneg _ (by norm_num)
  exact Finset.sum_nonneg (fun _ _ => by split <;> positivity)

private theorem odd_best {m : ℕ} (w : Route m → ℝ) (hm : Odd m) :
    ∃ c : ℝ, (∀ d, parityError w c ≤ parityError w d) ∧
      2*parityError w c ≤ ∑ i, deletionTV w i ∧
      ∀ k : Fin m, parityError w c ≤ ∑ i∈Finset.univ.erase k,deletionTV w i := by
  obtain ⟨c,best⟩ := BestCenter.exists_best_center (twist w)
  have opt (d : ℝ) : parityError w c ≤ parityError w d := by
    rw [(twist_translation_readout ⟨_,w⟩).1,(twist_translation_readout ⟨_,w⟩).1];exact div_le_div_of_nonneg_right (best d) (by norm_num)
  obtain ⟨⟨d, median⟩, every⟩ := (noisy_punctured_parity ⟨m,w⟩).2.2.1 hm
  have hd := every d median
  change parityError w d ≤ (∑ i, deletionTV w i)/2 at hd
  refine ⟨c,opt,by linarith [opt d],?_⟩
  intro k
  have sym (x : Route m) : twist w xᶜ=twist w x := by rw [(twist_translation_readout ⟨m,w⟩).2.1 x,hm.neg_one_pow];ring
  obtain ⟨b,hb⟩ := Slice.exists_center ⟨m,w⟩ sym k
  change (∑ x,|twist w x-b|) ≤ (∑ i∈Finset.univ.erase k,4*deletionTV w i)/2 at hb
  rw [←Finset.mul_sum] at hb
  rw [(twist_translation_readout ⟨_,_⟩).1]
  linarith [best b]

private theorem combine {m : ℕ} (v g : Fin m → ℝ) (nn : ∀ i,0≤v i) (k : Fin m) (a b E : ℝ)
    (ha : 0≤a) (hab : a≤b) (light : a≤g k) (rest : ∀ i, i≠k → b≤g i)
    (full : 2*E≤∑ i,v i) (slice : E ≤ ∑ i∈Finset.univ.erase k,v i) :
    (a+b)*E ≤ ∑ i,g i*v i := by
  classical
  let S := Finset.univ.erase k
  have inc := mul_le_mul_of_nonneg_left full ha
  have omitted := mul_le_mul_of_nonneg_left slice (sub_nonneg.mpr hab)
  have pivot := mul_le_mul_of_nonneg_right light (nn k)
  have upper : b*(∑ i∈S,v i) ≤ ∑ i∈S,g i*v i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (rest i (Finset.ne_of_mem_erase hi)) (nn i))
  have total := Finset.sum_erase_add Finset.univ v (Finset.mem_univ k)
  have weighted := Finset.sum_erase_add Finset.univ (fun i => g i*v i) (Finset.mem_univ k)
  dsimp [S] at upper
  nlinarith only [inc,omitted,pivot,upper,weighted,congrArg (fun t : ℝ => a*t) total]

def weightedLaw (e : Experiment) (v : Fin e.length → ℝ) : Prop :=
  (∀ i, v i=deletionTV e.masses i) ∧
  (Even e.length → ∀ (g : Fin e.length → ℝ) (a : ℝ), 0≤a → (∀ i,a≤g i) →
    a*fullTV e.masses ≤ ∑ i,g i*v i) ∧
  (Odd e.length → ∃ c, (∀ d, parityError e.masses c ≤ parityError e.masses d) ∧
    (∀ k : Fin e.length, parityError e.masses c ≤ ∑ i∈Finset.univ.erase k,v i) ∧
    ∀ (g : Fin e.length → ℝ) (k : Fin e.length) (a b : ℝ), 0≤a → a≤b → a≤g k →
      (∀ i, i≠k → b≤g i) → (a+b)*parityError e.masses c ≤ ∑ i,g i*v i) ∧
  (∀ (m : ℕ) (B : Route m), B.Nonempty → Odd Bᶜ.card → ∃ w : Route m → ℝ,
    (∀ x,0≤w x) ∧ (∑ x,w x)=1 ∧ fullTV w=1 ∧ (parityError w 0=1) ∧
    (∀ c, 1≤parityError w c) ∧ (∀ i, deletionTV w i=if i∈B then 1 else 0) ∧
    ∀ g : Fin m→ℝ, (∑ i, g i*deletionTV w i)=∑ i∈B,g i)

/-- Unequal deletion gains bound full even-length error and odd-length error modulo parity.
Any odd-length minimizer supplied here is controlled even when one channel is ignored.
Normalized complementary parity laws realize the lowest one- or two-coordinate gain sums. -/
theorem unequal_deletion_gains (e : Experiment) : weightedLaw e (measured e) := by
  classical
  refine ⟨fun _ => rfl,?_,?_,?_⟩
  · intro hm g a ha lower
    have h := (noisy_punctured_parity e).2.1 hm
    have b := mul_le_mul_of_nonneg_left h ha
    rw [Finset.mul_sum] at b
    exact b.trans (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (lower i) (deletion_nonneg e.masses i)))
  · intro hm
    obtain ⟨c,opt,all,omitted⟩ := odd_best e.masses hm
    exact ⟨c,opt,omitted,fun g k a b ha hab hk hr => combine _ g (deletion_nonneg e.masses) k a b _ ha hab hk hr all (omitted k)⟩
  · intro m B ne odd
    have nc : (Bᶜ)ᶜ.Nonempty := by simpa using ne
    obtain ⟨nn,norm,full,tv,zero,lb⟩ := WeightWitness.parityWitness Bᶜ odd nc
    refine ⟨WeightWitness.weight Bᶜ,nn,norm,full,zero,lb,?_,?_⟩
    · intro i
      rw [tv]
      by_cases h : i∈B <;> simp [h]
    · intro g
      simp_rw [tv]
      simp [mul_ite]

end D5.S3.Geometry.UnitQuaternions.UnequalDeletionGains
