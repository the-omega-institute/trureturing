/- GID: D5/S3/Geometry/UnitQuaternions/BilateralPuncturedParity
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/BilateralPuncturedParity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Complete page asymmetry invisible at each one-exposure deletion is an odd-length parity character and requires at least half of all binary routes. -/
import D5.S3.Geometry.UnitQuaternions.BilateralThreeShutterParity
import Mathlib.Tactic

noncomputable section
open scoped Quaternion
namespace D5.S3.Geometry.UnitQuaternions.BilateralPuncturedParity
open D5.S3.Geometry.UnitQuaternions.BilateralThreeShutterParity (standard signedStandard relative gate gate2 gate49 rightAct rightInv)
open D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment

abbrev Route (m : ℕ) := Finset (Fin m)
def bit {m : ℕ} (s : Route m) (i : Fin m) : Bool := decide (i∈s)

private theorem opposite_std (a : Bool) : standard (!a) = -standard a := by
  have h := (D5.S3.Geometry.UnitQuaternions.BilateralThreeShutterParity.bilateral_three_shutter_parity
    (fun _ => 0)).1.1
  cases a <;> simp [standard,gate,h]

private theorem inject_std : Function.Injective standard := by
  intro a b eq
  cases a <;> cases b <;> try rfl
  all_goals
    have re := congrArg (fun q : ℍ[ℝ] => q.re) eq
    norm_num [standard,gate,gate2,gate49,run,unit,sign,Quaternion.re_mul,
      Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star] at re

private theorem rightAct_rightInv_eq_conj (g h : Gate) (v : ℍ[ℝ]) :
    rightAct h (rightInv g v) =
      (unit h.2 * star (unit g.2)) * v * star (unit h.2 * star (unit g.2)) := by
  simp only [rightAct, rightInv, star_mul, star_star, mul_assoc]

private theorem rightAct_rightInv_flip (a b : Bool) (v : ℍ[ℝ]) :
    rightAct (gate !b) (rightInv (gate !a) v) = rightAct (gate b) (rightInv (gate a) v) := by
  have relative_product (a b : Bool) :
      unit (gate !b).2 * star (unit (gate !a).2) =
        (if a = b then (1 : ℝ) else -1) • (unit (gate b).2 * star (unit (gate a).2)) := by
    cases a <;> cases b <;> ext <;>
      norm_num [gate, gate49, gate2, unit, sign, Quaternion.re_mul, Quaternion.imI_mul,
        Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
        Quaternion.imJ_star, Quaternion.imK_star]
  simp only [rightAct_rightInv_eq_conj, relative_product]
  split <;> simp

private theorem opposite_rel (a b : Bool) : relative (!a) (!b)=relative a b :=
  funext (rightAct_rightInv_flip a b)
/-- The instrument keeps all selected signed standards and all relative right frame maps. -/
def physical {m : ℕ} (mask : Route m) (page : Bool) (s : Route m) :
    ((i : ↥mask) → ℍ[ℝ]) × ((i j : ↥mask) → ℍ[ℝ] → ℍ[ℝ]) :=
  (fun i => signedStandard page (bit s i),fun i j => relative (bit s i) (bit s j))

private theorem flip_physical {m : ℕ} (mask s : Route m) :
    physical mask true s=physical mask false sᶜ := by
  have b (i : Fin m) : bit sᶜ i= !(bit s i) := by simp [bit]
  apply Prod.ext
  · funext i; simp [physical,signedStandard,b,opposite_std]
  · funext i j; simp [physical,b,opposite_rel]

private theorem physical_identifies {m : ℕ} (mask s t : Route m) :
    physical mask false s=physical mask false t ↔ s∩mask=t∩mask := by
  constructor
  · intro eq
    ext i
    by_cases mem : i∈mask
    · have h := congrFun (congrArg Prod.fst eq) ⟨i,mem⟩
      have b := inject_std h
      simpa [bit,mem] using b
    · simp [mem]
  · intro eq
    have b (i : ↥mask) : bit s i=bit t i := by
      have h := Finset.ext_iff.mp eq (i:Fin m)
      simp [bit,i.property] at h ⊢
      exact h
    apply Prod.ext
    · funext i; simp only [physical,b]
    · funext i j; simp only [physical,b]

/-- Mass in the chart of the positive signed standard array. -/
def pageMass {m : ℕ} (w : Route m → ℝ) (page : Bool) (s : Route m) : ℝ :=
  if page then w sᶜ else w s

/-- Positive and negative pages give the same mass after deleting each single exposure. -/
def allDeletions {m : ℕ} (observe : Bool → Route m → ℝ) : Prop :=
  ∀ (i : Fin m) (s : Route m), i∉s →
    observe false s + observe false (insert i s)=observe true s + observe true (insert i s)

def antisym {m : ℕ} (w : Route m→ℝ) (s : Route m) := w s-w sᶜ
def characterLaw {m : ℕ} (w : Route m→ℝ) : Prop :=
  ∀ s, antisym w s=(-1:ℝ)^s.card * antisym w ∅

private theorem deletion_edge {m : ℕ} (w : Route m→ℝ) :
    allDeletions (pageMass w) ↔
      ∀ (s : Route m) (i : Fin m), i∉s → antisym w (insert i s) = -antisym w s := by
  constructor
  · intro h s i hi
    have pair := h i s hi
    simp only [pageMass,Bool.false_eq_true,ite_false,ite_true] at pair
    unfold antisym
    linarith
  · intro h i s hi
    have edge := h s i hi
    unfold antisym at edge
    simp only [pageMass,Bool.false_eq_true,ite_false,ite_true]
    linarith

/-- The full parity character has a nonzero difference at every route if it has
one nonzero difference. This covers positive weights with overlapping page supports. -/
private theorem nonzero_everywhere {m : ℕ} {w : Route m→ℝ} (h : characterLaw w)
    (dist : ∃ s, w s≠w sᶜ) : ∀ s, w s≠w sᶜ := by
  obtain ⟨t,ht⟩ := dist
  have base : antisym w ∅ ≠ 0 := by
    intro z
    have e := h t
    rw [z,mul_zero] at e
    exact ht (sub_eq_zero.mp e)
  intro s eq
  have e := h s
  have zero : antisym w s=0 := sub_eq_zero.mpr eq
  rw [zero] at e
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) base e.symm

private theorem uniform_deletions {m : ℕ} (w : Route m→ℝ) (c : ℝ)
    (flat : ∀ (s : Route m) (i : Fin m), i∉s → w s+w (insert i s)=c) :
    allDeletions (pageMass w) := by
  intro i s hi
  have missing : i ∉ (insert i s)ᶜ := by simp
  have restore : insert i ((insert i s)ᶜ)=sᶜ := by ext j; by_cases h : j=i <;> simp_all
  have original := flat s i hi
  have reflected := flat ((insert i s)ᶜ) i missing
  rw [restore] at reflected
  simp only [pageMass,Bool.false_eq_true,ite_false,ite_true]
  linarith

/-- The mass of a signed physical letter at a selected subset of exposures, indexed
by the set of active one-bits on that subset. -/
def projectionMass {m : ℕ} (mask pattern : Route m) (obs : Route m → ℝ) : ℝ := by
  classical
  exact ∑ s : Route m, if s∩mask=pattern then obs s else 0

private def toggle {m : ℕ} (i : Fin m) (s : Route m) := if i∈s then s.erase i else insert i s

private theorem toggleInv {m : ℕ} (i : Fin m) : Function.Involutive (toggle i) := by
  intro s
  by_cases h : i∈s <;> simp [toggle,h]

private theorem sameProjection {m : ℕ} {mask : Route m} {i : Fin m} (miss : i∉mask) (s : Route m) :
    toggle i s ∩ mask = s ∩ mask := by
  ext j
  by_cases hi : i∈s <;> by_cases eq : j=i <;> simp_all [toggle]

private theorem all_proper {m : ℕ} {obs : Bool→Route m→ℝ} (blind : allDeletions obs)
    (mask pattern : Route m) (proper : mask≠Finset.univ) :
    projectionMass mask pattern (obs false) = projectionMass mask pattern (obs true) := by
  classical
  obtain ⟨i,miss⟩ : ∃ i : Fin m, i∉mask := by
    by_contra! h
    exact proper (Finset.eq_univ_of_forall h)
  let t := toggle i
  have tangent (s : Route m) : obs false s + obs false (t s)=obs true s + obs true (t s) := by
    by_cases hi : i∈s
    · have no : i∉s.erase i := Finset.notMem_erase _ _
      have b := blind i (s.erase i) no
      simpa [t,toggle,hi,Finset.insert_erase hi,add_comm] using b
    · simpa [t,toggle,hi] using blind i s hi
  let g (b : Bool) (s : Route m) : ℝ := if s∩mask=pattern then obs b s else 0
  have pairs (s : Route m) : g false s + g false (t s)=g true s + g true (t s) := by
    by_cases h : s∩mask=pattern <;> simp [g,t,sameProjection miss,h,tangent]
  let e : Route m ≃ Route m := ⟨t,t,toggleInv i,toggleInv i⟩
  have changeSum (b : Bool) : (∑ s : Route m, g b (t s))=∑ s : Route m, g b s :=
    e.sum_comp (g b)
  have eq := Finset.sum_congr (s₁:=Finset.univ) rfl (fun s _ => pairs s)
  simp only [Finset.sum_add_distrib,changeSum] at eq
  change (∑ s : Route m, g false s) = ∑ s : Route m, g true s
  linarith

private theorem character {m : ℕ} {f : Finset (Fin m) → ℝ}
    (edge : ∀ (s : Finset (Fin m)) (i : Fin m), i ∉ s → f (insert i s) = -f s)
    (s : Finset (Fin m)) : f s = (-1 : ℝ) ^ s.card * f ∅ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [edge s i hi, ih, Finset.card_insert_of_notMem hi, pow_succ, mul_neg_one, neg_mul]

private theorem even_forces_zero {m : ℕ} {w : Finset (Fin m) → ℝ} (hm : Even m)
    (h : ∀ s, antisym w s = (-1 : ℝ) ^ s.card * antisym w ∅) :
    ∀ s, w s = w sᶜ := by
  classical
  have huniv := h Finset.univ
  rw [Finset.card_fin, hm.neg_one_pow, one_mul] at huniv
  have hcompl : antisym w Finset.univ = -antisym w ∅ := by
    simp only [antisym, Finset.compl_univ, Finset.compl_empty, neg_sub]
  have hzero : antisym w ∅ = 0 := by
    linarith only [huniv, hcompl]
  intro s
  apply sub_eq_zero.mp
  change antisym w s = 0
  rw [h s, hzero, mul_zero]

private theorem character_converse {m : ℕ} {f : Route m → ℝ} {c : ℝ}
    (h : ∀ s, f s = (-1 : ℝ) ^ s.card * c) :
    ∀ (s : Route m) (i : Fin m), i ∉ s → f (insert i s) = -f s := by
  classical
  intro s i hi
  rw [h (insert i s), h s, Finset.card_insert_of_notMem hi, pow_succ, mul_neg_one, neg_mul]

/-- At least half of all subsets have positive weight if complementary weights always differ. -/
private theorem support_lower {m : ℕ} {w : Finset (Fin m) → ℝ}
    (hm : 0 < m) (nn : ∀ s, 0 ≤ w s) (hne : ∀ s, w s ≠ w sᶜ) :
    2 ^ (m - 1) ≤ (Finset.univ.filter (fun s => 0 < w s)).card := by
  let support := Finset.univ.filter (fun s => 0 < w s)
  let complemented := support.image (fun s => sᶜ)
  have cover : (Finset.univ : Finset (Finset (Fin m))) ⊆ support ∪ complemented := by
    intro s _
    apply Finset.mem_union.mpr
    by_cases hs : 0 < w s
    · left
      simp [support, hs]
    · right
      have hz : w s = 0 := le_antisymm (le_of_not_gt hs) (nn s)
      have hc : 0 < w sᶜ := by
        apply lt_of_le_of_ne (nn sᶜ)
        simpa only [hz] using hne s
      exact Finset.mem_image.mpr ⟨sᶜ, by simp [support, hc], compl_compl s⟩
  have card_complemented : complemented.card = support.card :=
    Finset.card_image_of_injective support compl_injective
  have hcard : 2 ^ m ≤ support.card + support.card := calc
    2 ^ m = (Finset.univ : Finset (Finset (Fin m))).card := by
      simp [Finset.card_univ]
    _ ≤ (support ∪ complemented).card := Finset.card_le_card cover
    _ ≤ support.card + complemented.card := Finset.card_union_le _ _
    _ = support.card + support.card := by rw [card_complemented]
  have hdouble : 2 ^ m = 2 ^ (m - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  rw [hdouble, Nat.mul_two] at hcard
  change 2 ^ (m - 1) ≤ support.card
  omega

noncomputable def weight {m : ℕ} (s : Finset (Fin m)) : ℝ :=
  if Even s.card then 1 / (2 : ℝ) ^ (m - 1) else 0

private theorem even_card_insert {m : ℕ} {s : Route m} {i : Fin m} (hi : i ∉ s) :
    Even (insert i s).card ↔ ¬ Even s.card := by
  rw [Finset.card_insert_of_notMem hi, Nat.even_add_one]

private theorem weight_edge {m : ℕ} (s : Route m) (i : Fin m) (hi : i ∉ s) :
    weight s + weight (insert i s) = 1 / (2 : ℝ) ^ (m - 1) := by
  by_cases hs : Even s.card <;> simp [weight, even_card_insert hi, hs]

private theorem weight_disjoint {m : ℕ} (hm : Odd m) (s : Route m) :
    weight s * weight sᶜ = 0 := by
  by_cases hs : Even s.card
  · have hc : ¬ Even sᶜ.card := by
      intro hc
      have hcard : s.card + sᶜ.card = m := by simp
      exact (Nat.not_even_iff_odd.mpr hm) (hcard ▸ hs.add hc)
    simp [weight, hc]
  · simp [weight, hs]

private theorem card_even_words {m : ℕ} (pos : 0 < m) :
    (Finset.univ.filter (fun s : Route m => Even s.card)).card = 2 ^ (m - 1) := by
  let i : Fin m := ⟨0, pos⟩
  let toggle (s : Route m) : Route m := if i ∈ s then s.erase i else insert i s
  have toggle_involutive : Function.Involutive toggle := by
    intro s
    by_cases hs : i ∈ s
    · rw [show toggle s = s.erase i by simp [toggle, hs]]
      simp only [toggle, Finset.notMem_erase, ite_false, Finset.insert_erase hs]
    · rw [show toggle s = insert i s by simp [toggle, hs]]
      simp only [toggle, Finset.mem_insert_self, ite_true, Finset.erase_insert hs]
  have even_toggle (s : Route m) : Even (toggle s).card ↔ ¬ Even s.card := by
    by_cases hs : i ∈ s
    · rw [show toggle s = s.erase i by simp [toggle, hs]]
      rw [← Finset.card_erase_add_one hs, Nat.even_add_one, not_not]
    · simpa [toggle, hs] using even_card_insert hs
  have card_eq :
      (Finset.univ.filter (fun s : Route m => Even s.card)).card =
        (Finset.univ.filter (fun s : Route m => ¬ Even s.card)).card := by
    apply Finset.card_bijective toggle toggle_involutive.bijective
    intro s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, even_toggle, not_not]
  have card_total := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Route m))) (fun s => Even s.card)
  rw [← card_eq, Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at card_total
  have pow_eq := pow_succ (2 : ℕ) (m - 1)
  rw [Nat.sub_add_cancel (Nat.succ_le_of_lt pos)] at pow_eq
  omega

private theorem uniform_size_norm {m : ℕ} (pos : 0 < m) :
    (Finset.univ.filter (fun s : Finset (Fin m) => 0 < weight s)).card = 2 ^ (m - 1) ∧
      (∑ s : Finset (Fin m), weight s) = 1 := by
  have weight_const_pos : 0 < 1 / (2 : ℝ) ^ (m - 1) := by positivity
  have weight_pos (s : Route m) : 0 < weight s ↔ Even s.card := by
    by_cases hs : Even s.card <;> simp [weight, hs]
  constructor
  · simpa only [weight_pos] using card_even_words pos
  · simp only [weight, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_even_words pos, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_one_div_cancel (by positivity)

/-- The observable law for a chosen route weight function on the two actual addresses. -/
def cubeLaw {m : ℕ} (w : Route m→ℝ) (observe : Bool → Route m → ℝ) : Prop :=
  (∀ mask s t : Route m,
    physical mask true s=physical mask false sᶜ ∧
    (physical mask false s=physical mask false t ↔ s∩mask=t∩mask)) ∧
  (allDeletions observe ↔ characterLaw w) ∧
  (allDeletions observe →
    (∀ mask pattern : Route m, mask≠Finset.univ →
      projectionMass mask pattern (observe false)=projectionMass mask pattern (observe true)) ∧
    (Even m → ∀ s, observe false s=observe true s) ∧
    (0<m → (∀ s, 0≤w s) → (∃ s, observe false s ≠ observe true s) →
      2^(m-1) ≤ (Finset.univ.filter (fun s => 0<w s)).card)) ∧
  (w=weight → 0<m →
    ((Finset.univ.filter (fun s => 0<w s)).card = 2^(m-1) ∧ (∑ s,w s)=1) ∧
    (∀ s,0≤w s) ∧
    (∀ mask pattern : Route m, mask≠Finset.univ →
      projectionMass mask pattern (observe false)=projectionMass mask pattern (observe true)) ∧
    (Odd m → ∀ s, observe false s * observe true s=0))

private theorem cube_verified {m : ℕ} (w : Route m→ℝ) : cubeLaw w (pageMass w) := by
  have equiv : allDeletions (pageMass w) ↔ characterLaw w := by
    rw [deletion_edge]
    exact ⟨fun edges s => character edges s,fun h => character_converse h⟩
  refine ⟨fun mask s t => ⟨flip_physical mask s,physical_identifies mask s t⟩,equiv,?_,?_⟩
  · intro blind
    have h := equiv.mp blind
    refine ⟨all_proper blind,?_,?_⟩
    · intro even s
      exact even_forces_zero even h s
    · intro pos nn distinct
      exact support_lower pos nn (nonzero_everywhere h distinct)
  · rintro rfl pos
    have blind := uniform_deletions (@weight m) _ (weight_edge (m:=m))
    refine ⟨uniform_size_norm pos,?_,all_proper blind,?_⟩
    · intro s
      unfold weight
      split <;> positivity
    · intro odd s
      exact weight_disjoint odd s

/-- A finite shutter experiment carries its length and route weights. -/
structure Experiment where
  length : ℕ
  masses : Route length → ℝ

def experimentRead (e : Experiment) (page : Bool) := pageMass e.masses page

/-- All one-exposure deletions lose page information exactly when the full mass
difference is a multiple of the parity character. Even lengths force full equality.
At odd lengths the uniform even design attains the sharp half-cube support bound. -/
theorem bilateral_punctured_parity (e : Experiment) : cubeLaw e.masses (experimentRead e) :=
  cube_verified e.masses

end D5.S3.Geometry.UnitQuaternions.BilateralPuncturedParity
