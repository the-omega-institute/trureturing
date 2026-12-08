/- GID: D5/S3/Combinatorics/SubspaceCodes/ProductMarks/CircuitParity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SubspaceCodes/ProductMarks/CircuitParity
   mirror-E: none(waiver:proof-of-literal-weighted-circuit-consumer)
   anchors: []
   utility: none
   digest: A product-prior parity circuit attains the largest eligible Poisson-binomial coefficient times its response scale. -/

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Basic
import Mathlib.Order.Antichain
import Mathlib.Tactic.Linarith
import D5.S3.Combinatorics.SubspaceCodes.WeightedCircuitParity
import Mathlib.Tactic.Ring
import D5.S3.Combinatorics.SubspaceCodes.ProductMarks.LayerTransport

open scoped BigOperators
namespace D5.S3.Combinatorics.SubspaceCodes.ProductMarks

noncomputable def eventMass {Ω : Type*} [Fintype Ω] (m : Ω → ℝ) (U : Set Ω) : ℝ := by
  classical
  exact ∑ x, if x ∈ U then m x else 0

theorem event_mass_mono {Ω : Type*} [Fintype Ω] (m : Ω → ℝ)
    (hm : ∀ x, 0 ≤ m x) {U V : Set Ω} (hUV : U ⊆ V) :
    eventMass m U ≤ eventMass m V := by
  classical
  unfold eventMass
  apply Finset.sum_le_sum
  intro x _
  by_cases h : x∈U
  · simp [h,hUV h]
  · by_cases h' : x∈V
    · simp [h,h',hm]
    · simp [h,h']

theorem event_mass_disjoint_union {Ω : Type*} [Fintype Ω] (m : Ω → ℝ)
    {U V : Set Ω} (h : Disjoint U V) :
    eventMass m (U ∪ V) = eventMass m U + eventMass m V := by
  classical
  unfold eventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hU : x∈U
  · have hV : x∉V := fun hx => Set.disjoint_left.mp h hU hx
    simp [hU,hV]
  · by_cases hV : x∈V <;> simp [hU,hV]

/-- The one-step covering transport increases the mass of every upper event. -/
theorem transport_event {Ω : Type*} [Fintype Ω]
    (L : Ω → Ω → ℝ) (m n : Ω → ℝ) (U : Set Ω)
    (hL : ∀ x y, 0 ≤ L x y)
    (hr : ∀ x, (∑ y, L x y) = m x) (hc : ∀ y, (∑ x, L x y) = n y)
    (hup : ∀ x∈U, ∀ y, L x y ≠ 0 → y∈U) :
    eventMass m U ≤ eventMass n U := by
  classical
  unfold eventMass
  calc
    _ = ∑ x, ∑ y, if x∈U then L x y else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x∈U <;> simp [hx,hr]
    _ ≤ ∑ x, ∑ y, if y∈U then L x y else 0 := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      by_cases hx : x∈U
      · by_cases hz : L x y = 0
        · simp [hz]
        · simp [hx,hup x hx y hz]
      · by_cases hy : y∈U
        · simp [hx,hy,hL]
        · simp [hx,hy]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : y∈U <;> simp [hy,hc]

def shadowUpTo {Ω : Type*} [Preorder Ω] (A : Set Ω) (r : Ω → ℕ) (k : ℕ) : Set Ω :=
  {y | ∃ x∈A, r x ≤ k ∧ x ≤ y}

def levelPart {Ω : Type*} (A : Set Ω) (r : Ω → ℕ) (k : ℕ) : Set Ω :=
  {x | x∈A ∧ r x=k}

/-- Weighted LYM from adjacent upward transport alone; no simultaneous
    coupling of all ranks is needed as a premise or in the proof. -/
theorem antichain_transport_budget {Ω : Type*} [Fintype Ω] [Preorder Ω]
    (r : Ω → ℕ) (m : ℕ → Ω → ℝ) (A : Set Ω) (N : ℕ)
    (ha : IsAntichain (· ≤ ·) A)
    (hn : ∀ k x, 0 ≤ m k x)
    (ht : ∑ x, m N x = 1)
    (hup : ∀ k < N, ∀ U : Set Ω,
      (∀ x∈U, ∀ y, x≤y → y∈U) → eventMass (m k) U ≤ eventMass (m (k+1)) U) :
    (∑ k ∈ Finset.range (N+1), eventMass (m k) (levelPart A r k)) ≤ 1 := by
  classical
  have step (k : ℕ) (hk : k ≤ N) :
      (∑ j ∈ Finset.range (k+1), eventMass (m j) (levelPart A r j)) ≤
        eventMass (m k) (shadowUpTo A r k) := by
    induction k with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton]
      apply event_mass_mono _ (hn 0)
      intro x hx
      exact ⟨x,hx.1,hx.2.le,le_rfl⟩
    | succ k ih =>
      have hlt : k < N := by omega
      have hold : eventMass (m k) (shadowUpTo A r k) ≤ eventMass (m (k+1)) (shadowUpTo A r k) := by
        apply hup k hlt
        rintro x ⟨z,hz,hr,hzx⟩ y hxy
        exact ⟨z,hz,hr,hzx.trans hxy⟩
      have hd : Disjoint (shadowUpTo A r k) (levelPart A r (k+1)) := by
        apply Set.disjoint_left.mpr
        rintro y ⟨x,hx,hxr,hxy⟩ ⟨hy,hyr⟩
        have hne : x≠y := by
          intro h
          subst y
          omega
        exact ha hx hy hne hxy
      have hu : shadowUpTo A r k ∪ levelPart A r (k+1) ⊆ shadowUpTo A r (k+1) := by
        intro y hy
        rcases hy with ⟨x,hx,hxr,hxy⟩ | ⟨hy,hyr⟩
        · exact ⟨x,hx,hxr.trans (by omega),hxy⟩
        · exact ⟨y,hy,hyr.le,le_rfl⟩
      rw [Finset.sum_range_succ]
      calc
        _ ≤ eventMass (m k) (shadowUpTo A r k) +
            eventMass (m (k+1)) (levelPart A r (k+1)) :=
          add_le_add_left (ih (by omega)) _
        _ ≤ eventMass (m (k+1)) (shadowUpTo A r k) +
            eventMass (m (k+1)) (levelPart A r (k+1)) := add_le_add_left hold _
        _ = eventMass (m (k+1)) (shadowUpTo A r k ∪ levelPart A r (k+1)) :=
          (event_mass_disjoint_union _ hd).symm
        _ ≤ _ := event_mass_mono _ (hn _) hu
  refine (step N le_rfl).trans ?_
  have hb := event_mass_mono (m N) (hn _) (Set.subset_univ (shadowUpTo A r N))
  simpa [eventMass, ht] using hb

end D5.S3.Combinatorics.SubspaceCodes.ProductMarks


open scoped BigOperators
namespace D5.S3.Combinatorics.SubspaceCodes.ProductMarks

def configLE : (n : ℕ) → Config n → Config n → Prop
  | 0, _, _ => True
  | n+1, u, v => configLE n u.1 v.1 ∧ (u.2 = 0 ∨ v.2 ≠ 0)

private theorem configLE_refl (n : ℕ) (x : Config n) : configLE n x x := by
  induction n with
  | zero => trivial
  | succ n ih =>
    exact ⟨ih x.1, em _⟩

private theorem configLE_trans (n : ℕ) {x y z : Config n}
    (hxy : configLE n x y) (hyz : configLE n y z) : configLE n x z := by
  induction n with
  | zero => trivial
  | succ n ih =>
    change _ ∧ _ at hxy hyz ⊢
    refine ⟨ih hxy.1 hyz.1,?_⟩
    rcases hxy.2 with ha|ha
    · exact Or.inl ha
    · exact Or.inr (hyz.2.resolve_left ha)

instance configPreorder (n : ℕ) : Preorder (Config n) where
  le := configLE n
  le_refl := configLE_refl n
  le_trans := fun _ _ _ => configLE_trans n

theorem cover_le {n : ℕ} {x y : Config n} (h : cover n x y) : x ≤ y := by
  induction n with
  | zero => exact False.elim h
  | succ n ih =>
    change configLE n x.1 y.1 ∧ (x.2=0 ∨ y.2≠0)
    change (x.2=y.2 ∧ cover n x.1 y.1) ∨ (x.2=0 ∧ y.2≠0 ∧ x.1=y.1) at h
    rcases h with ⟨hi,h⟩|⟨hx,hy,h⟩
    · refine ⟨ih h,?_⟩
      rw [hi]
      exact em _
    · rw [h]
      exact ⟨configLE_refl _ _,Or.inl hx⟩

private theorem conditional_nonnegative (w : List ℝ) (hw : ∀ r ∈ w, 0 ≤ r) (k : ℤ) (x : Config w.length) :
    0 ≤ conditionalRankMass w k x := by
  unfold conditionalRankMass
  apply div_nonneg _ (coefficient_nonneg w hw _)
  split
  · exact configWeight_nonneg w hw _
  · exact le_rfl

/-- The actual independent-weight rank laws obey the weighted LYM budget. -/
theorem actual_weighted_LYM (w : List ℝ) (hw : ∀ r ∈ w, 0 < r)
    (A : Set (Config w.length)) (ha : IsAntichain (· ≤ ·) A) :
    (∑ k ∈ Finset.range (w.length+1),
      eventMass (conditionalRankMass w k) (levelPart A (fun x => (configRank w.length x).toNat) k)) ≤ 1 := by
  apply antichain_transport_budget _ _ _ _ ha
  · exact fun k x => conditional_nonnegative w (fun r hr => (hw r hr).le) k x
  · exact conditionalRankMass_sum w hw w.length (by positivity) le_rfl
  · intro k hk U hU
    obtain ⟨K,hn,hs,hr,hc⟩ := actual_adjacent_coupling w hw k (by positivity) (by exact_mod_cast hk)
    have hout : ∀ y, (∑ x, K x y) = conditionalRankMass w ((k+1:ℕ):ℤ) y := by
      simpa only [Nat.cast_add,Nat.cast_one] using hc
    apply transport_event K _ _ U hn hr hout
    exact fun x hx y h => hU x hx y (cover_le (hs x y h))

private theorem layer_mass_factor (w : List ℝ) (hw : ∀ r ∈ w, 0 < r)
    (A : Set (Config w.length)) (k : ℕ) (hk : k ≤ w.length) :
    rankCoefficient w k *
        eventMass (conditionalRankMass w k) (levelPart A (fun x => (configRank w.length x).toNat) k) =
      eventMass (configWeight w) (levelPart A (fun x => (configRank w.length x).toNat) k) := by
  classical
  simp only [eventMass, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x∈levelPart A (fun x => (configRank w.length x).toNat) k
  · have heq : configRank w.length x = (k:ℤ) := by
      have hnat := hx.2
      exact (Int.toNat_of_nonneg (rank_inside _ x).1).symm.trans (congrArg (fun j : ℕ => (j:ℤ)) hnat)
    have hp := (coefficient_inside w hw k (by positivity) (by exact_mod_cast hk)).ne'
    simp only [hx,↓reduceIte,conditionalRankMass,heq]
    field_simp
  · simp [hx]

/-- An antichain contained in chosen ranks has total independent-product
    weight at most the largest eligible rank coefficient. -/
theorem eligible_rank_mass_cap (w : List ℝ) (hw : ∀ r ∈ w, 0 < r)
    (A : Set (Config w.length)) (ha : IsAntichain (·≤·) A) (ok : ℕ → Prop) (M : ℝ)
    (hA : ∀ x∈A, ok (configRank w.length x).toNat)
    (hM : 0 ≤ M) (hcap : ∀ k ≤ w.length, ok k → rankCoefficient w k ≤ M) :
    eventMass (configWeight w) A ≤ M := by
  classical
  let r := fun x : Config w.length => (configRank w.length x).toNat
  have hpartition : eventMass (configWeight w) A =
      ∑ k ∈ Finset.range (w.length+1), eventMass (configWeight w) (levelPart A r k) := by
    simp only [eventMass]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    have hxrank : r x ∈ Finset.range (w.length+1) := by
      rw [Finset.mem_range]
      have hi := (rank_inside w.length x).2
      dsimp [r]
      omega
    by_cases hx : x∈A
    · simp [hx, levelPart,hxrank]
    · simp [hx, levelPart]
  rw [hpartition]
  calc
    _ ≤ ∑ k ∈ Finset.range (w.length+1), M*eventMass (conditionalRankMass w k) (levelPart A r k) := by
      apply Finset.sum_le_sum
      intro k hkr
      have hk : k ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr)
      rw [← layer_mass_factor w hw A k hk]
      by_cases h : ok k
      · apply mul_le_mul_of_nonneg_right (hcap k hk h)
        unfold eventMass
        exact Finset.sum_nonneg fun y _ => by
          split
          · exact conditional_nonnegative w (fun l hl => (hw l hl).le) k y
          · exact le_rfl
      · have hz : eventMass (conditionalRankMass w k) (levelPart A r k)=0 := by
          unfold eventMass
          apply Finset.sum_eq_zero
          intro x _
          have hx : x∉levelPart A r k := fun hxx => h (hxx.2 ▸ hA _ hxx.1)
          simp [hx]
        change rankCoefficient w k * eventMass (conditionalRankMass w k) (levelPart A r k) ≤
          M * eventMass (conditionalRankMass w k) (levelPart A r k)
        rw [hz, mul_zero,mul_zero]
    _ = M * ∑ k ∈ Finset.range (w.length+1),
          eventMass (conditionalRankMass w k) (levelPart A r k) := (Finset.mul_sum ..).symm
    _ ≤ M := by simpa using mul_le_mul_of_nonneg_left (actual_weighted_LYM w hw A ha) hM


end D5.S3.Combinatorics.SubspaceCodes.ProductMarks


open scoped BigOperators
namespace D5.S3.Combinatorics.SubspaceCodes.ProductMarks
open D5.S3.Combinatorics.SubspaceCodes.WeightedCircuitParity

def configShift : (n : ℕ) → (Fin n → ℝ) → Config n → ℝ
  | 0, _, _ => 0
  | n+1, v, x => configShift n (fun i => v i.castSucc) x.1 +
      if x.2=0 then -v (Fin.last n) else v (Fin.last n)

private theorem rank_eq_of_le {n : ℕ} {x y : Config n} (h : x ≤ y) :
    (configRank n x ≤ configRank n y) ∧ (configRank n x = configRank n y → x=y) := by
  induction n with
  | zero =>
    change Unit at x y
    cases x; cases y
    exact ⟨le_rfl,fun _ => rfl⟩
  | succ n ih =>
    change configLE n x.1 y.1 ∧ (x.2=0 ∨ y.2≠0) at h
    obtain ⟨hL,hE⟩ := ih h.1
    by_cases hi : x.2=0
    · by_cases hj : y.2=0
      · simp only [configRank,hi,hj,↓reduceIte,add_zero]
        exact ⟨hL,fun e => Prod.ext (hE e) (hi.trans hj.symm)⟩
      · simp only [configRank,hi,hj,↓reduceIte,add_zero]
        omega
    · have hj := h.2.resolve_left hi
      simp only [configRank,hi,hj,↓reduceIte,add_le_add_iff_right,add_left_inj]
      exact ⟨hL, fun e => Prod.ext (hE e)
        ((Fin.eq_one_of_ne_zero x.2 hi).trans (Fin.eq_one_of_ne_zero y.2 hj).symm)⟩

private theorem physical_shift_gap (n : ℕ) (v : Fin n → ℝ) (a : ℝ) (hv : ∀ i, a ≤ v i)
    {x y : Config n} (h : x ≤ y) :
    2*a*((configRank n y - configRank n x : ℤ):ℝ) ≤ configShift n v y - configShift n v x := by
  induction n with
  | zero => simp [configRank,configShift]
  | succ n ih =>
    change configLE n x.1 y.1 ∧ (x.2=0 ∨ y.2≠0) at h
    have hs := ih (fun i => v i.castSucc) (fun i => hv i.castSucc) h.1
    push_cast at hs
    by_cases hi : x.2=0
    · by_cases hj : y.2=0
      · simp only [configShift,configRank,hi,hj,↓reduceIte,add_zero]
        push_cast
        linarith
      · simp only [configShift,configRank,hi,hj,↓reduceIte,add_zero]
        push_cast
        nlinarith only [hs,hv (Fin.last n)]
    · have hj := h.2.resolve_left hi
      simp only [configShift,configRank,hi,hj,↓reduceIte]
      push_cast
      linarith

noncomputable def localRead (a b x : ℝ) (eligible : Bool) : ℝ :=
  (if eligible then pairParity a b x else -pairParity a b x) + discardTent a b x

/-- Exact nonuniform-prior circuit inequality. Odds are independent of the
    physical generator weights. The right side uses the largest eligible
    Poisson-binomial coefficient, not a uniform Boolean rank count. -/
theorem actual_product_weighted_circuit_cap
    (w : List ℝ) (hw : ∀ l ∈ w, 0 < l) (v : Fin w.length → ℝ) (a b t : ℝ)
    (hb : 0 ≤ b) (hab : b ≤ a) (hv : ∀ i, a ≤ v i) (p : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hcap : ∀ k ≤ w.length, k%2=p → rankCoefficient w k ≤ M) :
    (∑ x : Config w.length, configWeight w x *
      localRead a b (t+configShift w.length v x) (decide ((configRank w.length x).toNat%2=p))) ≤ M*b := by
  classical
  let shift := fun x : Config w.length => t+configShift w.length v x
  let A : Set (Config w.length) := {x | (configRank w.length x).toNat%2=p ∧ 0 < pairParity a b (shift x)}
  have hA : IsAntichain (·≤·) A := by
    intro x hx y hy hne hxy
    obtain ⟨hl,he⟩ := rank_eq_of_le hxy
    have hh : configRank w.length x < configRank w.length y :=
      lt_of_le_of_ne hl (fun ht => hne (he ht))
    have hx' := hx.1
    have hy' := hy.1
    have hx0 := (rank_inside _ x).1
    have hy0 := (rank_inside _ y).1
    have hgap : 2 ≤ configRank w.length y - configRank w.length x := by omega
    have ha : 0 ≤ a := hb.trans hab
    have hgap' : (2:ℝ) ≤ ((configRank w.length y - configRank w.length x : ℤ):ℝ) := by
      exact_mod_cast hgap
    have hrest := physical_shift_gap w.length v a hv hxy
    have hsep : 4*a ≤ shift y-shift x := by
      dsimp [shift]
      nlinarith only [hrest, mul_nonneg ha (sub_nonneg.mpr hgap')]
    rcases pairParity_separated a b (shift x) (shift y) hb hab hsep with he'|he'
    · exact (ne_of_gt hx.2) he'
    · exact (ne_of_gt hy.2) he'
  have hm := eligible_rank_mass_cap w hw A hA (fun k => k%2=p) M
    (fun x hx => hx.1) hM hcap
  calc
    _ ≤ ∑ x : Config w.length, if x∈A then configWeight w x * b else 0 := by
      apply Finset.sum_le_sum
      intro x _
      have hc := discardTent_constraints a b (shift x) hb hab
      have hvx := configWeight_nonneg w (fun z hz => (hw z hz).le) x
      by_cases hp : (configRank w.length x).toNat%2=p
      · by_cases hz : 0 < pairParity a b (shift x)
        · simp only [A,Set.mem_ofPred_eq,decide_eq_true_eq,hp,hz,true_and,↓reduceIte,localRead]
          exact mul_le_mul_of_nonneg_left hc.2.2 hvx
        · simp only [A,Set.mem_ofPred_eq,decide_eq_true_eq,hp,hz,true_and,↓reduceIte,localRead]
          exact mul_nonpos_of_nonneg_of_nonpos hvx (by dsimp [shift] at hc hz ⊢; linarith [hc.2.1])
      · simp only [A,Set.mem_ofPred_eq,decide_eq_true_eq,hp,false_and,↓reduceIte,localRead]
        exact mul_nonpos_of_nonneg_of_nonpos hvx (by dsimp [shift] at hc ⊢; linarith [hc.2.1])
    _ = eventMass (configWeight w) A * b := by
      unfold eventMass
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x∈A <;> simp [hx]
    _ ≤ _ := mul_le_mul_of_nonneg_right hm hb

private theorem flat_physical_shift (n : ℕ) (a : ℝ) (s : Config n) :
    configShift n (fun _ => a) s = a*(2*(configRank n s : ℝ)-(n:ℝ)) := by
  induction n with
  | zero => simp [configRank,configShift]
  | succ n ih =>
    by_cases h : s.2=0 <;> simp [configShift,configRank,h,ih s.1] <;> ring

private theorem mark_center_zero (a b : ℝ) (hb : 0≤b) (hab : b≤a) :
    localRead a b 0 true = b := by
  rw [localRead, if_pos rfl,pairParity_trapezoid a b 0 hb hab]
  have ha := hb.trans hab
  have h₁ : 0 ≤ a+b := add_nonneg ha hb
  have h₂ : 0 ≤ a := ha
  simp only [discardTent,tent,abs_zero,zero_sub,abs_neg,abs_of_nonneg h₂,sub_zero,max_eq_left h₁,
    max_eq_right (sub_nonpos.mpr hab)]
  rw [min_eq_left (by linarith),zero_div,add_zero]

private theorem mark_center_far (a b x : ℝ) (hb : 0≤b) (hab : b≤a) (h : a+b≤|x|) (e : Bool) :
    localRead a b x e = 0 := by
  have ha := hb.trans hab
  have hp : pairParity a b x = 0 := by
    rw [pairParity_trapezoid a b x hb hab]
    simp [tent,max_eq_right (sub_nonpos.mpr h),min_eq_right hb]
  have hD := discardTent_constraints a b x hb hab
  have hD0 : discardTent a b x = 0 := by linarith [hD.1,hD.2.1]
  simp [localRead,hp,hD0]

/-- The selected coefficient is attained exactly by equal physical weights
    and the literal centered shift, with no restriction on the independent odds. -/
theorem actual_rank_coefficient_attained (w : List ℝ) (a b : ℝ)
    (r p : ℕ) (hr : r%2=p) (hb : 0≤b) (hab : b≤a) :
    let t := a * ((w.length:ℝ)-2*(r:ℝ))
    (∑ x : Config w.length, configWeight w x *
      localRead a b (t+configShift w.length (fun _=>a) x) (decide ((configRank w.length x).toNat%2=p))) =
      rankCoefficient w r * b := by
  dsimp only
  rw [← coefficient_is_slice_mass, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [flat_physical_shift]
  let k := configRank w.length x
  have hshift : a*((w.length:ℝ)-2*(r:ℝ)) + a*(2*(k:ℝ)-(w.length:ℝ)) =
      2*a*((k:ℝ)-(r:ℝ)) := by ring
  change configWeight w x *
      localRead a b (a*((w.length:ℝ)-2*(r:ℝ)) + a*(2*(k:ℝ)-(w.length:ℝ)))
        (decide (k.toNat%2=p)) =
        (if k=r then configWeight w x else 0)*b
  rw [hshift]
  by_cases hkr : k=r
  · rw [hkr]
    have hi : ((r:ℕ):ℤ).toNat%2=p := by simpa using hr
    simp only [Int.cast_natCast,sub_self,mul_zero,hi,decide_true,↓reduceIte,mark_center_zero a b hb hab]
  · have habs : (1:ℝ) ≤ |(k:ℝ)-(r:ℝ)| := by
      have hi : (1:ℤ) ≤ |k-(r:ℤ)| := by
        rcases le_or_gt k (r:ℤ) with hl|ht
        · rw [abs_of_nonpos (by omega : k-(r:ℤ)≤0)]; omega
        · rw [abs_of_nonneg (by omega : 0≤k-(r:ℤ))]; omega
      exact_mod_cast hi
    have ha := hb.trans hab
    have hrange : a+b ≤ |2*a*((k:ℝ)-(r:ℝ))| := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*a)]
      nlinarith only [mul_nonneg ha (sub_nonneg.mpr habs),hab]
    rw [mark_center_far _ _ _ hb hab hrange]
    simp [hkr]

end D5.S3.Combinatorics.SubspaceCodes.ProductMarks
