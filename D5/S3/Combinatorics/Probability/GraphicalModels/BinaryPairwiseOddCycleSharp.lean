/- GID: D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseOddCycleSharp
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseOddCycleSharp
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Sharp exact real and integer upper gap maxima on actual odd cycle graphical margins by cyclic rotation and surjective backtracking folds. -/
import D5.S3.Combinatorics.Probability.GraphicalModels.BinaryPairwiseCycleGap
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.GraphicalModels.BinaryPairwiseOddCycleSharp
open D5.S3.Combinatorics.Probability.GraphicalModels.BinaryPairwiseCycleGap
open D5.S3.Combinatorics.Probability.FixedAlphabetMarkov

abbrev Cyc (q : ℕ) := ZMod (2*q+1)

def oddCycle (q : ℕ) : SimpleGraph (Cyc q) :=
  SimpleGraph.fromRel (fun a b => b = a + 1)

def evenLift (q : ℕ) (i : Fin q) : Cyc q := (2*i.val : ℕ)

theorem evenLift_val (q : ℕ) (i : Fin q) : (evenLift q i).val = 2*i.val := by
  unfold evenLift
  exact ZMod.val_natCast_of_lt (by omega)

theorem evenLift_injective (q : ℕ) : Function.Injective (evenLift q) := by
  intro i j h
  have H := congrArg ZMod.val h
  rw [evenLift_val,evenLift_val] at H
  exact Fin.ext (by omega)

def baseSet (q : ℕ) : Finset (Cyc q) := Finset.univ.image (evenLift q)

theorem baseSet_card (q : ℕ) : (baseSet q).card = q := by
  simp [baseSet,Finset.card_image_of_injective _ (evenLift_injective q)]

theorem baseSet_no_successor (q : ℕ) (hq : 0 < q) {a : Cyc q}
    (ha : a ∈ baseSet q) : a+1 ∉ baseSet q := by
  have : Fact (1 < 2*q+1) := ⟨by omega⟩
  intro hb
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ha
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hb
  have hv : a.val = 2*i.val := by rw [←hi,evenLift_val]
  have hw : (a+1).val = 2*j.val := by rw [←hj,evenLift_val]
  have h1 : (1 : Cyc q).val = 1 := ZMod.val_one _
  have hlt : a.val+(1:Cyc q).val < 2*q+1 := by rw [hv,h1]; omega
  rw [ZMod.val_add_of_lt hlt,h1,hv] at hw
  omega

def rotateRow (q : ℕ) (s : Cyc q) (v : Cyc q) : Bool :=
  decide (v-s ∈ baseSet q)

theorem rotateRow_no_successor (q : ℕ) (hq : 0 < q) (s a : Cyc q)
    (ha : rotateRow q s a = true) : rotateRow q s (a+1) = false := by
  have h : a-s ∈ baseSet q := of_decide_eq_true ha
  have hn := baseSet_no_successor q hq h
  have he : a+1-s = a-s+1 := by ring
  exact decide_eq_false (by simpa [he] using hn)

theorem rotateRow_singleton (q : ℕ) (v : Cyc q) :
    (∑ s : Cyc q, if rotateRow q s v = true then (1 : ℤ) else 0) = q := by
  calc
    _ = ∑ s : Cyc q, if s ∈ baseSet q then (1 : ℤ) else 0 := by
      apply Fintype.sum_equiv (Equiv.subLeft v)
      intro s
      change (if rotateRow q s v = true then (1 : ℤ) else 0) =
        (if v-s ∈ baseSet q then (1 : ℤ) else 0)
      by_cases h : v-s ∈ baseSet q <;> simp [rotateRow,h]
    _ = (baseSet q).card := by simp
    _ = q := by rw [baseSet_card]

def support {q : ℕ} (x : Cyc q → Bool) : Finset (Cyc q) :=
  Finset.univ.filter (fun v => x v = true)

theorem support_card_le_half (q : ℕ) (x : Cyc q → Bool)
    (h : ∀ v, x v = true → x (v+1) = false) : (support x).card ≤ q := by
  let S := support x
  let T := S.image (fun v => v + 1)
  have hinj : Function.Injective (fun v : Cyc q => v+1) := by
    intro a b hab; exact add_right_cancel hab
  have hcard : T.card = S.card := Finset.card_image_of_injective S hinj
  have hdis : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro v hv hT
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hT
    have hv' : x v = true := (Finset.mem_filter.mp hv).2
    have ha' : x a = true := (Finset.mem_filter.mp ha).2
    have H := h a ha'
    rw [he] at H
    simp [hv'] at H
  have htotal : (S ∪ T).card ≤ 2*q+1 := by
    have H := Finset.card_le_univ (S ∪ T)
    rw [ZMod.card] at H
    exact H
  rw [Finset.card_union_of_disjoint hdis,hcard] at htotal
  change S.card ≤ q
  omega

def onesMass {q : ℕ} (t : (Cyc q → Bool) → ℝ) (v : Cyc q) : ℝ :=
  ∑ x, if x v = true then t x else 0

def adjacent11Mass {q : ℕ} (t : (Cyc q → Bool) → ℝ) (v : Cyc q) : ℝ :=
  ∑ x, if x v = true ∧ x (v+1) = true then t x else 0

theorem onesMass_sum {q : ℕ} (t : (Cyc q → Bool) → ℝ) :
    (∑ v : Cyc q, onesMass t v) = ∑ x, (support x).card * t x := by
  unfold onesMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← Finset.sum_filter]
  simp [support]

theorem upper_from_no_adjacent (q : ℕ) (_hq : 0 < q)
    (t : (Cyc q → Bool) → ℝ) (ht : ∀ x, 0 ≤ t x)
    (h11 : ∀ v, adjacent11Mass t v = 0) :
    (∑ v, onesMass t v) ≤ (q : ℝ) * (total t - t (fun _ => false)) := by
  classical
  let z : Cyc q → Bool := fun _ => false
  have hz : z ∈ (Finset.univ : Finset (Cyc q → Bool)) := Finset.mem_univ _
  have hsupport : ∀ x, 0 < t x → (support x).card ≤ q := by
    intro x hp
    apply support_card_le_half q x
    intro v hv
    cases he : x (v+1)
    · rfl
    · let f (y : Cyc q → Bool) :=
        if y v = true ∧ y (v+1) = true then t y else 0
      have hf : ∀ y ∈ (Finset.univ : Finset (Cyc q → Bool)), 0 ≤ f y := by
        intro y hy; unfold f; split
        · exact ht y
        · exact le_rfl
      have H := Finset.single_le_sum hf (Finset.mem_univ x)
      change f x ≤ adjacent11Mass t v at H
      rw [h11 v] at H
      simp [f,hv,he] at H
      linarith
  rw [onesMass_sum]
  have hzero : (support z).card = 0 := by simp [support,z]
  have hsum := Finset.sum_erase_add (s := Finset.univ)
    (f := fun x : Cyc q → Bool => (support x).card * t x) hz
  rw [hzero] at hsum
  simp only [Nat.cast_zero,zero_mul,add_zero] at hsum
  rw [← hsum]
  have hsumT := Finset.sum_erase_add (s := Finset.univ) (f := t) hz
  unfold total
  change _ ≤ (q : ℝ) * ((∑ x, t x) - t z)
  have he : (∑ x, t x) - t z = ∑ x ∈ Finset.univ.erase z, t x := by linarith
  rw [he,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  by_cases hp : 0 < t x
  · have hc : ((support x).card : ℝ) ≤ q := by exact_mod_cast hsupport x hp
    exact mul_le_mul_of_nonneg_right hc (ht x)
  · have heq : t x = 0 := le_antisymm (le_of_not_gt hp) (ht x)
    simp [heq]


def color (q : ℕ) (v : Cyc q) : Fin 3 :=
  if v.val = 2*q then 2 else ⟨v.val % 2,by omega⟩

theorem color_adjacent (q : ℕ) (hq : 0 < q) (v : Cyc q) :
    color q v ≠ color q (v+1) := by
  have : Fact (1 < 2*q+1) := ⟨by omega⟩
  have hv := ZMod.val_lt v
  have h1 : (1 : Cyc q).val = 1 := ZMod.val_one _
  have hs := ZMod.val_add v (1:Cyc q)
  rw [h1] at hs
  by_cases hlast : v.val = 2*q
  · have he : (v+1).val = 0 := by
      rw [hs,hlast,Nat.mod_self]
    intro H
    have H' := congrArg Fin.val H
    simp [color,hlast,he,show 0 ≠ 2*q by omega] at H'
  · have hlt : v.val+1 < 2*q+1 := by omega
    have he : (v+1).val = v.val+1 := by rw [hs,Nat.mod_eq_of_lt hlt]
    by_cases hprev : v.val+1 = 2*q
    · intro H
      have H' := congrArg Fin.val H
      simp [color,hlast,he,hprev] at H'
      omega
    · intro H
      have H' := congrArg Fin.val H
      simp [color,hlast,he,hprev] at H'
      omega

def colorRow (q : ℕ) (c : Fin 3) (v : Cyc q) : Bool := decide (color q v = c)

theorem colorRow_singleton (q : ℕ) (v : Cyc q) :
    (∑ c : Fin 3, if colorRow q c v = true then (1 : ℤ) else 0) = 1 := by
  simp [colorRow]

theorem colorRow_no_successor (q : ℕ) (hq : 0 < q) (c : Fin 3) (v : Cyc q)
    (h : colorRow q c v = true) : colorRow q c (v+1) = false := by
  have h1 : color q v = c := of_decide_eq_true h
  apply decide_eq_false
  intro h2
  exact color_adjacent q hq v (h1.trans h2.symm)

section RowTables
variable {V I R : Type} [Fintype V] [DecidableEq V] [Fintype I]

def rowTable [AddCommMonoidWithOne R] (rows : I → V → Bool) (x : V → Bool) : R :=
  ∑ i, if rows i = x then 1 else 0

def tableMass [AddCommMonoid R] (t : (V → Bool) → R)
    (P : (V → Bool) → Prop) [DecidablePred P] : R :=
  ∑ x, if P x then t x else 0

theorem rowTable_mass [AddCommMonoidWithOne R] (rows : I → V → Bool)
    (P : (V → Bool) → Prop) [DecidablePred P] :
    tableMass (rowTable (R:=R) rows) P = ∑ i, if P (rows i) then 1 else 0 := by
  classical
  unfold tableMass rowTable
  have H (x : V → Bool) : (if P x then (∑ i, if rows i = x then (1:R) else 0) else 0) =
      ∑ i, if P x then (if rows i = x then 1 else 0) else 0 := by
    by_cases h : P x <;> simp [h]
  simp_rw [H]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : P (rows i)
  · have H (x : V → Bool) : (if P x then (if rows i = x then (1:R) else 0) else 0)
        = if rows i = x then 1 else 0 := by
      by_cases he : rows i = x
      · subst x; simp [h]
      · simp [he]
    simp_rw [H]
    simp [h]
  · have H (x : V → Bool) : (if P x then (if rows i = x then (1:R) else 0) else 0) = 0 := by
      by_cases he : rows i = x
      · subst x; simp [h]
      · simp [he]
    simp_rw [H]
    simp [h]

omit [DecidableEq V] in
theorem rowTable_natCast_real (rows : I → V → Bool) (x : V → Bool) :
    (rowTable (R:=ℤ) rows x : ℝ) = rowTable (R:=ℝ) rows x := by
  unfold rowTable
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  split <;> simp
end RowTables


def zeroRow (q : ℕ) : Cyc q → Bool := fun _ => false

def fullRows (q : ℕ) : Cyc q ⊕ Fin (q-1) → Cyc q → Bool
  | .inl s => rotateRow q s
  | .inr _ => zeroRow q

theorem rotateRow_nonzero (q : ℕ) (hq : 0 < q) (s : Cyc q) :
    rotateRow q s ≠ zeroRow q := by
  intro H
  have h := congrFun H s
  have hmem : (0 : Cyc q) ∈ baseSet q := by
    apply Finset.mem_image.mpr
    refine ⟨⟨0,hq⟩,Finset.mem_univ _,?_⟩
    simp [evenLift]
  simp [rotateRow,zeroRow,hmem] at h

theorem colorRow_nonzero (q : ℕ) (hq : 0 < q) (c : Fin 3) :
    colorRow q c ≠ zeroRow q := by
  intro H
  have : Fact (1 < 2*q+1) := ⟨by omega⟩
  have hr : ∃ v : Cyc q, color q v = c := by
    have hcases : c=0 ∨ c=1 ∨ c=2 := by
      have h : c.val<3 := c.isLt
      rcases (show c.val=0 ∨ c.val=1 ∨ c.val=2 by omega) with h|h|h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases hcases with rfl|rfl|rfl
    · refine ⟨0,?_⟩
      simp [color,show 0 ≠ 2*q by omega]
    · refine ⟨1,?_⟩
      simp [color,ZMod.val_one,show 1 ≠ 2*q by omega]
    · refine ⟨((2*q : ℕ) : Cyc q),?_⟩
      have hv : ((2*q : ℕ) : Cyc q).val = 2*q := ZMod.val_natCast_of_lt (by omega)
      unfold color
      simp only [hv,ite_true]
  obtain ⟨v,hv⟩ := hr
  have h := congrFun H v
  simp [colorRow,zeroRow,hv] at h

theorem fullRows_no_successor (q : ℕ) (hq : 0 < q)
    (i : Cyc q ⊕ Fin (q-1)) (v : Cyc q)
    (h : fullRows q i v = true) : fullRows q i (v+1) = false := by
  cases i with
  | inl s => exact rotateRow_no_successor q hq s v h
  | inr _ => rfl

theorem fullRows_total (q : ℕ) (hq : 0 < q) :
    (∑ x, rowTable (R:=ℤ) (fullRows q) x) = 3*(q : ℤ) := by
  have H := rowTable_mass (R:=ℤ) (fullRows q) (fun _ => True)
  simp only [tableMass,ite_true] at H
  rw [H]
  simp [Fintype.card_sum,ZMod.card]
  omega

theorem ordinaryRows_total (q : ℕ) :
    (∑ x, rowTable (R:=ℤ) (colorRow q) x) = 3 := by
  have H := rowTable_mass (R:=ℤ) (colorRow q) (fun _ => True)
  simpa [tableMass] using H

theorem fullRows_ones (q : ℕ) (v : Cyc q) :
    marginal (fun x => x v) (rowTable (R:=ℤ) (fullRows q)) true = q := by
  change tableMass (rowTable (R:=ℤ) (fullRows q)) (fun x => x v = true) = _
  rw [rowTable_mass,Fintype.sum_sum_type]
  simp [fullRows,zeroRow]
  exact rotateRow_singleton q v

theorem ordinaryRows_ones (q : ℕ) (v : Cyc q) :
    marginal (fun x => x v) (rowTable (R:=ℤ) (colorRow q)) true = 1 := by
  change tableMass (rowTable (R:=ℤ) (colorRow q)) (fun x => x v = true) = _
  rw [rowTable_mass]
  exact colorRow_singleton q v

theorem fullRows_zero_count (q : ℕ) (hq : 0 < q) :
    rowTable (R:=ℤ) (fullRows q) (zeroRow q) = (q-1 : ℕ) := by
  unfold rowTable
  rw [Fintype.sum_sum_type]
  simp [fullRows,rotateRow_nonzero q hq]

theorem ordinaryRows_zero_count (q : ℕ) (hq : 0 < q) :
    rowTable (R:=ℤ) (colorRow q) (zeroRow q) = 0 := by
  simp [rowTable,colorRow_nonzero q hq]


def pairLabel {q : ℕ} (a b : Cyc q) (x : Cyc q → Bool) : Bool × Bool :=
  (x a,x b)

def pairMarginal {q : ℕ} (t : (Cyc q → Bool) → ℤ) (a b : Cyc q)
    (y : Bool × Bool) : ℤ := marginal (pairLabel a b) t y

theorem pairMargins_reconstruction {q : ℕ} (t : (Cyc q → Bool) → ℤ) (a b : Cyc q)
    (y : Bool × Bool) :
    pairMarginal t a b y =
      match y with
      | (true,true) => pairMarginal t a b (true,true)
      | (true,false) => marginal (fun x => x a) t true - pairMarginal t a b (true,true)
      | (false,true) => marginal (fun x => x b) t true - pairMarginal t a b (true,true)
      | (false,false) => (∑ x,t x) - marginal (fun x => x a) t true -
          marginal (fun x => x b) t true + pairMarginal t a b (true,true) := by
  rcases y with ⟨u,v⟩
  cases u <;> cases v
  · simp only [pairMarginal,marginal,pairLabel]
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rcases Bool.eq_false_or_eq_true (x a) with ha|ha <;>
      rcases Bool.eq_false_or_eq_true (x b) with hb|hb <;> simp [ha,hb]
  · simp only [pairMarginal,marginal,pairLabel]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rcases Bool.eq_false_or_eq_true (x a) with ha|ha <;>
      rcases Bool.eq_false_or_eq_true (x b) with hb|hb <;> simp [ha,hb]
  · simp only [pairMarginal,marginal,pairLabel]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rcases Bool.eq_false_or_eq_true (x a) with ha|ha <;>
      rcases Bool.eq_false_or_eq_true (x b) with hb|hb <;> simp [ha,hb]
  · rfl

theorem pairMarginal_11_eq_zero_of_rows {q : ℕ} {J : Type} [Fintype J]
    (rows : J → Cyc q → Bool) (h : ∀ i v, rows i v = true → rows i (v+1) = false)
    {a b : Cyc q} (hab : (oddCycle q).Adj a b) :
    pairMarginal (rowTable (R:=ℤ) rows) a b (true,true) = 0 := by
  change tableMass (rowTable (R:=ℤ) rows) (fun x => pairLabel a b x = (true,true)) = _
  rw [rowTable_mass]
  apply Finset.sum_eq_zero
  intro i hi
  have hn : pairLabel a b (rows i) ≠ (true,true) := by
    intro he
    have h1 : rows i a = true := congrArg Prod.fst he
    have h2 : rows i b = true := congrArg Prod.snd he
    rcases (SimpleGraph.fromRel_adj _ _ _).mp hab with ⟨_,hs|hs⟩
    · have H := h i a h1
      rw [←hs,h2] at H
      contradiction
    · have H := h i b h2
      rw [←hs,h1] at H
      contradiction
  simp [hn]

theorem oddCycle_all_pair_margins_scaled (q : ℕ) (hq : 0 < q)
    {a b : Cyc q} (hab : (oddCycle q).Adj a b) (y : Bool × Bool) :
    pairMarginal (rowTable (R:=ℤ) (fullRows q)) a b y =
      (q : ℤ) * pairMarginal (rowTable (R:=ℤ) (colorRow q)) a b y := by
  have h1 := pairMarginal_11_eq_zero_of_rows (fullRows q) (fullRows_no_successor q hq) hab
  have h2 := pairMarginal_11_eq_zero_of_rows (colorRow q) (colorRow_no_successor q hq) hab
  have H1 := pairMargins_reconstruction (rowTable (R:=ℤ) (fullRows q)) a b y
  have H2 := pairMargins_reconstruction (rowTable (R:=ℤ) (colorRow q)) a b y
  rw [H1,H2]
  rcases y with ⟨u,v⟩
  cases u <;> cases v <;>
    simp [h1,h2,fullRows_total q hq,ordinaryRows_total,fullRows_ones,ordinaryRows_ones]; ring


noncomputable def Fractional (q : ℕ) (x : Cyc q → Bool) : ℝ :=
  (rowTable (R:=ℤ) (fullRows q) x : ℝ)/(q : ℝ)

def Ordinary (q : ℕ) (x : Cyc q → Bool) : ℝ :=
  (rowTable (R:=ℤ) (colorRow q) x : ℝ)

/-- Positive canonical scale: the total, all singleton ones and all adjacent
11 cells force the four counts on each actual graph edge. -/
def Fits (q : ℕ) (m : ℝ) (t : (Cyc q → Bool) → ℝ) : Prop :=
  total t = 3*m ∧ (∀ v, onesMass t v = m) ∧ (∀ v, adjacent11Mass t v = 0)

theorem tableMass_cast_integer {q : ℕ} (t : (Cyc q → Bool) → ℤ)
    (P : (Cyc q → Bool) → Prop) [DecidablePred P] :
    tableMass (fun x => (t x : ℝ)) P = (tableMass (R:=ℤ) t P : ℝ) := by
  unfold tableMass
  push_cast
  apply Finset.sum_congr rfl
  intro x hx
  by_cases h : P x <;> simp [h]

theorem tableMass_div {q : ℕ} (t : (Cyc q → Bool) → ℝ) (d : ℝ)
    (P : (Cyc q → Bool) → Prop) [DecidablePred P] :
    tableMass (fun x => t x / d) P = tableMass t P / d := by
  unfold tableMass
  simp only [div_eq_mul_inv]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases h : P x <;> simp [h]

theorem rowTable_nonnegative {q : ℕ} {J : Type} [Fintype J]
    (rows : J → Cyc q → Bool) (x : Cyc q → Bool) :
    0 ≤ rowTable (R:=ℤ) rows x := by
  unfold rowTable
  apply Finset.sum_nonneg
  intro i hi
  split <;> norm_num

theorem actual_successor_edge (q : ℕ) (hq : 0 < q) (v : Cyc q) :
    (oddCycle q).Adj v (v+1) := by
  have : Fact (1 < 2*q+1) := ⟨by omega⟩
  rw [oddCycle,SimpleGraph.fromRel_adj]
  refine ⟨?_,Or.inl rfl⟩
  intro H
  have h : (1:Cyc q) = 0 := by
    calc
      1 = (v+1)-v := by ring
      _ = v-v := by rw [←H]
      _ = 0 := sub_self _
  have h1 : (1:Cyc q).val = 1 := ZMod.val_one _
  rw [h,ZMod.val_zero] at h1
  contradiction

theorem fullRows_11 (q : ℕ) (hq : 0 < q) (v : Cyc q) :
    tableMass (rowTable (R:=ℤ) (fullRows q))
      (fun x => x v = true ∧ x (v+1) = true) = 0 := by
  rw [rowTable_mass]
  apply Finset.sum_eq_zero
  intro i hi
  by_cases h : fullRows q i v = true
  · simp [h,fullRows_no_successor q hq i v h]
  · simp [h]

theorem ordinaryRows_11 (q : ℕ) (hq : 0 < q) (v : Cyc q) :
    tableMass (rowTable (R:=ℤ) (colorRow q))
      (fun x => x v = true ∧ x (v+1) = true) = 0 := by
  rw [rowTable_mass]
  apply Finset.sum_eq_zero
  intro i hi
  by_cases h : colorRow q i v = true
  · simp [h,colorRow_no_successor q hq i v h]
  · simp [h]

theorem fractional_nonneg (q : ℕ) (x : Cyc q → Bool) : 0 ≤ Fractional q x := by
  unfold Fractional
  exact div_nonneg (by exact_mod_cast rowTable_nonnegative (fullRows q) x) (Nat.cast_nonneg _)

theorem fractional_fits (q : ℕ) (hq : 0 < q) : Fits q 1 (Fractional q) := by
  have hqR : (q:ℝ) ≠ 0 := by positivity
  constructor
  · have H : total (Fractional q) =
        ((∑ x, rowTable (R:=ℤ) (fullRows q) x : ℤ):ℝ) / q := by
      unfold total Fractional
      simp only [div_eq_mul_inv,Int.cast_sum,Finset.sum_mul]
    rw [H,fullRows_total q hq,Int.cast_mul]
    push_cast
    rw [mul_div_assoc,div_self hqR]
  · constructor
    · intro v
      change tableMass (fun x => (rowTable (R:=ℤ) (fullRows q) x : ℝ)/(q:ℝ))
        (fun x => x v = true) = _
      rw [tableMass_div,tableMass_cast_integer]
      change (marginal (fun x => x v) (rowTable (R:=ℤ) (fullRows q)) true : ℝ)/q = _
      rw [fullRows_ones,Int.cast_natCast,div_self hqR]
    · intro v
      change tableMass (fun x => (rowTable (R:=ℤ) (fullRows q) x : ℝ)/(q:ℝ))
        (fun x => x v = true ∧ x (v+1) = true) = _
      rw [tableMass_div,tableMass_cast_integer,fullRows_11 q hq]
      simp

theorem ordinary_fits (q : ℕ) (hq : 0 < q) : Fits q 1 (Ordinary q) := by
  constructor
  · unfold total Ordinary
    rw [← Int.cast_sum,ordinaryRows_total]
    norm_num
  · constructor
    · intro v
      change tableMass (fun x => (rowTable (R:=ℤ) (colorRow q) x : ℝ))
        (fun x => x v = true) = _
      rw [tableMass_cast_integer]
      change (marginal (fun x => x v) (rowTable (R:=ℤ) (colorRow q)) true : ℝ) = _
      rw [ordinaryRows_ones]
      norm_num
    · intro v
      change tableMass (fun x => (rowTable (R:=ℤ) (colorRow q) x : ℝ))
        (fun x => x v = true ∧ x (v+1) = true) = _
      rw [tableMass_cast_integer,ordinaryRows_11 q hq]
      norm_num

theorem cap_of_fits (q : ℕ) (hq : 0 < q) (m : ℝ)
    (t : (Cyc q → Bool) → ℝ) (ht : ∀ x, 0 ≤ t x) (hf : Fits q m t) :
    t (zeroRow q) ≤ m * ((q : ℝ)-1) / q := by
  have H := upper_from_no_adjacent q hq t ht hf.2.2
  have Hs : (∑ v, onesMass t v) = (2*(q:ℝ)+1)*m := by
    simp [hf.2.1,ZMod.card,Nat.cast_add,Nat.cast_mul]
  rw [Hs,hf.1] at H
  change (2*(q:ℝ)+1)*m ≤ (q:ℝ)*(3*m-t (zeroRow q)) at H
  apply (le_div_iff₀ (show (0:ℝ)<q by exact_mod_cast hq)).mpr
  nlinarith

theorem fractional_zero (q : ℕ) (hq : 0 < q) :
    Fractional q (zeroRow q) = ((q:ℝ)-1)/q := by
  unfold Fractional
  rw [fullRows_zero_count q hq,Int.cast_natCast,Nat.cast_sub (by omega)]
  norm_num

theorem ordinary_zero (q : ℕ) (hq : 0 < q) :
    Ordinary q (zeroRow q) = 0 := by
  unfold Ordinary
  rw [ordinaryRows_zero_count q hq]
  norm_num


def realPair {q : ℕ} (t : (Cyc q → Bool) → ℝ) (a b : Cyc q)
    (y : Bool × Bool) : ℝ := tableMass t (fun x => pairLabel a b x = y)

theorem realPair_reconstruction {q : ℕ} (t : (Cyc q → Bool) → ℝ)
    (a b : Cyc q) (y : Bool × Bool) :
    realPair t a b y =
      match y with
      | (true,true) => realPair t a b (true,true)
      | (true,false) => onesMass t a - realPair t a b (true,true)
      | (false,true) => onesMass t b - realPair t a b (true,true)
      | (false,false) => total t - onesMass t a - onesMass t b + realPair t a b (true,true) := by
  rcases y with ⟨u,v⟩
  cases u <;> cases v
  · simp only [realPair,tableMass,pairLabel,onesMass,total]
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rcases Bool.eq_false_or_eq_true (x a) with ha|ha <;>
      rcases Bool.eq_false_or_eq_true (x b) with hb|hb <;> simp [ha,hb]
  · simp only [realPair,tableMass,pairLabel,onesMass]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rcases Bool.eq_false_or_eq_true (x a) with ha|ha <;>
      rcases Bool.eq_false_or_eq_true (x b) with hb|hb <;> simp [ha,hb]
  · simp only [realPair,tableMass,pairLabel,onesMass]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rcases Bool.eq_false_or_eq_true (x a) with ha|ha <;>
      rcases Bool.eq_false_or_eq_true (x b) with hb|hb <;> simp [ha,hb]
  · rfl

theorem fits_realPair_11 {q : ℕ} {m : ℝ} {t : (Cyc q → Bool) → ℝ} (hf : Fits q m t)
    {a b : Cyc q} (hab : (oddCycle q).Adj a b) : realPair t a b (true,true) = 0 := by
  rcases (SimpleGraph.fromRel_adj _ _ _).mp hab with ⟨_,hs|hs⟩
  · rw [hs]
    simpa [realPair,tableMass,pairLabel,adjacent11Mass] using hf.2.2 a
  · rw [hs]
    simpa [realPair,tableMass,pairLabel,adjacent11Mass,and_comm] using hf.2.2 b

/-- Canonical scale specifies every actual graph vertex and all four cells
on every actual graph edge, not merely disagreement readouts. -/
theorem fits_iff_full_graph_margins (q : ℕ) (hq : 0 < q) (m : ℝ)
    (t : (Cyc q → Bool) → ℝ) :
    Fits q m t ↔ total t = 3*m ∧
      (∀ v b, tableMass t (fun x => x v = b) = if b then m else 2*m) ∧
      (∀ a b, (oddCycle q).Adj a b → ∀ y,
        realPair t a b y = if y=(true,true) then 0 else m) := by
  constructor
  · intro hf
    refine ⟨hf.1,?_,?_⟩
    · intro v b
      cases b
      · have H : tableMass t (fun x => x v = false) = total t - onesMass t v := by
          unfold tableMass total onesMass
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro x hx
          rcases Bool.eq_false_or_eq_true (x v) with h|h <;> simp [h]
        rw [H,hf.1,hf.2.1]
        simp
        ring
      · exact hf.2.1 v
    · intro a b hab y
      have h11 := fits_realPair_11 hf hab
      rw [realPair_reconstruction]
      rcases y with ⟨u,v⟩
      cases u <;> cases v <;> simp [hf.1,hf.2.1,h11]; ring
  · rintro ⟨hN,hv,he⟩
    refine ⟨hN,fun v => hv v true,?_⟩
    intro v
    have H := he v (v+1) (actual_successor_edge q hq v) (true,true)
    simpa [realPair,tableMass,pairLabel,adjacent11Mass] using H

/-- Sharp real and integer maxima on every odd cycle at unit canonical scale. -/
theorem oddCycle_unit_exact_upper_gap (q : ℕ) (hq : 0 < q) :
    (Fits q 1 (Fractional q) ∧ (∀ x, 0 ≤ Fractional q x) ∧
      Fractional q (zeroRow q) = ((q:ℝ)-1)/q) ∧
    (∀ t, Fits q 1 t → (∀ x, 0 ≤ t x) → t (zeroRow q) ≤ ((q:ℝ)-1)/q) ∧
    (Fits q 1 (Ordinary q) ∧ (∀ x, 0 ≤ rowTable (R:=ℤ) (colorRow q) x) ∧
      Ordinary q (zeroRow q) = 0) ∧
    (∀ t : (Cyc q → Bool) → ℤ, Fits q 1 (fun x => (t x : ℝ)) →
      (∀ x, 0 ≤ t x) → t (zeroRow q) ≤ 0) := by
  refine ⟨⟨fractional_fits q hq,fractional_nonneg q,fractional_zero q hq⟩,
    ?_,⟨ordinary_fits q hq,rowTable_nonnegative (colorRow q),ordinary_zero q hq⟩,?_⟩
  · intro t hf ht
    simpa using cap_of_fits q hq 1 t ht hf
  · intro t hf ht
    have hcap := cap_of_fits q hq 1 (fun x => (t x : ℝ))
      (fun x => by exact_mod_cast ht x) hf
    have hqR : (0:ℝ)<q := by exact_mod_cast hq
    have h1 : ((q:ℝ)-1)/q < 1 := (div_lt_iff₀ hqR).mpr (by linarith)
    have H : (t (zeroRow q) : ℝ) < 1 := (by simpa using hcap : (t (zeroRow q) : ℝ) ≤ ((q:ℝ)-1)/q).trans_lt h1
    have H' : t (zeroRow q) < (1 : ℤ) := by exact_mod_cast H
    omega


/-- A long odd cycle maps to a shorter odd cycle by traversing the shorter
cycle once and then backtracking along one edge. -/
def foldCycle (q b : ℕ) (v : Cyc q) : Cyc b :=
  if v.val ≤ 2*b then (v.val : Cyc b) else (((v.val+1)%2 : ℕ) : Cyc b)

theorem foldCycle_successor (q b : ℕ) (hb : 0 < b) (hbq : b ≤ q) (v : Cyc q) :
    foldCycle q b (v+1) = foldCycle q b v + 1 ∨
      foldCycle q b v = foldCycle q b (v+1) + 1 := by
  have : Fact (1 < 2*q+1) := ⟨by omega⟩
  have hv := ZMod.val_lt v
  have h1 : (1:Cyc q).val = 1 := ZMod.val_one _
  have hs := ZMod.val_add v (1:Cyc q)
  rw [h1] at hs
  by_cases hlast : v.val = 2*q
  · have he : (v+1).val = 0 := by rw [hs,hlast,Nat.mod_self]
    by_cases hqb : q=b
    · subst b
      left
      have H : (0:Cyc q) = 2*(q:Cyc q)+1 := by
        simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using (ZMod.natCast_self (2*q+1)).symm
      simpa [foldCycle,he,hlast] using H
    · have hgt : ¬ v.val ≤ 2*b := by omega
      have hpar : (v.val+1)%2 = 1 := by omega
      right
      simp [foldCycle,he,hgt,hpar]
  · have hlt : v.val+1 < 2*q+1 := by omega
    have he : (v+1).val = v.val+1 := by rw [hs,Nat.mod_eq_of_lt hlt]
    by_cases hinside : v.val+1 ≤ 2*b
    · left
      have hprev : v.val ≤ 2*b := by omega
      simp [foldCycle,he,hinside,hprev,Nat.cast_add]
    · by_cases hborder : v.val ≤ 2*b
      · left
        have hvb : v.val = 2*b := by omega
        have hpar : (v.val+1+1)%2 = 0 := by omega
        have H : (0:Cyc b) = 2*(b:Cyc b)+1 := by
          simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using (ZMod.natCast_self (2*b+1)).symm
        unfold foldCycle
        rw [he]
        rw [ite_eq_right hinside,ite_eq_left hborder,hpar,hvb]
        push_cast
        exact H
      · have hp : (v.val+1)%2 = 0 ∨ (v.val+1)%2 = 1 := Nat.mod_two_eq_zero_or_one _
        rcases hp with hp|hp
        · left
          have hp' : (v.val+1+1)%2 = 1 := by omega
          simp [foldCycle,he,hinside,hborder,hp,hp']
        · right
          have hp' : (v.val+1+1)%2 = 0 := by omega
          simp [foldCycle,he,hinside,hborder,hp,hp']

/-- Every vertex of the smaller odd cycle is hit by the fold. -/
theorem foldCycle_surjective (q b : ℕ) (hbq : b ≤ q) :
    Function.Surjective (foldCycle q b) := by
  intro w
  have hw := ZMod.val_lt w
  let v : Cyc q := (w.val : ℕ)
  have hv : v.val = w.val := ZMod.val_natCast_of_lt (by omega)
  have hb : v.val ≤ 2*b := by omega
  refine ⟨v,?_⟩
  unfold foldCycle
  rw [ite_eq_left hb,hv]
  exact ZMod.natCast_zmod_val w

def foldedRows (q b : ℕ) (i : Cyc b ⊕ Fin (b-1)) (v : Cyc q) : Bool :=
  fullRows b i (foldCycle q b v)

theorem foldedRows_no_successor (q b : ℕ) (hb : 0 < b) (hbq : b ≤ q)
    (i : Cyc b ⊕ Fin (b-1)) (v : Cyc q) (h : foldedRows q b i v = true) :
    foldedRows q b i (v+1) = false := by
  rcases foldCycle_successor q b hb hbq v with he|he
  · unfold foldedRows at *
    rw [he]
    exact fullRows_no_successor b hb i _ h
  · cases hbad : foldedRows q b i (v+1)
    · rfl
    · unfold foldedRows at *
      have H := fullRows_no_successor b hb i (foldCycle q b (v+1)) hbad
      rw [←he,h] at H
      contradiction

theorem foldedRows_total (q b : ℕ) (hb : 0 < b) :
    (∑ x, rowTable (R:=ℤ) (foldedRows q b) x) = 3*(b:ℤ) := by
  have H := rowTable_mass (R:=ℤ) (foldedRows q b) (fun _ => True)
  simp only [tableMass,ite_true] at H
  rw [H]
  simp [Fintype.card_sum,ZMod.card]
  omega

theorem foldedRows_ones (q b : ℕ) (v : Cyc q) :
    marginal (fun x => x v) (rowTable (R:=ℤ) (foldedRows q b)) true = b := by
  change tableMass (rowTable (R:=ℤ) (foldedRows q b)) (fun x => x v = true) = _
  rw [rowTable_mass]
  have H := fullRows_ones b (foldCycle q b v)
  change tableMass (rowTable (R:=ℤ) (fullRows b))
    (fun x => x (foldCycle q b v) = true) = _ at H
  rw [rowTable_mass] at H
  exact H

theorem foldedRows_zero_count (q b : ℕ) (hb : 0 < b) (hbq : b ≤ q) :
    rowTable (R:=ℤ) (foldedRows q b) (zeroRow q) = (b-1 : ℕ) := by
  unfold rowTable
  rw [Fintype.sum_sum_type]
  have H (s : Cyc b) : foldedRows q b (.inl s) ≠ zeroRow q := by
    intro he
    apply rotateRow_nonzero b hb s
    funext w
    obtain ⟨v,hv⟩ := foldCycle_surjective q b hbq w
    have h := congrFun he v
    simpa [foldedRows,fullRows,hv,zeroRow] using h
  have H2 (i : Fin (b-1)) : foldedRows q b (.inr i) = zeroRow q := rfl
  simp [H,H2]


theorem foldedRows_11 (q b : ℕ) (hb : 0 < b) (hbq : b ≤ q) (v : Cyc q) :
    tableMass (rowTable (R:=ℤ) (foldedRows q b))
      (fun x => x v = true ∧ x (v+1) = true) = 0 := by
  rw [rowTable_mass]
  apply Finset.sum_eq_zero
  intro i hi
  by_cases h : foldedRows q b i v = true
  · simp [h,foldedRows_no_successor q b hb hbq i v h]
  · simp [h]

theorem foldedRows_fit (q b : ℕ) (hb : 0 < b) (hbq : b ≤ q) :
    Fits q b (fun x => (rowTable (R:=ℤ) (foldedRows q b) x : ℝ)) := by
  constructor
  · unfold total
    rw [← Int.cast_sum,foldedRows_total q b hb]
    push_cast
    rfl
  · constructor
    · intro v
      change tableMass (fun x => (rowTable (R:=ℤ) (foldedRows q b) x : ℝ))
        (fun x => x v = true) = _
      rw [tableMass_cast_integer]
      change (marginal (fun x => x v) (rowTable (R:=ℤ) (foldedRows q b)) true : ℝ) = _
      rw [foldedRows_ones,Int.cast_natCast]
    · intro v
      change tableMass (fun x => (rowTable (R:=ℤ) (foldedRows q b) x : ℝ))
        (fun x => x v = true ∧ x (v+1) = true) = _
      rw [tableMass_cast_integer,foldedRows_11 q b hb hbq]
      norm_num

theorem tableMass_mul {q : ℕ} (t : (Cyc q → Bool) → ℝ) (d : ℝ)
    (P : (Cyc q → Bool) → Prop) [DecidablePred P] :
    tableMass (fun x => d*t x) P = d * tableMass t P := by
  unfold tableMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases h : P x <;> simp [h]

theorem fits_mul {q : ℕ} {m : ℝ} {t : (Cyc q → Bool) → ℝ}
    (hf : Fits q m t) (d : ℝ) : Fits q (d*m) (fun x => d*t x) := by
  refine ⟨?_,?_,?_⟩
  · unfold total at *
    change (∑ x, d*t x) = _
    rw [← Finset.mul_sum]
    change d*total t = 3*(d*m)
    rw [hf.1]
    ring
  · intro v
    change tableMass (fun x => d*t x) (fun x => x v = true) = _
    rw [tableMass_mul]
    exact congrArg (fun y => d*y) (hf.2.1 v)
  · intro v
    change tableMass (fun x => d*t x) (fun x => x v = true ∧ x (v+1) = true) = _
    rw [tableMass_mul]
    rw [show tableMass t (fun x => x v = true ∧ x (v+1) = true) = 0 from hf.2.2 v]
    ring

/-- Every scale 1..q gives an exact real and integer maximum on the same
actual odd cycle. This yields all fractions r/q as gaps without invoking
normality; the integer witnesses are pulled back along the explicit fold. -/
theorem oddCycle_all_residue_gap (q b : ℕ) (hb : 0 < b) (hbq : b ≤ q) :
    (∃ t : (Cyc q → Bool) → ℝ, Fits q b t ∧ (∀ x,0 ≤ t x) ∧
      t (zeroRow q) = (b:ℝ)*((q:ℝ)-1)/q) ∧
    (∀ t, Fits q b t → (∀ x,0 ≤ t x) → t (zeroRow q) ≤ (b:ℝ)*((q:ℝ)-1)/q) ∧
    (∃ z : (Cyc q → Bool) → ℤ, Fits q b (fun x => (z x : ℝ)) ∧ (∀ x,0 ≤ z x) ∧
      z (zeroRow q) = (b-1:ℕ)) ∧
    (∀ z : (Cyc q → Bool) → ℤ, Fits q b (fun x => (z x : ℝ)) →
      (∀ x,0 ≤ z x) → z (zeroRow q) ≤ (b-1:ℕ)) := by
  have hq : 0 < q := by omega
  have hqR : (0:ℝ)<q := by exact_mod_cast hq
  refine ⟨⟨fun x => (b:ℝ)*Fractional q x,?_,?_,?_⟩,?_,
    ⟨rowTable (R:=ℤ) (foldedRows q b),foldedRows_fit q b hb hbq,
      rowTable_nonnegative (foldedRows q b),foldedRows_zero_count q b hb hbq⟩,?_⟩
  · simpa using fits_mul (fractional_fits q hq) (b:ℝ)
  · intro x
    exact mul_nonneg (Nat.cast_nonneg _) (fractional_nonneg q x)
  · change (b:ℝ)*Fractional q (zeroRow q) = _
    rw [fractional_zero q hq,← mul_div_assoc]
  · intro t hf ht
    exact cap_of_fits q hq b t ht hf
  · intro z hf hz
    have H := cap_of_fits q hq b (fun x => (z x:ℝ)) (fun x => by exact_mod_cast hz x) hf
    have H' : (b:ℝ)*((q:ℝ)-1)/q < b := (div_lt_iff₀ hqR).mpr (by
      have hbR : (0:ℝ)<b := by exact_mod_cast hb
      nlinarith)
    have H'' : (z (zeroRow q):ℝ) < b := H.trans_lt H'
    have HZ : z (zeroRow q) < (b:ℤ) := by exact_mod_cast H''
    omega

theorem oddCycle_gap_value_at_residue (q b : ℕ) (hb : 0 < b) (hbq : b ≤ q) :
    (b:ℝ)*((q:ℝ)-1)/q - ((b-1:ℕ):ℝ) = ((q-b:ℕ):ℝ)/q := by
  have hq : 0 < q := by omega
  have hqR : (q:ℝ) ≠ 0 := by positivity
  rw [Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_sub hbq]
  push_cast
  apply mul_right_cancel₀ hqR
  rw [sub_mul,div_mul_cancel₀ _ hqR,div_mul_cancel₀ _ hqR]
  ring


#print axioms baseSet_card
#print axioms baseSet_no_successor
#print axioms rotateRow_singleton
#print axioms support_card_le_half
#print axioms upper_from_no_adjacent
#print axioms oddCycle_all_pair_margins_scaled
#print axioms fits_iff_full_graph_margins
#print axioms oddCycle_unit_exact_upper_gap
#print axioms foldCycle_successor
#print axioms foldCycle_surjective
#print axioms foldedRows_zero_count
#print axioms oddCycle_all_residue_gap
#print axioms oddCycle_gap_value_at_residue

end D5.S3.Combinatorics.Probability.GraphicalModels.BinaryPairwiseOddCycleSharp
