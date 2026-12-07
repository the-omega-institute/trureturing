/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/TwelveArcExclusion/WordModel
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: none
   digest: Transport of the original active labels to signed cycle words. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.TwelveArcExclusion.Checker
import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.TwelveArcStructure
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites

open Finset AceskaLortRippergerSparsest14
open DDMOGThreeNodeOrnaments (magnitudes)
open Equiv.Perm

open private Digit Form negForm evaluate cutoff magnitudeForm wForm minority inventory stepWords from D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.TwelveArcExclusion.Checker

private abbrev Vertex := Fin 12
private abbrev Shape := Fin 3

private def leftSize : Shape → ℕ := ![6, 3, 5]

/-- The two step-by-two orbits occupy contiguous intervals. -/
private def leftCycle : Shape → List Vertex :=
  ![[0, 6, 1, 7, 2, 8, 3, 9, 4, 10, 5, 11], [0, 2, 1], [0, 3, 1, 4, 2]]

private def rightCycle : Shape → List Vertex :=
  ![[], [3, 8, 4, 9, 5, 10, 6, 11, 7], [5, 9, 6, 10, 7, 11, 8]]

private def layout (k : Shape) : Equiv.Perm Vertex :=
  (leftCycle k).formPerm * (rightCycle k).formPerm

private def partition : Shape → Multiset ℕ := ![{12}, {3, 9}, {5, 7}]

private theorem formPerm_cycleType {α : Type} [Fintype α] [DecidableEq α]
    (l : List α) (distinct : l.Nodup) (long : 2 ≤ l.length) :
    l.formPerm.cycleType = {l.length} := by
  rw [(List.isCycle_formPerm distinct long).cycleType,
    List.support_formPerm_of_nodup _ distinct, List.card_toFinset]
  · rw [List.dedup_eq_self.mpr distinct]
  · intro x hx
    simp [hx] at long

private theorem layout_cycleType (k : Shape) : (layout k).cycleType = partition k := by
  have left : ∀ k, (leftCycle k).Nodup ∧ 2 ≤ (leftCycle k).length := by decide +kernel
  by_cases hk : k = 0
  · subst k
    have empty : rightCycle 0 = [] := rfl
    rw [layout, empty, List.formPerm_nil, mul_one,
      formPerm_cycleType _ (left 0).1 (left 0).2]
    rfl
  have right : ∀ k : Shape, k ≠ 0 → (rightCycle k).Nodup ∧ 2 ≤ (rightCycle k).length :=
    by decide +kernel
  have still : ∀ k : Shape, ∀ v : Vertex,
      (leftCycle k).formPerm v = v ∨ (rightCycle k).formPerm v = v := by decide +kernel
  have sizes : ∀ k : Shape, k ≠ 0 →
      ({(leftCycle k).length} + {(rightCycle k).length} : Multiset ℕ) = partition k :=
    by decide +kernel
  have hd : (leftCycle k).formPerm.Disjoint (rightCycle k).formPerm := still k
  rw [layout, hd.cycleType_mul, formPerm_cycleType _ (left k).1 (left k).2,
    formPerm_cycleType _ (right k hk).1 (right k hk).2, sizes k hk]

private theorem cycleType_transport {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (p : Equiv.Perm α) :
    (e.permCongr p).cycleType = p.cycleType := by
  let u : β ≃ {x : β // x ∈ (Set.univ : Set β)} :=
    { toFun := fun x => ⟨x, Set.mem_univ x⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let _ : DecidablePred (fun x : β => x ∈ (Set.univ : Set β)) := fun _ => isTrue trivial
  have extP : p.extendDomain (e.trans u) = e.permCongr p := by
    ext x
    rw [Equiv.Perm.extendDomain_apply_subtype (e := p) (f := e.trans u) (Set.mem_univ x)]
    rfl
  rw [← extP, Equiv.Perm.cycleType_extendDomain]

private theorem transport {α : Type} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) (size : Fintype.card α = 12)
    (k : Shape) (parts : p.cycleType = partition k) :
    ∃ e : Vertex ≃ α, ∀ v, e (layout k v) = p (e v) := by
  let e₀ : Vertex ≃ α := (Fintype.equivFinOfCardEq size).symm
  have hc : (e₀.permCongr (layout k)).cycleType = p.cycleType := by
    rw [cycleType_transport, layout_cycleType, parts]
  obtain ⟨q, hq⟩ := isConj_iff.mp (isConj_of_cycleType_eq hc)
  refine ⟨e₀.trans q, fun v => ?_⟩
  have hmul := congrArg (fun σ : Equiv.Perm α => σ * q) hq
  have he := congrArg (fun σ : Equiv.Perm α => σ (e₀ v)) hmul
  simpa [Equiv.trans_apply, mul_assoc, Equiv.Perm.mul_apply] using he

private abbrev Role := Fin 4 × Fin 3

private def majorityCode (mixed : Bool) (site : Fin 4) : Digit :=
  2 * site.val + if site = 3 ∨ (mixed = true ∧ site = 0) then 1 else 0

private def roleCode (mixed : Bool) (r : Role) : Digit :=
  if r.2 = 2 then majorityCode mixed r.1 ^^^ 1 else majorityCode mixed r.1

private theorem code_facts : ∀ mixed : Bool,
    (∀ r : Role, roleCode mixed r < 8) ∧
    (∀ r : Role, minority mixed (roleCode mixed r) = true ↔ r.2 = 2) ∧
    (∀ r s : Role, roleCode mixed r = roleCode mixed s → r.1 = s.1) ∧
    (∀ r s : Role, minority mixed (roleCode mixed s) = true →
      roleCode mixed r = roleCode mixed s ^^^ 1 → r.1 = s.1 ∧ r.2 ≠ 2) :=
  by decide +kernel

/-- The word records signed magnitudes in the transported square-orbit coordinates.
The labels in the recurrence, cutoff, and site equations are the original labels. -/
structure WordModel (k : Shape) (mixed : Bool) (w : Vertex → Digit) where
  label : Vertex → ℤ
  gap : Form
  positive : 0 < gap.1 ∧ 0 < gap.2.1 ∧ 0 < gap.2.2
  injective : Function.Injective label
  high : ∀ v, evaluate (cutoff mixed) gap < label v
  step : ∀ v, label (layout k (layout k v)) =
    label v - evaluate (wForm mixed (w (layout k v))) gap
  separation : ∀ x z, minority mixed (w z) = true → w x = w z ^^^ 1 →
    label x + evaluate (cutoff mixed) gap < label z
  balance : ∀ x y z, minority mixed (w z) = true → w x = w z ^^^ 1 →
    w y = w x → x ≠ y → label x + label y = label z
  counts : (List.ofFn w).Perm (inventory mixed)

private theorem normalized_signs {a b c d u v w : ℤ}
    (ordered : 0 < a ∧ a < b ∧ b < c ∧ c < d)
    (hu : u = a ∨ u = -a) (hv : v = b ∨ v = -b) (hw : w = c ∨ w = -c)
    (total : u + v + w - d = 0) :
    v = b ∧ w = c ∧ ((u = a ∧ d = a + b + c) ∨ (u = -a ∧ d = -a + b + c)) := by
  omega

set_option maxHeartbeats 1200000 in
private theorem graph_word {W : Type} [Fintype W] [DecidableEq W] {H : Digraph W} {h : W → ℤ} {n : ℕ}
    (C : TwelveArcStructure n H h) (k : Shape)
    (parts : C.successor.cycleType = partition k) :
    ∃ (mixed : Bool) (w : Vertex → Digit), Nonempty (WordModel k mixed w) := by
  classical
  let sites := (magnitudes (weight H h)).erase 0
  let siteOrder : Fin 4 ≃o sites := sites.orderIsoOfFin C.sites_card
  let mag (i : Fin 4) : ℤ := ((siteOrder i).val : ℤ)
  let triple (i : Fin 4) := C.site (siteOrder i).val (siteOrder i).property
  let atRole (r : Role) : Active H h :=
    if r.2 = 0 then (triple r.1).first
    else if r.2 = 1 then (triple r.1).second else (triple r.1).minority
  have atRole_zero (i : Fin 4) : atRole (i, 0) = (triple i).first := rfl
  have atRole_one (i : Fin 4) : atRole (i, 1) = (triple i).second := rfl
  have atRole_two (i : Fin 4) : atRole (i, 2) = (triple i).minority := rfl
  have role_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 :=
    (by decide +kernel : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j
  have weight_role (r : Role) :
      weight H h (atRole r) =
        if r.2 = 2 then -(triple r.1).majorityWeight else (triple r.1).majorityWeight := by
    obtain ⟨i, j⟩ := r
    rcases role_cases j with rfl | rfl | rfl
    · exact (triple i).first_weight
    · exact (triple i).second_weight
    · exact (triple i).minority_weight
  have abs_role (r : Role) : (weight H h (atRole r)).natAbs = (siteOrder r.1).val := by
    rw [weight_role]
    split_ifs <;> simp [(triple r.1).magnitude]
  have labels_ordered (i : Fin 4) :
      h (atRole (i, 0)) < h (atRole (i, 1)) ∧ h (atRole (i, 1)) < h (atRole (i, 2)) := by
    simp only [atRole_zero, atRole_one, atRole_two]
    exact ⟨(triple i).ordered, by have := (triple i).second_separated; omega⟩
  have role_injective : Function.Injective atRole := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ he
    have hs := congrArg (fun v : Active H h => (weight H h v).natAbs) he
    rw [abs_role, abs_role] at hs
    have eq := siteOrder.injective (Subtype.ext hs)
    change i = i' at eq
    subst i'
    have hl := congrArg (fun v : Active H h => h v) he
    obtain ⟨h01, h12⟩ := labels_ordered i
    rcases role_cases j with rfl | rfl | rfl <;>
      rcases role_cases j' with rfl | rfl | rfl <;> first | rfl | omega
  let roleEquiv : Role ≃ Active H h := Equiv.ofBijective atRole
    ((Fintype.bijective_iff_injective_and_card atRole).mpr ⟨role_injective, by
      rw [C.active_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]⟩)
  have mag_pos (i : Fin 4) : 0 < mag i := by
    change (0 : ℤ) < ((siteOrder i).val : ℤ)
    exact_mod_cast Nat.pos_of_ne_zero (mem_erase.mp (siteOrder i).property).1
  have mag_mono : StrictMono mag := by
    intro i j hij
    change ((siteOrder i).val : ℤ) < ((siteOrder j).val : ℤ)
    exact_mod_cast (show (siteOrder i).val < (siteOrder j).val from siteOrder.strictMono hij)
  have mag_le (i : Fin 4) : mag i ≤ n := by
    have hb := C.weights_bounded (triple i).first
    rw [(triple i).first_weight, ← Int.natCast_natAbs, (triple i).magnitude] at hb
    exact hb
  let reverse : Bool := decide (0 < (triple 3).majorityWeight)
  let p : Equiv.Perm (Active H h) := if reverse then C.successor⁻¹ else C.successor
  let signed (x : ℤ) : ℤ := if reverse then -x else x
  let maj (i : Fin 4) := signed (triple i).majorityWeight
  have signed_neg (x : ℤ) : signed (-x) = -signed x := by
    simp only [signed]
    split <;> simp
  have maj_sign (i : Fin 4) : maj i = mag i ∨ maj i = -mag i := by
    have hs : ((triple i).majorityWeight.natAbs : ℤ) = mag i := by
      rw [(triple i).magnitude]
    have abs := Int.natAbs_eq (triple i).majorityWeight
    rw [hs] at abs
    simp only [maj, signed]
    split <;> omega
  have last_sign : maj 3 = -mag 3 := by
    have hs : ((triple 3).majorityWeight.natAbs : ℤ) = mag 3 := by
      rw [(triple 3).magnitude]
    have abs := Int.natAbs_eq (triple 3).majorityWeight
    rw [hs] at abs
    have hp := mag_pos 3
    simp only [maj, signed, reverse, decide_eq_true_eq]
    split <;> omega
  have pparts : p.cycleType = partition k := by
    unfold p
    split
    · rw [Equiv.Perm.cycleType_inv, parts]
    · exact parts
  have wr (v : Active H h) : signed (weight H h v) = h (p.symm v) - h (p v) := by
    unfold signed p
    split
    · have hh := C.weight_eq v
      change -(weight H h v) = h (C.successor v) - h (C.successor.symm v)
      omega
    · exact C.weight_eq v
  have total : ∑ i : Fin 4, maj i = 0 := by
    have allWeights : ∑ v : Active H h, signed (weight H h v) = 0 := by
      simp only [wr, sum_sub_distrib]
      rw [Equiv.sum_comp p.symm (fun v : Active H h => h v),
        Equiv.sum_comp p (fun v : Active H h => h v), sub_self]
    rw [← Equiv.sum_comp roleEquiv, Fintype.sum_prod_type] at allWeights
    have role_sum (i : Fin 4) :
        ∑ j : Fin 3, signed (weight H h (roleEquiv (i, j))) = maj i := by
      change ∑ j : Fin 3, signed (weight H h (atRole (i, j))) = maj i
      simp only [weight_role, Fin.sum_univ_succ, Fin.sum_univ_zero]
      change signed (triple i).majorityWeight + (signed (triple i).majorityWeight +
        (signed (-(triple i).majorityWeight) + 0)) = maj i
      rw [signed_neg]
      unfold maj
      omega
    simp_rw [role_sum] at allWeights
    exact allWeights
  have total' : maj 0 + maj 1 + maj 2 - mag 3 = 0 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at total
    change maj 0 + (maj 1 + (maj 2 + (maj 3 + 0))) = 0 at total
    rw [last_sign] at total
    omega
  obtain ⟨s₁, s₂, hsign⟩ := normalized_signs
    ⟨mag_pos 0, mag_mono (by decide : (0 : Fin 4) < 1),
      mag_mono (by decide : (1 : Fin 4) < 2), mag_mono (by decide : (2 : Fin 4) < 3)⟩
    (maj_sign 0) (maj_sign 1) (maj_sign 2) total'
  have signs : ∃ mixed : Bool,
      maj 0 = (if mixed then -mag 0 else mag 0) ∧
        evaluate (cutoff mixed) (mag 0, mag 1 - mag 0, mag 2 - mag 1) = mag 3 := by
    rcases hsign with ⟨h₀, hd⟩ | ⟨h₀, hd⟩
    · exact ⟨false, h₀, by simp [cutoff, evaluate]; omega⟩
    · exact ⟨true, h₀, by simp [cutoff, evaluate]; omega⟩
  obtain ⟨mixed, s₀, hd⟩ := signs
  let gap : Form := (mag 0, mag 1 - mag 0, mag 2 - mag 1)
  have hm (i : Fin 4) : evaluate (wForm mixed (majorityCode mixed i)) gap = maj i := by
    cases mixed <;> fin_cases i <;>
      simp [wForm, majorityCode, magnitudeForm, cutoff, evaluate, negForm, gap] at s₀ hd ⊢ <;>
      omega
  have hf (r : Role) :
      evaluate (wForm mixed (roleCode mixed r)) gap = signed (weight H h (atRole r)) := by
    rw [weight_role]
    by_cases hj : r.2 = 2
    · have opposite : ∀ (m : Bool) (i : Fin 4),
          wForm m (majorityCode m i ^^^ 1) = negForm (wForm m (majorityCode m i)) :=
        by decide +kernel
      simp only [roleCode, hj, ↓reduceIte, opposite, signed_neg]
      have he := hm r.1
      change evaluate (negForm (wForm mixed (majorityCode mixed r.1))) gap = -maj r.1
      simp only [evaluate, negForm, neg_mul] at he ⊢
      omega
    · simp only [roleCode, hj, ↓reduceIte]
      exact hm r.1
  obtain ⟨e, he⟩ := transport p C.active_card k pparts
  let role (v : Vertex) := roleEquiv.symm (e v)
  let w (v : Vertex) := roleCode mixed (role v)
  let L (v : Vertex) := h (e v)
  have er (v : Vertex) : atRole (role v) = e v := roleEquiv.apply_symm_apply (e v)
  have role_inj : Function.Injective role := roleEquiv.symm.injective.comp e.injective
  have sameSite (x z : Vertex) (hz : minority mixed (w z) = true) (hx : w x = w z ^^^ 1) :
      (role x).1 = (role z).1 ∧ (role x).2 ≠ 2 ∧ (role z).2 = 2 := by
    obtain ⟨he, hn⟩ := (code_facts mixed).2.2.2 _ _ hz hx
    exact ⟨he, hn, ((code_facts mixed).2.1 _).mp hz⟩
  have minority_label (v : Vertex) (hv : (role v).2 = 2) :
      L v = h (triple (role v).1).minority := by
    rw [show L v = h (atRole (role v)) by rw [er]]
    simp [atRole, hv]
  have majority_label (v : Vertex) (hv : (role v).2 ≠ 2) :
      L v = h (triple (role v).1).first ∨ L v = h (triple (role v).1).second := by
    rw [show L v = h (atRole (role v)) by rw [er]]
    rcases role_cases (role v).2 with he | he | he
    · exact Or.inl (by simp [atRole, he])
    · exact Or.inr (by simp [atRole, he])
    · exact (hv he).elim
  refine ⟨mixed, w, ⟨{
    label := L
    gap := gap
    positive := ⟨mag_pos 0, sub_pos.mpr (mag_mono (by decide : (0 : Fin 4) < 1)),
      sub_pos.mpr (mag_mono (by decide : (1 : Fin 4) < 2))⟩
    injective := C.label_injective.comp e.injective
    high := fun v => by
      change evaluate (cutoff mixed) gap < h (e v)
      rw [hd]
      exact (mag_le 3).trans_lt (C.labels_high (e v))
    step := ?_
    separation := ?_
    balance := ?_
    counts := ?_ }⟩⟩
  · intro v
    have hW := hf (role (layout k v))
    rw [er, he v, wr, p.symm_apply_apply] at hW
    have hL : L (layout k (layout k v)) = h (p (p (e v))) := by
      simp only [L, he]
    change evaluate (wForm mixed (w (layout k v))) gap =
      L v - h (p (p (e v))) at hW
    omega
  · intro x z hz hx
    obtain ⟨hs, hx', hz'⟩ := sameSite x z hz hx
    rw [minority_label z hz', hd]
    rcases majority_label x hx' with he | he <;> rw [he, hs]
    · exact add_lt_add_of_le_of_lt (le_refl _) (lt_of_le_of_lt (mag_le 3)
        (C.labels_high (triple (role z).1).second)) |>.trans_eq (triple (role z).1).balance
    · have hb := (triple (role z).1).balance
      have hh := C.labels_high (triple (role z).1).first
      have hm := mag_le 3
      omega
  · intro x y z hz hx hy hxy
    obtain ⟨hsx, hx', hz'⟩ := sameSite x z hz hx
    obtain ⟨hsy, hy', _⟩ := sameSite y z hz (hy.trans hx)
    rw [minority_label z hz']
    have hn : (role x).2 ≠ (role y).2 := fun hh =>
      hxy (role_inj (Prod.ext (hsx.trans hsy.symm) hh))
    have lx : L x = h (atRole (role x)) := by rw [er]
    have ly : L y = h (atRole (role y)) := by rw [er]
    rw [lx, ly]
    have hb := (triple (role z).1).balance
    rcases role_cases (role x).2 with jx | jx | jx <;>
      rcases role_cases (role y).2 with jy | jy | jy <;>
      first
      | exact (hx' jx).elim
      | exact (hy' jy).elim
      | exact (hn (jx.trans jy.symm)).elim
      | rw [show role x = ((role z).1, 0) from Prod.ext hsx jx,
          show role y = ((role z).1, 1) from Prod.ext hsy jy, atRole_zero, atRole_one]
        exact hb
      | rw [show role x = ((role z).1, 1) from Prod.ext hsx jx,
          show role y = ((role z).1, 0) from Prod.ext hsy jy, atRole_one, atRole_zero,
          add_comm]
        exact hb
  · let grid : Role ≃ Vertex := finProdFinEquiv (m := 4) (n := 3)
    let r : Equiv.Perm Vertex := (e.trans roleEquiv.symm).trans grid
    have wEq : (roleCode mixed ∘ grid.symm) ∘ r = w := by
      funext v
      simp [r, w, role]
    rw [← wEq]
    apply (r.ofFn_comp_perm (roleCode mixed ∘ grid.symm)).trans
    cases mixed <;> decide +kernel


private def rightSize (k : Shape) := 12 - leftSize k

private theorem orbit_sizes : ∀ k : Shape,
    0 < leftSize k ∧ 0 < rightSize k ∧ leftSize k + rightSize k = 12 := by decide +kernel

private def leftVertex (k : Shape) (i : ℕ) : Vertex :=
  ⟨i % leftSize k, (Nat.mod_lt _ (orbit_sizes k).1).trans_le (by
    have h := (orbit_sizes k).2.2
    omega)⟩

private def rightVertex (k : Shape) (i : ℕ) : Vertex :=
  ⟨leftSize k + i % rightSize k, by
    have hb := Nat.mod_lt i (orbit_sizes k).2.1
    have hsize := (orbit_sizes k).2.2
    omega⟩

private def leftWord (k : Shape) (w : Vertex → Digit) : List Digit :=
  List.ofFn fun i : Fin (leftSize k) => w (leftVertex k i)

private def rightWord (k : Shape) (w : Vertex → Digit) : List Digit :=
  List.ofFn fun i : Fin (rightSize k) => w (rightVertex k i)

private theorem orbit_square :
    (∀ (k : Shape) (i : Fin (leftSize k)),
      layout k (layout k (leftVertex k i)) = leftVertex k (i.val + 1)) ∧
    (∀ (k : Shape) (i : Fin (rightSize k)),
      layout k (layout k (rightVertex k i)) = rightVertex k (i.val + 1)) := by decide +kernel

private theorem orbit_next :
    (∀ (k : Shape) (i : Fin (leftSize k)), layout k (leftVertex k i) =
      if k = 0 then rightVertex k i else leftVertex k (i.val + (leftSize k + 1)/2)) ∧
    (∀ (k : Shape) (i : Fin (rightSize k)), layout k (rightVertex k i) =
      if k = 0 then leftVertex k (i.val+1) else rightVertex k (i.val + (rightSize k + 1)/2)) :=
  by decide +kernel

private theorem list_orbits (k : Shape) (w : Vertex → Digit) :
    leftWord k w ++ rightWord k w = List.ofFn w := by
  have shift : (List.ofFn fun i : Fin (leftSize k + rightSize k) =>
      w (Fin.cast (orbit_sizes k).2.2 i)) = List.ofFn w := by
    refine List.ext_getElem (by simp [(orbit_sizes k).2.2]) (fun i hi hj => ?_)
    simp only [List.getElem_ofFn]
    rfl
  rw [← shift, List.ofFn_add]
  unfold leftWord rightWord
  congr 1
  · apply congrArg List.ofFn
    funext i
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  · apply congrArg List.ofFn
    funext i
    congr 1
    exact Fin.ext (congrArg (leftSize k + ·) (Nat.mod_eq_of_lt i.isLt))

private theorem step_word_get (k : Shape) (w : Vertex → Digit) :
    let xs := leftWord k w
    let ys := rightWord k w
    let u := (stepWords xs ys (k == 0)).1
    let v := (stepWords xs ys (k == 0)).2
    u.length = leftSize k ∧ v.length = rightSize k ∧
    (∀ i (hi : i < u.length), u[i] = w (layout k (leftVertex k i))) ∧
    (∀ i (hi : i < v.length), v[i] = w (layout k (rightVertex k i))) := by
  dsimp
  by_cases he : k = 0
  · subst k
    simp only [stepWords, beq_self_eq_true, ↓reduceIte, leftWord, rightWord,
      List.length_rotate, List.length_ofFn]
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro i hi
      rw [List.getElem_ofFn, orbit_next.1 0 ⟨i, hi⟩]
      rfl
    · intro i hi
      have hi' : i < rightSize 0 := hi
      rw [List.getElem_rotate, List.getElem_ofFn, orbit_next.2 0 ⟨i, hi'⟩]
      simp [leftVertex]
  · have hbeq : (k == 0) = false := by simpa using he
    simp only [stepWords, hbeq, Bool.false_eq_true, ↓reduceIte, leftWord, rightWord,
      List.length_rotate, List.length_ofFn, true_and]
    refine ⟨?_, ?_⟩
    · intro i hi
      rw [List.getElem_rotate, List.getElem_ofFn, orbit_next.1 k ⟨i, by simpa using hi⟩]
      simp [he, leftVertex]
    · intro i hi
      rw [List.getElem_rotate, List.getElem_ofFn, orbit_next.2 k ⟨i, by simpa using hi⟩]
      simp [he, rightVertex]

private def orbitEquiv (k : Shape) : Fin (leftSize k) ⊕ Fin (rightSize k) ≃ Vertex :=
  finSumFinEquiv.trans (finCongr (orbit_sizes k).2.2)

private def rotation (k : Shape) (a : Fin (leftSize k)) (b : Fin (rightSize k)) :
    Equiv.Perm Vertex :=
  (orbitEquiv k).permCongr (Equiv.sumCongr (finRotate _ ^ a.val) (finRotate _ ^ b.val))

set_option maxHeartbeats 1600000 in
private theorem rotation_commutes :
    ∀ (k : Shape) (a : Fin (leftSize k)) (b : Fin (rightSize k)),
      (k = 0 → a.val = b.val) →
        ∀ v : Vertex, rotation k a b (layout k v) = layout k (rotation k a b v) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem rotation_action :
    (∀ (k : Shape) (a : Fin (leftSize k)) (b : Fin (rightSize k)) (i : Fin (leftSize k)),
      rotation k a b (leftVertex k i) = leftVertex k (i.val + a.val)) ∧
    (∀ (k : Shape) (a : Fin (leftSize k)) (b : Fin (rightSize k)) (i : Fin (rightSize k)),
      rotation k a b (rightVertex k i) = rightVertex k (i.val + b.val)) := by
  decide +kernel

private def WordModel.reindex {k : Shape} {mixed : Bool} {w : Vertex → Digit}
    (M : WordModel k mixed w) (p : Equiv.Perm Vertex)
    (commute : ∀ v, p (layout k v) = layout k (p v)) : WordModel k mixed (w ∘ p) where
  label := M.label ∘ p
  gap := M.gap
  positive := M.positive
  injective := M.injective.comp p.injective
  high := fun v => M.high (p v)
  step := fun v => by simpa only [Function.comp_apply, commute] using M.step (p v)
  separation := fun x z => M.separation (p x) (p z)
  balance := fun x y z hz hx hy hxy => M.balance (p x) (p y) (p z) hz hx hy
    (fun he => hxy (p.injective he))
  counts := (p.ofFn_comp_perm w).trans M.counts

private def Anchored (xs : List Digit) : Prop := ∀ d ∈ xs, xs.headD 0 ≤ d

private theorem anchored_word {k : Shape} {mixed : Bool} {w : Vertex → Digit}
    (M : WordModel k mixed w) :
    ∃ w' : Vertex → Digit, Nonempty (WordModel k mixed w') ∧
      Anchored (leftWord k w') ∧ (k ≠ 0 → Anchored (rightWord k w')) := by
  have : NeZero (leftSize k) := ⟨(orbit_sizes k).1.ne'⟩
  have : NeZero (rightSize k) := ⟨(orbit_sizes k).2.1.ne'⟩
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image (univ : Finset (Fin (leftSize k)))
    (fun i => w (leftVertex k i)) univ_nonempty
  obtain ⟨b₀, _, hb⟩ := Finset.exists_min_image (univ : Finset (Fin (rightSize k)))
    (fun i => w (rightVertex k i)) univ_nonempty
  let b : Fin (rightSize k) :=
    if h : k = 0 then ⟨a.val, by
      exact a.isLt.trans_eq (h.symm ▸ (rfl : leftSize 0 = rightSize 0))⟩ else b₀
  have sync (h : k = 0) : a.val = b.val := by simp [b, h]
  let p := rotation k a b
  refine ⟨w ∘ p, ⟨M.reindex p (rotation_commutes k a b sync)⟩, ?_, ?_⟩
  · intro d hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
    have atZero : (leftWord k (w ∘ p)).headD 0 = w (leftVertex k a) := by
      unfold leftWord
      rw [List.headD_eq_head?_getD, List.head?_eq_getElem?,
        getElem?_pos _ _ (by simpa using (orbit_sizes k).1), List.getElem_ofFn]
      change w (rotation k a b (leftVertex k (⟨0, (orbit_sizes k).1⟩ : Fin (leftSize k)))) =
        w (leftVertex k a)
      rw [rotation_action.1]
      simp only [Nat.zero_add]
    rw [atZero]
    change w (leftVertex k a) ≤ w (rotation k a b (leftVertex k i))
    rw [rotation_action.1]
    have hmin := ha ⟨(i.val + a.val) % leftSize k, Nat.mod_lt _ (orbit_sizes k).1⟩ (mem_univ _)
    simpa only [leftVertex, Nat.mod_mod] using hmin
  · intro hk d hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
    have he : b = b₀ := by simp [b, hk]
    have atZero : (rightWord k (w ∘ p)).headD 0 = w (rightVertex k b₀) := by
      unfold rightWord
      rw [List.headD_eq_head?_getD, List.head?_eq_getElem?,
        getElem?_pos _ _ (by simpa using (orbit_sizes k).2.1), List.getElem_ofFn]
      change w (rotation k a b (rightVertex k (⟨0, (orbit_sizes k).2.1⟩ : Fin (rightSize k)))) =
        w (rightVertex k b₀)
      rw [rotation_action.2, he]
      simp only [Nat.zero_add]
    rw [atZero]
    change w (rightVertex k b₀) ≤ w (rotation k a b (rightVertex k i))
    rw [rotation_action.2, he]
    have hmin := hb ⟨(i.val + b₀.val) % rightSize k, Nat.mod_lt _ (orbit_sizes k).2.1⟩ (mem_univ _)
    simpa only [rightVertex, Nat.mod_mod] using hmin


end D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites
