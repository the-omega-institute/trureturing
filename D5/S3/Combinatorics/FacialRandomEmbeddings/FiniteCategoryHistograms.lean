/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms
   mirror-E: none(waiver:literal-signed-word-histogram)
   anchors: []
   utility: none
   digest: Exact finite category-histogram counts and literal signed-flag physical constraints. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralCapExcessPolynomial
import D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralDecoderRefinement
import Mathlib.Data.List.FinRange
import Mathlib.Data.Sym.Card
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators
namespace FiniteCategoryHistograms
variable {A J : Type*} [Fintype J] [DecidableEq J] [DecidableEq A]

abbrev Local (t : A → J) (c : J → ℕ) := (j : J) → Sym {a : A // t a = j} (c j)
abbrev Histogram (t : A → J) (c : J → ℕ) :=
  {m : Sym A (∑ j, c j) // ∀ j, ((m : Multiset A).filter (fun a => t a = j)).card = c j}

def component (t : A → J) (c : J → ℕ) (x : Local t c) (j : J) : Multiset A :=
  (x j : Multiset {a : A // t a = j}).map Subtype.val

omit [Fintype J] [DecidableEq J] [DecidableEq A] in
theorem component_card (t : A → J) (c : J → ℕ) (x : Local t c) (j : J) :
    (component t c x j).card = c j := by
  simp [component]

omit [Fintype J] [DecidableEq J] [DecidableEq A] in
theorem component_support (t : A → J) (c : J → ℕ) (x : Local t c) (j : J)
    (a : A) (ha : a ∈ component t c x j) : t a = j := by
  obtain ⟨v, _, hv⟩ := Multiset.mem_map.mp ha
  rw [← hv]
  exact v.property

omit [Fintype J] [DecidableEq J] in
theorem component_count_zero (t : A → J) (c : J → ℕ) (x : Local t c) (j : J)
    (a : A) (ha : t a ≠ j) : (component t c x j).count a = 0 := by
  apply Multiset.count_eq_zero.mpr
  exact fun h => ha (component_support t c x j a h)

def combined (t : A → J) (c : J → ℕ) (x : Local t c) : Multiset A :=
  ∑ j, component t c x j

theorem combined_filter (t : A → J) (c : J → ℕ) (x : Local t c) (j : J) :
    (combined t c x).filter (fun a => t a = j) = component t c x j := by
  apply Multiset.ext.mpr
  intro a
  rw [Multiset.count_filter]
  split
  · rename_i h
    simp only [combined, Multiset.count_sum']
    apply Finset.sum_eq_single j
    · intro i _ hi
      exact component_count_zero t c x i a (h ▸ Ne.symm hi)
    · simp
  · rename_i h
    exact (component_count_zero t c x j a h).symm

def assemble (t : A → J) (c : J → ℕ) (x : Local t c) : Histogram t c :=
  ⟨⟨combined t c x, by simp [combined, Multiset.card_sum, component_card]⟩, by
    intro j
    exact (congrArg Multiset.card (combined_filter t c x j)).trans (component_card t c x j)⟩

def restricted (t : A → J) (m : Multiset A) (j : J) : Multiset {a : A // t a = j} :=
  (m.filter (fun a => t a = j)).attach.map
    (fun a => ⟨a.val, (Multiset.mem_filter (p := fun a => t a = j) (s := m) |>.mp a.property).2⟩)

omit [Fintype J] [DecidableEq A] in
theorem restricted_map (t : A → J) (m : Multiset A) (j : J) :
    (restricted t m j).map Subtype.val = m.filter (fun a => t a = j) := by
  rw [restricted, Multiset.map_map]
  exact Multiset.attach_map_val _

def disassemble (t : A → J) (c : J → ℕ) (m : Histogram t c) : Local t c :=
  fun j => ⟨restricted t (m.1 : Multiset A) j, by
    rw [← Multiset.card_map Subtype.val, restricted_map]
    exact m.property j⟩

theorem combined_disassemble (t : A → J) (c : J → ℕ) (m : Histogram t c) :
    combined t c (disassemble t c m) = (m.1 : Multiset A) := by
  apply Multiset.ext.mpr
  intro a
  rw [combined, Multiset.count_sum']
  calc
    _ = ∑ j : J, (Multiset.filter (fun a => t a = j) (m.1 : Multiset A)).count a := by
      apply Finset.sum_congr rfl
      intro j _
      change ((restricted t (m.1 : Multiset A) j).map Subtype.val).count a = _
      rw [restricted_map]
    _ = _ := by simp [Multiset.count_filter]

def equiv (t : A → J) (c : J → ℕ) : Local t c ≃ Histogram t c where
  toFun := assemble t c
  invFun := disassemble t c
  left_inv x := by
    funext j
    apply Sym.ext
    apply Multiset.map_injective (f := (Subtype.val : {a : A // t a = j} → A)) Subtype.val_injective
    change (restricted t (combined t c x) j).map Subtype.val = component t c x j
    rw [restricted_map, combined_filter]
  right_inv m := by
    apply Subtype.ext
    apply Sym.ext
    exact combined_disassemble t c m

theorem cardinal [Fintype A] (t : A → J) (c : J → ℕ) [Fintype (Histogram t c)] :
    Fintype.card (Histogram t c) = ∏ j, (Fintype.card {a : A // t a = j} + c j - 1).choose (c j) := by
  rw [← Fintype.card_congr (equiv t c), Fintype.card_pi]
  exact Finset.prod_congr rfl (fun j _ => Sym.card_sym_eq_choose (c j))

end FiniteCategoryHistograms
open scoped BigOperators
open Polynomial DiamondExterior DiamondLiteralPartition DiamondDirectedJoin
open DiamondCapOwnedMarkGluing.CyclicFlags DiamondCapLabelledDeficit
open ActualDiamondDecoder
namespace LiteralCategoryHistograms
noncomputable section
theorem count_coeff (cap : Bool) (d : ℕ) :
    (Finset.univ.filter (fun w : Fin 64 => decide (returnType w = 2) = cap ∧ flagExcess w = d)).card =
    (if cap = true then (18 : ℕ[X]) else 14+8*X+16*X^2+8*X^5).coeff d := by
  have h := congrArg (fun p : ℕ[X] => p.coeff d) (local_flag_excess cap false)
  simp only [Bool.false_eq_true, ite_false, finsetSum_coeff, coeff_X_pow] at h
  rw [Finset.sum_boole] at h
  rw [← h]
  congr 1
  ext w
  simp [flagFibre, eq_comm]
theorem cap_coeff (d : ℕ) :
   (Finset.univ.filter (fun w : Fin 64 => returnType w=2 ∧ flagExcess w=d)).card =
   if d=0 then 18 else 0 := by
  have h := count_coeff true d
  change _ = (18 : ℕ[X]).coeff d at h
  rw [show (18 : ℕ[X]) = C 18 by norm_num, coeff_C] at h
  simpa [eq_comm] using h
theorem noncap_coeff (d : ℕ) :
   (Finset.univ.filter (fun w : Fin 64 => returnType w≠2 ∧ flagExcess w=d)).card =
   (if d=0 then 14 else 0) + (if d=1 then 8 else 0) +
     (if d=2 then 16 else 0) + (if d=5 then 8 else 0) := by
  have h := count_coeff false d
  change _ = (14+8*X+16*X^2+8*X^5 : ℕ[X]).coeff d at h
  rw [show (14 : ℕ[X]) = C 14 by norm_num, coeff_add, coeff_add, coeff_add, coeff_C] at h
  simpa [← Polynomial.C_eq_natCast, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, eq_comm] using h
theorem cap_excess_zero (w : Fin 64) (hw : returnType w = 2) : flagExcess w = 0 := by
  by_contra hn
  have h := cap_coeff (flagExcess w)
  simp only [ite_eq_right hn] at h
  have hm : w ∈ Finset.univ.filter (fun v : Fin 64 => returnType v = 2 ∧ flagExcess v = flagExcess w) := by simp [hw]
  exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨w,hm⟩)) h

theorem noncap_excess_support (w : Fin 64) (hw : returnType w ≠ 2) :
    flagExcess w=0 ∨ flagExcess w=1 ∨ flagExcess w=2 ∨ flagExcess w=5 := by
  by_contra hn
  push Not at hn
  have h := noncap_coeff (flagExcess w)
  simp only [ite_eq_right hn.1, ite_eq_right hn.2.1, ite_eq_right hn.2.2.1, ite_eq_right hn.2.2.2, Nat.add_zero] at h
  have hm : w ∈ Finset.univ.filter (fun v : Fin 64 => returnType v ≠ 2 ∧ flagExcess v = flagExcess w) := by simp [hw]
  exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨w,hm⟩)) h

def category (w : Fin 64) : Fin 5 :=
   if returnType w=2 then 0 else if flagExcess w=0 then 1 else if flagExcess w=1 then 2 else if flagExcess w=2 then 3 else 4
theorem category_iff (w : Fin 64) :
    (category w=0 ↔ returnType w=2) ∧
    (category w=1 ↔ returnType w≠2 ∧ flagExcess w=0) ∧
    (category w=2 ↔ returnType w≠2 ∧ flagExcess w=1) ∧
    (category w=3 ↔ returnType w≠2 ∧ flagExcess w=2) ∧
    (category w=4 ↔ returnType w≠2 ∧ flagExcess w=5) := by
  by_cases h : returnType w=2
  · simp [category,h]
  · rcases noncap_excess_support w h with h0|h1|h2|h5
    · simp [category,h,h0]
    · simp [category,h,h1]
    · simp [category,h,h2]
    · simp [category,h,h5]

def sizes : Fin 5 → ℕ := ![18,14,8,16,8]
theorem category_card (j : Fin 5) : Fintype.card {w : Fin 64 // category w=j} = sizes j := by
  rw [Fintype.card_subtype]
  fin_cases j
  · have hset : (Finset.univ.filter (fun w : Fin 64=>category w=0)) = Finset.univ.filter (fun w : Fin 64=>returnType w=2 ∧ flagExcess w=0) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (category_iff w).1.trans ⟨fun h=>⟨h,cap_excess_zero w h⟩, And.left⟩
    change (Finset.univ.filter (fun w : Fin 64=>category w=0)).card = 18
    rw [hset,cap_coeff]
    decide
  · have hset : (Finset.univ.filter (fun w : Fin 64=>category w=1)) = Finset.univ.filter (fun w : Fin 64=>returnType w≠2 ∧ flagExcess w=0) := by
      ext w
      simpa using (category_iff w).2.1
    change (Finset.univ.filter (fun w : Fin 64=>category w=1)).card = 14
    rw [hset,noncap_coeff]
    decide
  · have hset : (Finset.univ.filter (fun w : Fin 64=>category w=2)) = Finset.univ.filter (fun w : Fin 64=>returnType w≠2 ∧ flagExcess w=1) := by
      ext w
      simpa using (category_iff w).2.2.1
    change (Finset.univ.filter (fun w : Fin 64=>category w=2)).card = 8
    rw [hset,noncap_coeff]
    decide
  · have hset : (Finset.univ.filter (fun w : Fin 64=>category w=3)) = Finset.univ.filter (fun w : Fin 64=>returnType w≠2 ∧ flagExcess w=2) := by
      ext w
      simpa using (category_iff w).2.2.2.1
    change (Finset.univ.filter (fun w : Fin 64=>category w=3)).card = 16
    rw [hset,noncap_coeff]
    decide
  · have hset : (Finset.univ.filter (fun w : Fin 64=>category w=4)) = Finset.univ.filter (fun w : Fin 64=>returnType w≠2 ∧ flagExcess w=5) := by
      ext w
      simpa using (category_iff w).2.2.2.2
    change (Finset.univ.filter (fun w : Fin 64=>category w=4)).card = 8
    rw [hset,noncap_coeff]
    decide
theorem literal_cardinal (c : Fin 5 → ℕ) :
    Fintype.card (FiniteCategoryHistograms.Histogram category c) =
      (c 0+17).choose (c 0) * (c 1+13).choose (c 1) * (c 2+7).choose (c 2) *
      (c 3+15).choose (c 3) * (c 4+7).choose (c 4) := by
  have h := FiniteCategoryHistograms.cardinal category c
  calc
    _ = ∏ j : Fin 5, (Fintype.card {w : Fin 64 // category w=j}+c j-1).choose (c j) := by
      exact h
    _ = _ := by
      simp_rw [category_card]
      simp [Fin.prod_univ_succ, sizes]
      ring_nf

def excess : Fin 5 → ℕ := ![0,0,1,2,5]
theorem category_excess (w : Fin 64) : flagExcess w = excess (category w) := by
  by_cases h : returnType w=2
  · simp [category,h,excess,cap_excess_zero w h]
  · rcases noncap_excess_support w h with h0|h1|h2|h5
    · simp [category,h,h0,excess]
    · simp [category,h,h1,excess]
    · simp [category,h,h2,excess]
    · simp [category,h,h5,excess]

def count {n : ℕ} (w : Fin n → Fin 64) (j : Fin 5) : ℕ :=
  (Finset.univ.filter (fun i => category (w i)=j)).card
theorem count_cap {n : ℕ} (w : Fin (n+2) → Fin 64) :
    count w 0 = (typePositions w 2).card := by
  apply congrArg Finset.card
  ext i
  simpa [count,typePositions] using (category_iff (w i)).1

theorem count_excess {n : ℕ} (w : Fin n → Fin 64) :
    (∑ i, flagExcess (w i)) = count w 2 + 2*count w 3 + 5*count w 4 := by
  calc
    _ = ∑ i, excess (category (w i)) := by simp_rw [category_excess]
    _ = ∑ j : Fin 5, ∑ i ∈ Finset.univ with category (w i) = j, excess j :=
      (Finset.sum_fiberwise' Finset.univ (fun i => category (w i)) excess).symm
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      simp [Fin.sum_univ_succ, excess, count]
      ring

theorem physical_histogram_constraints {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card) (w : Fin (n+2) → Fin 64) (hw : w ∈ physical R δ) :
    R.card ≤ count w 0 ∧ δ = count w 2 + 2*count w 3 + 5*count w 4 := by
  have h := Finset.mem_filter.mp hw
  have hc : 2≤(typePositions w 2).card := hR.trans (Finset.card_le_card h.2.1)
  constructor
  · rw [count_cap]
    exact Finset.card_le_card h.2.1
  · have he := sum_mark_eq_excess w hc
    have hm := h.2.2
    rw [count_excess] at he
    omega
end
end LiteralCategoryHistograms

namespace LiteralCategoryHistograms
noncomputable section
def wordSym {N : ℕ} (w : Fin N→Fin 64) : Sym (Fin 64) N :=
  ⟨(List.ofFn w : Multiset (Fin 64)),by simp⟩

theorem wordSym_surj {N : ℕ} : Function.Surjective (wordSym : (Fin N→Fin 64)→Sym (Fin 64) N) := by
  intro s
  obtain ⟨m,hm⟩ := s
  obtain ⟨l,hl⟩ := Quotient.exists_rep m
  change (l : Multiset (Fin 64))=m at hl
  subst m
  change l.length=N at hm
  subst N
  refine ⟨l.get,?_⟩
  apply Sym.ext
  change (List.ofFn l.get : Multiset (Fin 64))=(l : Multiset (Fin 64))
  rw [List.ofFn_get]

theorem wordSym_perm {N : ℕ} (w : Fin N→Fin 64) (σ : Equiv.Perm (Fin N)) :
    wordSym (fun i=>w (σ.symm i))=wordSym w := by
  apply Sym.ext
  exact Multiset.coe_eq_coe.mpr (Equiv.Perm.ofFn_comp_perm σ.symm w)

def symCount {N : ℕ} (m : Sym (Fin 64) N) (j : Fin 5) : ℕ :=
  ((m : Multiset (Fin 64)).filter (fun a => category a = j)).card

theorem wordSym_count {N : ℕ} (w : Fin N→Fin 64) (j : Fin 5) :
    symCount (wordSym w) j = count w j := by
  unfold symCount count wordSym
  change (Multiset.filter (fun a => category a=j) (List.ofFn w : Multiset (Fin 64))).card = _
  rw [List.ofFn_eq_map]
  change (Multiset.filter (fun a => category a=j) (Multiset.map w (List.finRange N : Multiset (Fin N)))).card = _
  rw [Multiset.filter_map, Multiset.card_map]
  have hu : (Finset.univ : Finset (Fin N)).val = (List.finRange N : Multiset (Fin N)) := by
    rw [Fin.univ_def]
  rw [←hu, ← Finset.filter_val]
  rfl

theorem count_sym_sum {N : ℕ} (m : Sym (Fin 64) N) : ∑ j, symCount m j = N := by
  obtain ⟨w,rfl⟩ := wordSym_surj m
  simp_rw [wordSym_count, count, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

theorem physical_representation {n : ℕ} (R A : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2 ≤ R.card) (hRA : R ⊆ A) (m : Sym (Fin 64) (n+2))
    (hb : symCount m 0=A.card)
    (hd : symCount m 2+2*symCount m 3+5*symCount m 4=δ) :
    ∃ w : Fin (n+2)→Fin 64, w∈physical R δ ∧ typePositions w 2=A ∧ wordSym w=m := by
  obtain ⟨w,hw⟩ := wordSym_surj m
  have hc : (typePositions w 2).card=A.card := by
    rw [← count_cap, ← wordSym_count, hw, hb]
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_map_finset_eq (typePositions w 2) A hc
  let v : Fin (n+2)→Fin 64 := fun i=>w (σ.symm i)
  have hv : typePositions v 2=A := by
    exact (mask_perm w σ).trans hσ
  have hm : wordSym v=m := (wordSym_perm w σ).trans hw
  have hp : R⊆typePositions v 2 := hv ▸ hRA
  have htwo : 2≤(typePositions v 2).card := hR.trans (Finset.card_le_card hp)
  have htot := sum_mark_eq_excess v htwo
  rw [count_excess, ← wordSym_count, ← wordSym_count, ← wordSym_count, hm, hd] at htot
  exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,htot⟩,hv,hm⟩
end
end LiteralCategoryHistograms

namespace LiteralCategoryHistograms
noncomputable section
def assign {N : ℕ} (m : Sym (Fin 64) N) (j : Fin 5) : Fin (N+1) :=
  ⟨symCount m j, Nat.lt_succ_of_le (by
    unfold symCount
    exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq Sym.card_coe)⟩

def orbitSet (N b δ : ℕ) : Finset (Sym (Fin 64) N) :=
  Finset.univ.filter (fun m=>symCount m 0=b ∧ symCount m 2+2*symCount m 3+5*symCount m 4=δ)

def assignments (N b δ : ℕ) : Finset (Fin 5→Fin (N+1)) :=
  Finset.univ.filter (fun c=>(∑ j,(c j).val)=N ∧ (c 0).val=b ∧
    (c 2).val+2*(c 3).val+5*(c 4).val=δ)

theorem assign_mapsTo (N b δ : ℕ) :
    Set.MapsTo (assign (N:=N)) ↑(orbitSet N b δ) ↑(assignments N b δ) := by
  intro m hm
  have h := (Finset.mem_filter.mp hm).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,count_sym_sum m,h⟩

theorem assigned_fibre_card (N b δ : ℕ) (c : Fin 5→Fin (N+1))
    (hc : c∈assignments N b δ) :
    ((orbitSet N b δ).filter (fun m=>assign m=c)).card =
      ((c 0).val+17).choose (c 0).val * ((c 1).val+13).choose (c 1).val *
      ((c 2).val+7).choose (c 2).val * ((c 3).val+15).choose (c 3).val *
      ((c 4).val+7).choose (c 4).val := by
  classical
  let c' : Fin 5→ℕ := fun j=>(c j).val
  have hs : (∑ j,c' j)=N := (Finset.mem_filter.mp hc).2.1
  have hg := (Finset.mem_filter.mp hc).2.2
  let e : ↥((orbitSet N b δ).filter (fun m=>assign m=c)) ≃ FiniteCategoryHistograms.Histogram category c' :=
    Equiv.subtypeEquiv (Sym.cast hs.symm) (by
      intro m
      simp only [Finset.mem_filter, orbitSet, Finset.mem_univ, true_and]
      change ((symCount m 0=b ∧ symCount m 2+2*symCount m 3+5*symCount m 4=δ) ∧ assign m=c) ↔
        (∀ j, symCount m j=c' j)
      constructor
      · rintro ⟨_,h⟩ j
        exact congrArg Fin.val (congrFun h j)
      · intro h
        constructor
        · simpa only [h] using hg
        · funext j
          exact Fin.ext (h j))
  rw [← Fintype.card_coe, Fintype.card_congr e]
  exact literal_cardinal c'

theorem orbit_partition_card (N b δ : ℕ) :
    (orbitSet N b δ).card =
    ∑ c ∈ assignments N b δ,
      ((c 0).val+17).choose (c 0).val * ((c 1).val+13).choose (c 1).val *
      ((c 2).val+7).choose (c 2).val * ((c 3).val+15).choose (c 3).val *
      ((c 4).val+7).choose (c 4).val := by
  rw [Finset.card_eq_sum_card_fiberwise (assign_mapsTo N b δ)]
  exact Finset.sum_congr rfl (assigned_fibre_card N b δ)

theorem physical_orbit_image {n : ℕ} (R A : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card) (hRA : R⊆A) :
    ((physical R δ).filter (fun w=>typePositions w 2=A)).image wordSym =
      orbitSet (n+2) A.card δ := by
  ext m
  constructor
  · intro hm
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hp,ha⟩ := Finset.mem_filter.mp hw
    have h := physical_histogram_constraints R δ hR w hp
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_,?_⟩
    · rw [wordSym_count,count_cap,ha]
    · simpa only [wordSym_count] using h.2.symm
  · intro hm
    obtain ⟨_,hb,hd⟩ := Finset.mem_filter.mp hm
    obtain ⟨w,hp,ha,hw⟩ := physical_representation R A δ hR hRA m hb hd
    exact Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨hp,ha⟩,hw⟩
end
end LiteralCategoryHistograms

#print axioms FiniteCategoryHistograms.component_card
#print axioms FiniteCategoryHistograms.component_support
#print axioms FiniteCategoryHistograms.component_count_zero
#print axioms FiniteCategoryHistograms.combined_filter
#print axioms FiniteCategoryHistograms.restricted_map
#print axioms FiniteCategoryHistograms.combined_disassemble
#print axioms FiniteCategoryHistograms.equiv
#print axioms FiniteCategoryHistograms.cardinal
#print axioms LiteralCategoryHistograms.count_coeff
#print axioms LiteralCategoryHistograms.cap_coeff
#print axioms LiteralCategoryHistograms.noncap_coeff
#print axioms LiteralCategoryHistograms.cap_excess_zero
#print axioms LiteralCategoryHistograms.noncap_excess_support
#print axioms LiteralCategoryHistograms.category_iff
#print axioms LiteralCategoryHistograms.category_card
#print axioms LiteralCategoryHistograms.literal_cardinal
#print axioms LiteralCategoryHistograms.category_excess
#print axioms LiteralCategoryHistograms.count_cap
#print axioms LiteralCategoryHistograms.count_excess
#print axioms LiteralCategoryHistograms.physical_histogram_constraints
#print axioms LiteralCategoryHistograms.wordSym_surj
#print axioms LiteralCategoryHistograms.wordSym_perm
#print axioms LiteralCategoryHistograms.wordSym_count
#print axioms LiteralCategoryHistograms.count_sym_sum
#print axioms LiteralCategoryHistograms.physical_representation
#print axioms LiteralCategoryHistograms.assign_mapsTo
#print axioms LiteralCategoryHistograms.assigned_fibre_card
#print axioms LiteralCategoryHistograms.orbit_partition_card
#print axioms LiteralCategoryHistograms.physical_orbit_image
