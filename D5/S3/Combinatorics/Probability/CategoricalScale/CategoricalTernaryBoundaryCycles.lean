/- GID: D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles
   mirror-E: none(waiver:literal-ternary-cycle-boundary)
   anchors: []
   utility: none
   digest: Exact ternary categorical cycle realization of nonnegative two-row coin matrices. -/
import D5.S3.Combinatorics.Probability.CategoricalBoundarySharpConductor

set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalTernaryBoundaryCycles
open scoped BigOperators
open Matrix
open D5.S3.Combinatorics.Probability.FixedAlphabetMarkov
open D5.S3.Combinatorics.Probability.CategoricalCycleConductor (LocalCell localTable table_uniform local_uniform_repr)
open D5.S3.Combinatorics.Probability.CategoricalBoundarySharpConductor

abbrev PlusBlocks (a b : ℕ) := Fin 1⊕(Fin (a+1)⊕Fin (b+1))
abbrev MinusBlocks (a b : ℕ) := Fin (a+b+1)⊕(Fin 1⊕Fin 1)
abbrev TernaryLocal (a b : ℕ) := Local (a+b+2)

def plusEquiv (a b : ℕ) : TernaryLocal a b≃PlusBlocks a b :=
  Fintype.equivOfCardEq (by simp [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc])
def minusEquiv (a b : ℕ) : TernaryLocal a b≃MinusBlocks a b :=
  Fintype.equivOfCardEq (by simp [Nat.add_assoc])

/-- Actual labels use finite block equivalences rather than rounded or
numerical occurrence counts. Each sign has at least one of every label. -/
def blockLabel {A B C : Type*} : A⊕(B⊕C)→Fin 3 :=
  Sum.elim (fun _=>0) (Sum.elim (fun _=>1) (fun _=>2))

def ternaryPlusLabel (a b : ℕ) : TernaryLocal a b→Fin 3 := blockLabel∘plusEquiv a b
def ternaryMinusLabel (a b : ℕ) : TernaryLocal a b→Fin 3 := blockLabel∘minusEquiv a b

def localThird (a b : ℕ) (p : LocalCell (a+b+2)) : Fin 3 :=
  if p.2.2 then ternaryPlusLabel a b p.2.1 else ternaryMinusLabel a b p.2.1

private theorem local_third_sum (a b : ℕ) (P t : ℤ) (v : Fin 3) :
    marginal (localThird a b) (localTable (a+b+2) P t) v=
      (∑ j : PlusBlocks a b,if blockLabel j=v then t else 0)+
      ∑ j : MinusBlocks a b,if blockLabel j=v then P-t else 0 := by
  classical
  unfold marginal
  simp [Fintype.sum_prod_type,Fintype.sum_bool,localThird,localTable,Finset.sum_add_distrib]
  have Hp := (plusEquiv a b).sum_comp (fun j=>if blockLabel j=v then t else 0)
  have Hm := (minusEquiv a b).sum_comp (fun j=>if blockLabel j=v then P-t else 0)
  first
  | change (∑ j : TernaryLocal a b,if blockLabel (plusEquiv a b j)=v then t else 0) +
        (∑ j : TernaryLocal a b,if blockLabel (minusEquiv a b j)=v then P-t else 0)=_
    rw [Hp,Hm]
    simp [Fintype.sum_sum_type]
  | change (∑ j : TernaryLocal a b,if blockLabel (minusEquiv a b j)=v then P-t else 0) +
        (∑ j : TernaryLocal a b,if blockLabel (plusEquiv a b j)=v then t else 0)=_
    rw [Hp,Hm,add_comm]
    simp [Fintype.sum_sum_type]

theorem local_third_one (a b : ℕ) (P t : ℤ) :
    marginal (localThird a b) (localTable (a+b+2) P t) 1=P+(a:ℤ)*t := by
  rw [local_third_sum]
  simp [Fintype.sum_sum_type,blockLabel]
  ring

theorem local_third_two (a b : ℕ) (P t : ℤ) :
    marginal (localThird a b) (localTable (a+b+2) P t) 2=P+(b:ℤ)*t := by
  rw [local_third_sum]
  simp [Fintype.sum_sum_type,blockLabel]
  ring

theorem local_third_zero (a b : ℕ) (P t : ℤ) :
    marginal (localThird a b) (localTable (a+b+2) P t) 0=((a:ℤ)+b+1)*P-((a:ℤ)+b)*t := by
  rw [local_third_sum]
  simp [Fintype.sum_sum_type,blockLabel]
  ring

theorem local_plus_label_surj (a b : ℕ) : Function.Surjective (ternaryPlusLabel a b) := by
  intro v
  fin_cases v
  · exact ⟨(plusEquiv a b).symm (Sum.inl 0),by simp [ternaryPlusLabel,blockLabel]⟩
  · exact ⟨(plusEquiv a b).symm (Sum.inr (Sum.inl 0)),by simp [ternaryPlusLabel,blockLabel]⟩
  · exact ⟨(plusEquiv a b).symm (Sum.inr (Sum.inr 0)),by simp [ternaryPlusLabel,blockLabel]⟩

variable {J : Type*} [Fintype J] [DecidableEq J]

abbrev TernaryCells (a b : J→ℕ) := Σ j : J,LocalCell (a j+b j+2)
abbrev TernaryVertices (a b : J→ℕ) := Σ j : J,Fin 1 × Local (a j+b j+2)

def ternaryFirst (a b : J→ℕ) (p : TernaryCells a b) : TernaryVertices a b := ⟨p.1,first p.2⟩
def ternarySecond (a b : J→ℕ) (p : TernaryCells a b) : TernaryVertices a b := ⟨p.1,second p.2⟩
def ternaryThird (a b : J→ℕ) (p : TernaryCells a b) : Fin 3 := localThird (a p.1) (b p.1) p.2

def ternaryTable (a b : J→ℕ) (P : ℤ) (t : J→ℤ) (p : TernaryCells a b) : ℤ :=
  localTable _ P (t p.1) p.2

def ternaryTarget (a b : J→ℕ) (P Y₁ Y₂ : ℤ) (z : TernaryCells a b→ℤ) : Prop :=
  (∀ v,marginal (ternaryFirst a b) z v=P) ∧
  (∀ v,marginal (ternarySecond a b) z v=P) ∧
  marginal (ternaryThird a b) z 1=(Fintype.card J:ℤ)*P+Y₁ ∧
  marginal (ternaryThird a b) z 2=(Fintype.card J:ℤ)*P+Y₂

/-- General dependent-owner marginal decomposition for any finite
dependent carrier and label family, not restricted to a cycle size or an
alphabet. The literal owner retains the component index. -/
theorem dependent_sigma_marginal {X Y : J→Type*}
    [∀ j,Fintype (X j)] [∀ j,DecidableEq (Y j)]
    (f : ∀ j : J,X j→Y j) (z : (Σ j,X j)→ℤ) (j : J) (v : Y j) :
    marginal (fun p : (Σ j,X j)=>(⟨p.1,f p.1 p.2⟩ : Σ j,Y j)) z ⟨j,v⟩=
      marginal (f j) (fun p=>z ⟨j,p⟩) v := by
  classical
  unfold marginal
  rw [Fintype.sum_sigma,Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    apply Finset.sum_eq_zero
    intro p _
    have H : (⟨k,f k p⟩ : Σ j,Y j)≠⟨j,v⟩ := fun h=>hk (congrArg Sigma.fst h)
    simp [H]
  · simp

/-- Every table in the actual uniform first-two marginal fibre is
determined by its literal alternating anchors. -/
theorem ternary_target_repr (a b : J→ℕ) (P Y₁ Y₂ : ℤ) (z : TernaryCells a b→ℤ)
    (h : ternaryTarget a b P Y₁ Y₂ z) :
    z=ternaryTable a b P (fun j=>z ⟨j,(0,0,true)⟩) := by
  have H (j : J) : (fun p : LocalCell (a j+b j+2)=>z ⟨j,p⟩)=
      localTable _ P (z ⟨j,(0,0,true)⟩) := by
    apply local_uniform_repr
    constructor
    · intro v
      exact (dependent_sigma_marginal (X:=fun i=>LocalCell (a i+b i+2)) (Y:=fun i=>Fin 1×Local (a i+b i+2)) (fun _=>first) z j v).symm.trans (h.1 ⟨j,v⟩)
    · intro v
      exact (dependent_sigma_marginal (X:=fun i=>LocalCell (a i+b i+2)) (Y:=fun i=>Fin 1×Local (a i+b i+2)) (fun _=>second) z j v).symm.trans (h.2.1 ⟨j,v⟩)
  funext p
  rcases p with ⟨j,p⟩
  exact congrFun (H j) p

/-- Literal named third margins are the two original nonnegative matrix
rows plus a fixed positive padding count per cycle. -/
theorem ternary_third_one (a b : J→ℕ) (P : ℤ) (t : J→ℤ) :
    marginal (ternaryThird a b) (ternaryTable a b P t) 1=
      (Fintype.card J:ℤ)*P+∑ j,(a j:ℤ)*t j := by
  classical
  unfold marginal
  rw [Fintype.sum_sigma]
  change (∑ j,marginal (localThird (a j) (b j)) (localTable _ P (t j)) 1)=_
  simp_rw [local_third_one]
  simp [Finset.sum_add_distrib]

theorem ternary_third_two (a b : J→ℕ) (P : ℤ) (t : J→ℤ) :
    marginal (ternaryThird a b) (ternaryTable a b P t) 2=
      (Fintype.card J:ℤ)*P+∑ j,(b j:ℤ)*t j := by
  classical
  unfold marginal
  rw [Fintype.sum_sigma]
  change (∑ j,marginal (localThird (a j) (b j)) (localTable _ P (t j)) 2)=_
  simp_rw [local_third_two]
  simp [Finset.sum_add_distrib]

theorem ternary_third_zero (a b : J→ℕ) (P : ℤ) (t : J→ℤ) :
    marginal (ternaryThird a b) (ternaryTable a b P t) 0=
      ∑ j,(((a j:ℤ)+b j+1)*P-((a j:ℤ)+b j)*t j) := by
  classical
  unfold marginal
  rw [Fintype.sum_sigma]
  change (∑ j,marginal (localThird (a j) (b j)) (localTable _ P (t j)) 0)=_
  simp_rw [local_third_zero]

theorem ternary_target_table (a b : J→ℕ) (P : ℤ) (t : J→ℤ) :
    ternaryTarget a b P (∑ j,(a j:ℤ)*t j) (∑ j,(b j:ℤ)*t j) (ternaryTable a b P t) := by
  refine ⟨?_,?_,ternary_third_one a b P t,ternary_third_two a b P t⟩
  · rintro ⟨j,v⟩
    change marginal (fun p : TernaryCells a b=> (⟨p.1,first p.2⟩ : TernaryVertices a b)) _ ⟨j,v⟩=_
    rw [dependent_sigma_marginal (fun _=>first)]
    exact (table_uniform _ P (t j)).1 v
  · rintro ⟨j,v⟩
    change marginal (fun p : TernaryCells a b=> (⟨p.1,second p.2⟩ : TernaryVertices a b)) _ ⟨j,v⟩=_
    rw [dependent_sigma_marginal (fun _=>second)]
    exact (table_uniform _ P (t j)).2 v

/-- The actual ternary categorical closed-box fibre is exactly two
arbitrary nonnegative integer column equations with unit-scale caps. -/
theorem ternary_actual_box_iff (a b : J→ℕ) (P Y₁ Y₂ : ℤ) :
    (∃ z,ternaryTarget a b P Y₁ Y₂ z ∧ ∀ p,0≤z p) ↔
    ∃ t : J→ℤ,(∀ j,0≤t j ∧ t j≤P) ∧ (∑ j,(a j:ℤ)*t j)=Y₁ ∧ (∑ j,(b j:ℤ)*t j)=Y₂ := by
  constructor
  · rintro ⟨z,h,hz⟩
    let t := fun j=>z ⟨j,(0,0,true)⟩
    have H : z=ternaryTable a b P t := ternary_target_repr a b P Y₁ Y₂ z h
    refine ⟨t,fun j=>⟨hz _,?_⟩,?_,?_⟩
    · have HH := hz ⟨j,(0,0,false)⟩
      rw [H] at HH
      simpa [ternaryTable,localTable] using HH
    · have HH := h.2.2.1
      rw [H,ternary_third_one] at HH
      omega
    · have HH := h.2.2.2
      rw [H,ternary_third_two] at HH
      omega
  · rintro ⟨t,ht,he₁,he₂⟩
    refine ⟨ternaryTable a b P t,?_,?_⟩
    · rw [← he₁,← he₂]; exact ternary_target_table a b P t
    · rintro ⟨j,i,l,v⟩
      cases v
      · exact sub_nonneg.mpr (ht j).2
      · exact (ht j).1

def boundaryACol (Δ t : ℕ) : Fin 5→ℕ :=
  ![t*boundaryA Δ t,t*boundaryB Δ t,0,1,Δ]
def boundaryBCol : Fin 5→ℕ := ![0,0,1,1,1]

theorem ternary_boundary_actual_iff (Δ t : ℕ) (m : ℤ) :
    (∃ z,ternaryTarget (boundaryACol Δ t) boundaryBCol m m 0 z ∧ ∀ p,0≤z p) ↔
    ∃ w : Fin 5→ℤ,(∀ j,0≤w j ∧ w j≤m) ∧ boundaryMatrix Δ t *ᵥ w=m • boundaryTarget := by
  rw [ternary_actual_box_iff]
  constructor
  · rintro ⟨w,hw,h₁,h₂⟩
    refine ⟨w,hw,?_⟩
    funext i
    fin_cases i
    · simpa [boundaryMatrix,boundaryACol,mulVec,dotProduct,Fin.sum_univ_succ,boundaryTarget] using h₁
    · simpa [boundaryMatrix,boundaryBCol,mulVec,dotProduct,Fin.sum_univ_succ,boundaryTarget] using h₂
  · rintro ⟨w,hw,h⟩
    refine ⟨w,hw,?_⟩
    constructor
    · simpa [boundaryMatrix,boundaryACol,mulVec,dotProduct,Fin.sum_univ_succ,boundaryTarget] using congrFun h (0:Fin 2)
    · simpa [boundaryMatrix,boundaryBCol,mulVec,dotProduct,Fin.sum_univ_succ,boundaryTarget] using congrFun h (1:Fin 2)

theorem ternary_boundary_period (Δ t : ℕ) (ht : 1≤t) (hΔ : t≤Δ) (m : ℤ) (hm : 0≤m)
    (h : ∃ z,ternaryTarget (boundaryACol Δ t) boundaryBCol m m 0 z ∧ ∀ p,0≤z p) : (t:ℤ)∣m :=
  boundary_period_necessary Δ t ht hΔ m hm ((ternary_boundary_actual_iff Δ t m).mp h)

theorem ternary_boundary_tail (Δ t : ℕ) (ht : 1≤t) (hΔ : t≤Δ) (q : ℤ)
    (hq : D5.S3.Combinatorics.Probability.CategoricalSmallDeterminantConductor.positiveConductor (boundaryB Δ t)≤q) :
    ∃ z,ternaryTarget (boundaryACol Δ t) boundaryBCol ((t:ℤ)*q) ((t:ℤ)*q) 0 z ∧ ∀ p,0≤z p :=
  (ternary_boundary_actual_iff Δ t _).mpr (boundary_sharp_tail Δ t ht hΔ q hq)

theorem ternary_boundary_last_gap (Δ t : ℕ) (ht : 1≤t) (hΔ : t≤Δ)
    (hb : 3≤boundaryB Δ t) :
    let m := (t:ℤ)*(D5.S3.Combinatorics.Probability.CategoricalSmallDeterminantConductor.positiveConductor (boundaryB Δ t)-1)
    ¬∃ z,ternaryTarget (boundaryACol Δ t) boundaryBCol m m 0 z ∧ ∀ p,0≤z p := by
  intro m h
  exact boundary_sharp_last_gap Δ t ht hΔ hb ((ternary_boundary_actual_iff Δ t m).mp h)


/-- The default third margin is determined by both named margins and all
actual vertex totals. -/
theorem ternary_default_margin (a b : J→ℕ) (P Y₁ Y₂ : ℤ) (z : TernaryCells a b→ℤ)
    (h : ternaryTarget a b P Y₁ Y₂ z) :
    marginal (ternaryThird a b) z 0=
      (∑ j,((a j:ℤ)+b j+1)*P)-Y₁-Y₂ := by
  let t := fun j=>z ⟨j,(0,0,true)⟩
  have H : z=ternaryTable a b P t := ternary_target_repr a b P Y₁ Y₂ z h
  have H₁ := h.2.2.1
  have H₂ := h.2.2.2
  rw [H,ternary_third_one] at H₁
  rw [H,ternary_third_two] at H₂
  rw [H,ternary_third_zero,Finset.sum_sub_distrib]
  simp only [add_mul,Finset.sum_add_distrib]
  linarith

def ternaryOwnerLink (a b : J→ℕ) (p q : TernaryCells a b) : Prop :=
  ternaryFirst a b p=ternaryFirst a b q ∨ ternarySecond a b p=ternarySecond a b q ∨
    ternaryThird a b p=ternaryThird a b q

theorem ternaryOwnerLink_symm (a b : J→ℕ) {p q : TernaryCells a b} (h : ternaryOwnerLink a b p q) :
    ternaryOwnerLink a b q p := by
  rcases h with h|h|h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr h.symm)

theorem ternaryPath_reverse (a b : J→ℕ) {p q : TernaryCells a b}
    (h : Relation.ReflTransGen (ternaryOwnerLink a b) p q) :
    Relation.ReflTransGen (ternaryOwnerLink a b) q p := by
  induction h with
  | refl=>exact Relation.ReflTransGen.refl
  | tail _ h ih=>exact (Relation.ReflTransGen.single (ternaryOwnerLink_symm a b h)).trans ih

def ternaryTwoLink (a b : J→ℕ) (p q : TernaryCells a b) : Prop :=
  ternaryFirst a b p=ternaryFirst a b q ∨ ternarySecond a b p=ternarySecond a b q

/-- A genuine local cycle is connected by its literal first and second
owner adjacencies. -/
theorem ternary_two_cycle_anchor_path (a b : J→ℕ) (j : J) (p : LocalCell (a j+b j+2)) :
    Relation.ReflTransGen (ternaryTwoLink a b) ⟨j,(0,0,true)⟩ ⟨j,p⟩ := by
  have H (n : ℕ) (hn : n<a j+b j+3) :
      Relation.ReflTransGen (ternaryTwoLink a b) ⟨j,(0,0,true)⟩ ⟨j,(0,⟨n,hn⟩,true)⟩ := by
    induction n with
    | zero=>exact Relation.ReflTransGen.refl
    | succ n ih=>
      have hn' : n<a j+b j+3 := by omega
      have h₁ : ternaryTwoLink a b ⟨j,(0,⟨n,hn'⟩,true)⟩ ⟨j,(0,⟨n,hn'⟩,false)⟩ := Or.inl rfl
      have h₂ : ternaryTwoLink a b ⟨j,(0,⟨n,hn'⟩,false)⟩ ⟨j,(0,⟨n+1,hn⟩,true)⟩ := by
        apply Or.inr
        simp [ternarySecond,second,nxt,Nat.mod_eq_of_lt hn]
      exact ((ih hn').tail h₁).tail h₂
  rcases p with ⟨i,k,v⟩
  have hi : i=0 := by apply Fin.ext; omega
  subst i
  cases v
  · apply (H k.val k.isLt).tail
    exact Or.inl rfl
  · exact H k.val k.isLt

theorem ternary_cycle_anchor_path (a b : J→ℕ) (j : J) (p : LocalCell (a j+b j+2)) :
    Relation.ReflTransGen (ternaryOwnerLink a b) ⟨j,(0,0,true)⟩ ⟨j,p⟩ := by
  have H : ternaryTwoLink a b ≤ ternaryOwnerLink a b := fun _ _ h=>h.elim Or.inl (fun hh=>Or.inr (Or.inl hh))
  exact Relation.ReflTransGen.mono H _ _ (ternary_two_cycle_anchor_path a b j p)

/-- Every pair of literal cells in the full three-owner incidence carrier
is connected through actual shared third labels and the local first/second
cycle paths. No claim the first-two graph alone is connected. -/
theorem ternary_owner_connected (a b : J→ℕ) (p q : TernaryCells a b) :
    Relation.ReflTransGen (ternaryOwnerLink a b) p q := by
  obtain ⟨l,hl⟩ := local_plus_label_surj (a q.1) (b q.1) (ternaryThird a b p)
  let r : TernaryCells a b := ⟨q.1,(0,l,true)⟩
  have h₁ : ternaryOwnerLink a b p r := by
    apply Or.inr; apply Or.inr
    simpa [r,ternaryThird,localThird] using hl.symm
  have h₂ := ternaryPath_reverse a b (ternary_cycle_anchor_path a b q.1 (0,l,true))
  have h₃ := ternary_cycle_anchor_path a b q.1 q.2
  exact (Relation.ReflTransGen.single h₁).trans (h₂.trans h₃)

/-- The original boundary signed target is in the literal categorical
integer image, including all three owner values. -/
theorem ternary_boundary_signed_target (Δ t : ℕ) :
    ∃ z,ternaryTarget (boundaryACol Δ t) boundaryBCol 1 1 0 z := by
  obtain ⟨w,hw⟩ := boundary_matrix_surjective Δ t boundaryTarget
  refine ⟨ternaryTable (boundaryACol Δ t) boundaryBCol 1 w,?_⟩
  have h₁ : (∑ j,(boundaryACol Δ t j:ℤ)*w j)=1 := by
    simpa [boundaryMatrix,boundaryACol,mulVec,dotProduct,Fin.sum_univ_succ,boundaryTarget] using congrFun hw (0:Fin 2)
  have h₂ : (∑ j,(boundaryBCol j:ℤ)*w j)=0 := by
    simpa [boundaryMatrix,boundaryBCol,mulVec,dotProduct,Fin.sum_univ_succ,boundaryTarget] using congrFun hw (1:Fin 2)
  have H := ternary_target_table (boundaryACol Δ t) boundaryBCol 1 w
  rw [h₁,h₂] at H
  exact H

/-- Every literal owner target is positive for actual tables at scale one,
even though the exposed free face may have some zero hidden cells. -/
theorem ternary_boundary_owner_positive (Δ t : ℕ) (z : TernaryCells (boundaryACol Δ t) boundaryBCol→ℤ)
    (h : ternaryTarget (boundaryACol Δ t) boundaryBCol 1 1 0 z) :
    (∀ v,0<marginal (ternaryFirst _ _) z v) ∧
    (∀ v,0<marginal (ternarySecond _ _) z v) ∧
    ∀ v,0<marginal (ternaryThird _ _) z v := by
  refine ⟨fun v=>by rw [h.1]; norm_num,fun v=>by rw [h.2.1]; norm_num,?_⟩
  intro v
  fin_cases v
  · change 0<marginal (ternaryThird _ _) z 0
    rw [ternary_default_margin _ _ 1 1 0 z h]
    simp [boundaryACol,boundaryBCol,Fin.sum_univ_succ]
    have hA : 0≤(t:ℤ)*(boundaryA Δ t:ℤ) := by positivity
    have hB : 0≤(t:ℤ)*(boundaryB Δ t:ℤ) := by positivity
    omega
  · change 0<marginal (ternaryThird _ _) z 1
    rw [h.2.2.1]; norm_num
  · change 0<marginal (ternaryThird _ _) z 2
    rw [h.2.2.2]; norm_num

#print axioms dependent_sigma_marginal
#print axioms ternary_two_cycle_anchor_path
#print axioms ternary_boundary_owner_positive
#print axioms ternary_boundary_signed_target
#print axioms ternary_owner_connected
#print axioms ternary_cycle_anchor_path
#print axioms ternary_default_margin
#print axioms local_third_one
#print axioms local_third_two
#print axioms local_third_zero
#print axioms ternary_target_repr
#print axioms ternary_third_one
#print axioms ternary_third_two
#print axioms ternary_actual_box_iff
#print axioms ternary_boundary_actual_iff
#print axioms ternary_boundary_period
#print axioms ternary_boundary_tail
#print axioms ternary_boundary_last_gap
end D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalTernaryBoundaryCycles
