/- GID: D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus
   mirror-E: none(waiver:actual-bridge-cactus-reduction)
   anchors: []
   utility: none
   digest: Literal ternary star-tree bridge cactus and exact categorical box reduction. -/
import D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalTernaryBoundaryCycles

set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalTernaryBridgeCactus
open scoped BigOperators
open Matrix
open D5.S3.Combinatorics.Probability.FixedAlphabetMarkov
open D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalTernaryBoundaryCycles
open D5.S3.Combinatorics.Probability.CategoricalCycleConductor (LocalCell localTable)
open D5.S3.Combinatorics.Probability.CategoricalBoundarySharpConductor

/-- Pushforward of a literal categorical marginal along any deterministic
owner coarsening, by exact finite summation. -/
theorem marginal_pushforward {I A B : Type*} [Fintype I] [Fintype A] [DecidableEq A] [DecidableEq B]
    (lab : I→A) (coarse : A→B) (z : I→ℤ) (v : B) :
    marginal (coarse∘lab) z v=∑ a,if coarse a=v then marginal lab z a else 0 := by
  classical
  unfold marginal
  have H (a : A) : (if coarse a=v then (∑ p,if lab p=a then z p else 0) else 0)=
      ∑ p,if coarse a=v ∧ lab p=a then z p else 0 := by
    by_cases h : coarse a=v <;> simp [h]
  simp_rw [H]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_eq_single (lab p)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- Literal owner marginal on a sum carrier splits as the exact sum of
the component owner margins. -/
theorem marginal_sum_carrier {I J A : Type*} [Fintype I] [Fintype J] [DecidableEq A]
    (f : I→A) (g : J→A) (z : I⊕J→ℤ) (v : A) :
    marginal (Sum.elim f g) z v=marginal f (z∘Sum.inl) v+marginal g (z∘Sum.inr) v := by
  simp [marginal,Fintype.sum_sum_type]
  rfl

variable {J : Type*} [Fintype J] [DecidableEq J]

abbrev BridgeIndex (r : J) := {j : J // j≠r}
abbrev BridgeCells (a b : J→ℕ) (r : J) := TernaryCells a b⊕BridgeIndex r

/-- Each bridge joins the root cycle left vertex to the nonroot cycle's
right vertex. The bridge edges have the common default third label. -/
def bridgeFirst (a b : J→ℕ) (r : J) : BridgeCells a b r→TernaryVertices a b :=
  Sum.elim (ternaryFirst a b) (fun _=>⟨ r,(0,0)⟩)
def bridgeSecond (a b : J→ℕ) (r : J) : BridgeCells a b r→TernaryVertices a b :=
  Sum.elim (ternarySecond a b) (fun j=>⟨j.1,(0,0)⟩)
def bridgeThird (a b : J→ℕ) (r : J) : BridgeCells a b r→Fin 3 :=
  Sum.elim (ternaryThird a b) (fun _=>0)

def bridgeTable (a b : J→ℕ) (r : J) (P : ℤ) (t : J→ℤ) : BridgeCells a b r→ℤ :=
  Sum.elim (ternaryTable a b P t) (fun _=>P)

/-- Actual raw target: original first-two marginals include the baseline
bridge counts; named third margins retain their exact occurrence padding. -/
def bridgeTarget (a b : J→ℕ) (r : J) (P Y₁ Y₂ : ℤ) (z : BridgeCells a b r→ℤ) : Prop :=
  (∀ v,marginal (bridgeFirst a b r) z v=marginal (bridgeFirst a b r) (bridgeTable a b r P 0) v) ∧
  (∀ v,marginal (bridgeSecond a b r) z v=marginal (bridgeSecond a b r) (bridgeTable a b r P 0) v) ∧
  marginal (bridgeThird a b r) z 1=(Fintype.card J:ℤ)*P+Y₁ ∧
  marginal (bridgeThird a b r) z 2=(Fintype.card J:ℤ)*P+Y₂

/-- A nonroot cycle has exactly one incoming right-end bridge and no
left-end bridge; its coarse right-minus-left marginal is the value of
that actual bridge cell, even for signed tables. -/
theorem bridge_cycle_difference (a b : J→ℕ) (r : J) (z : BridgeCells a b r→ℤ)
    (j : BridgeIndex r) :
    marginal (Sigma.fst∘bridgeSecond a b r) z j.1=
      marginal (Sigma.fst∘bridgeFirst a b r) z j.1+z (Sum.inr j) := by
  classical
  have hF : Sigma.fst∘bridgeFirst a b r=(Sum.elim (fun p : TernaryCells a b=>p.1)
      (fun _ : BridgeIndex r=>r)) := by funext p; cases p <;> rfl
  have hS : Sigma.fst∘bridgeSecond a b r=(Sum.elim (fun p : TernaryCells a b=>p.1)
      (fun k : BridgeIndex r=>k.1)) := by funext p; cases p <;> rfl
  rw [hF,hS,marginal_sum_carrier,marginal_sum_carrier]
  have HF : marginal (fun _ : BridgeIndex r=>r) (z∘Sum.inr) j.1=0 := by
    simp [marginal,Ne.symm j.2]
  have HS : marginal (fun k : BridgeIndex r=>k.1) (z∘Sum.inr) j.1=z (Sum.inr j) := by
    unfold marginal
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      have H : k.1≠j.1 := fun h=>hk (Subtype.ext h)
      simp [H]
    · simp
  rw [HF,HS,add_zero]

/-- Every actual bridge count is forced by the literal raw first and
second vertex margins. -/
theorem bridge_forced (a b : J→ℕ) (r : J) (P Y₁ Y₂ : ℤ) (z : BridgeCells a b r→ℤ)
    (h : bridgeTarget a b r P Y₁ Y₂ z) : ∀ j : BridgeIndex r,z (Sum.inr j)=P := by
  intro j
  let base := bridgeTable a b r P 0
  have HF : marginal (Sigma.fst∘bridgeFirst a b r) z j.1=
      marginal (Sigma.fst∘bridgeFirst a b r) base j.1 := by
    rw [marginal_pushforward,marginal_pushforward]
    simp_rw [h.1]
    rfl
  have HS : marginal (Sigma.fst∘bridgeSecond a b r) z j.1=
      marginal (Sigma.fst∘bridgeSecond a b r) base j.1 := by
    rw [marginal_pushforward,marginal_pushforward]
    simp_rw [h.2.1]
    rfl
  rw [bridge_cycle_difference a b r z j,bridge_cycle_difference a b r base j,HF] at HS
  exact add_left_cancel HS

/-- Literal raw bridge-cactus target decomposes exactly into the cycle
target and forced bridge values, both directions and even for signed data. -/
theorem bridge_target_iff (a b : J→ℕ) (r : J) (P Y₁ Y₂ : ℤ) (z : BridgeCells a b r→ℤ) :
    bridgeTarget a b r P Y₁ Y₂ z ↔
    ternaryTarget a b P Y₁ Y₂ (z∘Sum.inl) ∧ (∀ j : BridgeIndex r,z (Sum.inr j)=P) := by
  constructor
  · intro h
    have hbridge := bridge_forced a b r P Y₁ Y₂ z h
    have he : z∘Sum.inr=(fun _ : BridgeIndex r=>P) := funext hbridge
    have hbase := ternary_target_table a b P 0
    refine ⟨⟨?_,?_,?_,?_⟩,hbridge⟩
    · intro v
      have H := h.1 v
      change marginal (Sum.elim (ternaryFirst a b) (fun _ : BridgeIndex r=>⟨r,(0,0)⟩)) z v=
        marginal (Sum.elim (ternaryFirst a b) (fun _ : BridgeIndex r=>⟨r,(0,0)⟩)) (bridgeTable a b r P 0) v at H
      rw [marginal_sum_carrier,marginal_sum_carrier,he] at H
      change marginal (ternaryFirst a b) (z∘Sum.inl) v+_=
        marginal (ternaryFirst a b) (ternaryTable a b P 0) v+_ at H
      rw [hbase.1] at H
      exact add_right_cancel H
    · intro v
      have H := h.2.1 v
      change marginal (Sum.elim (ternarySecond a b) (fun j : BridgeIndex r=>⟨j.1,(0,0)⟩)) z v=
        marginal (Sum.elim (ternarySecond a b) (fun j : BridgeIndex r=>⟨j.1,(0,0)⟩)) (bridgeTable a b r P 0) v at H
      rw [marginal_sum_carrier,marginal_sum_carrier,he] at H
      change marginal (ternarySecond a b) (z∘Sum.inl) v+_=
        marginal (ternarySecond a b) (ternaryTable a b P 0) v+_ at H
      rw [hbase.2.1] at H
      exact add_right_cancel H
    · have H := h.2.2.1
      change marginal (Sum.elim (ternaryThird a b) (fun _ : BridgeIndex r=>0)) z 1=_ at H
      rw [marginal_sum_carrier] at H
      simpa [marginal] using H
    · have H := h.2.2.2
      change marginal (Sum.elim (ternaryThird a b) (fun _ : BridgeIndex r=>0)) z 2=_ at H
      rw [marginal_sum_carrier] at H
      simpa [marginal] using H
  · rintro ⟨h,hbridge⟩
    have he : z∘Sum.inr=(fun _ : BridgeIndex r=>P) := funext hbridge
    have hbase := ternary_target_table a b P 0
    refine ⟨?_,?_,?_,?_⟩
    · intro v
      change marginal (Sum.elim (ternaryFirst a b) (fun _ : BridgeIndex r=>⟨r,(0,0)⟩)) z v=
        marginal (Sum.elim (ternaryFirst a b) (fun _ : BridgeIndex r=>⟨r,(0,0)⟩)) (bridgeTable a b r P 0) v
      rw [marginal_sum_carrier,marginal_sum_carrier,he]
      change marginal (ternaryFirst a b) (z∘Sum.inl) v+_=
        marginal (ternaryFirst a b) (ternaryTable a b P 0) v+_
      rw [h.1,hbase.1]
      rfl
    · intro v
      change marginal (Sum.elim (ternarySecond a b) (fun j : BridgeIndex r=>⟨j.1,(0,0)⟩)) z v=
        marginal (Sum.elim (ternarySecond a b) (fun j : BridgeIndex r=>⟨j.1,(0,0)⟩)) (bridgeTable a b r P 0) v
      rw [marginal_sum_carrier,marginal_sum_carrier,he]
      change marginal (ternarySecond a b) (z∘Sum.inl) v+_=
        marginal (ternarySecond a b) (ternaryTable a b P 0) v+_
      rw [h.2.1,hbase.2.1]
      rfl
    · change marginal (Sum.elim (ternaryThird a b) (fun _ : BridgeIndex r=>0)) z 1=_
      rw [marginal_sum_carrier]
      simpa [marginal] using h.2.2.1
    · change marginal (Sum.elim (ternaryThird a b) (fun _ : BridgeIndex r=>0)) z 2=_
      rw [marginal_sum_carrier]
      simpa [marginal] using h.2.2.2

/-- General exact raw bridge-cactus fibre with two nonnegative coin rows,
including bridge counts and all literal first-two categorical owners. -/
theorem bridge_actual_box_iff (a b : J→ℕ) (r : J) (P Y₁ Y₂ : ℤ) (hP : 0≤P) :
    (∃ z,bridgeTarget a b r P Y₁ Y₂ z ∧ ∀ p,0≤z p) ↔
    ∃ t : J→ℤ,(∀ j,0≤t j ∧ t j≤P) ∧ (∑ j,(a j:ℤ)*t j)=Y₁ ∧ (∑ j,(b j:ℤ)*t j)=Y₂ := by
  constructor
  · rintro ⟨z,h,hz⟩
    apply (ternary_actual_box_iff a b P Y₁ Y₂).mp
    exact ⟨z∘Sum.inl,((bridge_target_iff a b r P Y₁ Y₂ z).mp h).1,fun p=>hz (Sum.inl p)⟩
  · intro h
    obtain ⟨x,hx,hx0⟩ := (ternary_actual_box_iff a b P Y₁ Y₂).mpr h
    let z : BridgeCells a b r→ℤ := Sum.elim x (fun _=>P)
    refine ⟨z,(bridge_target_iff a b r P Y₁ Y₂ z).mpr ⟨hx,fun _=>rfl⟩,?_⟩
    intro i; cases i with
    | inl p=>exact hx0 p
    | inr _=>exact hP

/-- At scale zero the bridge rows force zero and the cycle table is
exactly the signed repetition of the two-row coin kernel parameters. -/
theorem bridge_zero_fibre (a b : J→ℕ) (r : J) (z : BridgeCells a b r→ℤ) :
    bridgeTarget a b r 0 0 0 z ↔
    ∃ w : J→ℤ,(∑ j,(a j:ℤ)*w j)=0 ∧ (∑ j,(b j:ℤ)*w j)=0 ∧
      ∀ p,z p=Sum.elim (fun q : TernaryCells a b=>(if q.2.2.2 then 1 else -1)*w q.1)
        (fun _ : BridgeIndex r=>0) p := by
  constructor
  · intro h
    obtain ⟨hx,hbridge⟩ := (bridge_target_iff a b r 0 0 0 z).mp h
    let w : J→ℤ := fun j=>z (Sum.inl ⟨j,(0,0,true)⟩)
    have H : z∘Sum.inl=ternaryTable a b 0 w := ternary_target_repr a b 0 0 0 _ hx
    have H₁ := hx.2.2.1
    have H₂ := hx.2.2.2
    rw [H,ternary_third_one] at H₁
    rw [H,ternary_third_two] at H₂
    refine ⟨w,by simpa using H₁,by simpa using H₂,?_⟩
    intro p
    cases p with
    | inl q=>
      have HH := congrFun H q
      change z (Sum.inl q)=_ at HH
      rw [HH]
      rcases q with ⟨j,i,k,b⟩
      cases b <;> simp [ternaryTable,localTable]
    | inr j=>exact hbridge j
  · rintro ⟨w,h₁,h₂,hw⟩
    have H : z∘Sum.inl=ternaryTable a b 0 w := by
      funext q
      change z (Sum.inl q)=_
      rw [hw]
      rcases q with ⟨j,i,k,b⟩
      cases b <;> simp [ternaryTable,localTable]
    have hbase := ternary_target_table a b 0 w
    rw [h₁,h₂,← H] at hbase
    exact (bridge_target_iff a b r 0 0 0 z).mpr ⟨hbase,fun j=>hw (Sum.inr j)⟩


/-- Two cells share a literal first or second vertex, excluding the third
owner completely. -/
def bridgeTwoLink (a b : J→ℕ) (r : J) (p q : BridgeCells a b r) : Prop :=
  bridgeFirst a b r p=bridgeFirst a b r q ∨ bridgeSecond a b r p=bridgeSecond a b r q

theorem bridgeTwoLink_symm (a b : J→ℕ) (r : J) {p q : BridgeCells a b r} (h : bridgeTwoLink a b r p q) :
    bridgeTwoLink a b r q p := h.elim (fun h=>Or.inl h.symm) (fun h=>Or.inr h.symm)

theorem bridgeTwoPath_reverse (a b : J→ℕ) (r : J) {p q : BridgeCells a b r}
    (h : Relation.ReflTransGen (bridgeTwoLink a b r) p q) :
    Relation.ReflTransGen (bridgeTwoLink a b r) q p := by
  induction h with
  | refl=>exact Relation.ReflTransGen.refl
  | tail _ h ih=>exact (Relation.ReflTransGen.single (bridgeTwoLink_symm a b r h)).trans ih

theorem bridge_local_anchor_path (a b : J→ℕ) (r j : J) (p : LocalCell (a j+b j+2)) :
    Relation.ReflTransGen (bridgeTwoLink a b r) (Sum.inl ⟨j,(0,0,true)⟩) (Sum.inl ⟨j,p⟩) :=
  Relation.ReflTransGen.lift Sum.inl (fun _ _ h=>h) _ _ (ternary_two_cycle_anchor_path a b j p)

/-- Full first-two bipartite owner graph is connected through the actual
star-tree bridge edges. The third category is never used. -/
theorem bridge_first_two_connected (a b : J→ℕ) (r : J) (p q : BridgeCells a b r) :
    Relation.ReflTransGen (bridgeTwoLink a b r) p q := by
  classical
  let root : BridgeCells a b r := Sum.inl ⟨r,(0,0,true)⟩
  have path_from_root (v : BridgeCells a b r) :
      Relation.ReflTransGen (bridgeTwoLink a b r) root v := by
    cases v with
    | inr j=>exact Relation.ReflTransGen.single (Or.inl rfl)
    | inl q=>
      rcases q with ⟨j,p⟩
      by_cases hj : j=r
      · subst j
        exact bridge_local_anchor_path a b r r p
      · let e : BridgeIndex r := ⟨j,hj⟩
        have h₁ : bridgeTwoLink a b r root (Sum.inr e) := Or.inl rfl
        have h₂ : bridgeTwoLink a b r (Sum.inr e) (Sum.inl ⟨j,(0,0,true)⟩) := Or.inr rfl
        exact ((Relation.ReflTransGen.single h₁).tail h₂).trans (bridge_local_anchor_path a b r j p)
  exact (bridgeTwoPath_reverse a b r (path_from_root p)).trans (path_from_root q)

/-- Exactly the designated star edge crosses into a nonroot cycle from
another first-owner component. There are no outward crossing edges. -/
theorem bridge_cut_characterization (a b : J→ℕ) (r : J) (j : BridgeIndex r) (p : BridgeCells a b r) :
    ((bridgeSecond a b r p).1=j.1 ∧ (bridgeFirst a b r p).1≠j.1) ↔ p=Sum.inr j := by
  cases p with
  | inl v=>simp [bridgeFirst,bridgeSecond,ternaryFirst,ternarySecond]
  | inr k=>simp [bridgeFirst,bridgeSecond,Ne.symm j.2,Subtype.ext_iff]

/-- Every edge with its first endpoint in a nonroot cycle also has its
second endpoint in that cycle; the only boundary edge is the incoming
bridge characterized above. -/
theorem bridge_no_outward_crossing (a b : J→ℕ) (r : J) (j : BridgeIndex r) (p : BridgeCells a b r)
    (h : (bridgeFirst a b r p).1=j.1) : (bridgeSecond a b r p).1=j.1 := by
  cases p with
  | inl v=>exact h
  | inr k=>exact (j.2 h.symm).elim


/-- The actual default-label margin includes the forced bridge counts in
addition to the literal cycle default margin. -/
theorem bridge_default_margin (a b : J→ℕ) (r : J) (P Y₁ Y₂ : ℤ)
    (z : BridgeCells a b r→ℤ) (h : bridgeTarget a b r P Y₁ Y₂ z) :
    marginal (bridgeThird a b r) z 0=
      (∑ j,((a j:ℤ)+b j+1)*P)-Y₁-Y₂+(Fintype.card (BridgeIndex r):ℤ)*P := by
  obtain ⟨hc,hb⟩ := (bridge_target_iff a b r P Y₁ Y₂ z).mp h
  change marginal (Sum.elim (ternaryThird a b) (fun _ : BridgeIndex r=>0)) z 0=_
  rw [marginal_sum_carrier,ternary_default_margin a b P Y₁ Y₂ _ hc]
  have H : z∘Sum.inr=(fun _ : BridgeIndex r=>P) := funext hb
  rw [H]
  simp [marginal]

/-- Every bounded actual cycle and bridge value is automatically at most
its prescribed scale as soon as the literal table is nonnegative. -/
theorem bridge_nonnegative_cap (a b : J→ℕ) (r : J) (P Y₁ Y₂ : ℤ)
    (z : BridgeCells a b r→ℤ) (h : bridgeTarget a b r P Y₁ Y₂ z) (hz : ∀ p,0≤z p) :
    ∀ p,z p≤P := by
  obtain ⟨hc,hb⟩ := (bridge_target_iff a b r P Y₁ Y₂ z).mp h
  let t := fun j=>z (Sum.inl ⟨j,(0,0,true)⟩)
  have H : z∘Sum.inl=ternaryTable a b P t := ternary_target_repr a b P Y₁ Y₂ _ hc
  have ht (j : J) : 0≤t j ∧ t j≤P := by
    refine ⟨hz _,?_⟩
    have HH := hz (Sum.inl ⟨j,(0,0,false)⟩)
    change 0≤(z∘Sum.inl) ⟨j,(0,0,false)⟩ at HH
    rw [H] at HH
    simpa [ternaryTable,localTable] using HH
  intro p
  cases p with
  | inr j=>exact (hb j).le
  | inl q=>
    change (z∘Sum.inl) q≤P
    rw [H]
    rcases q with ⟨j,i,k,v⟩
    cases v
    · exact sub_le_self _ (ht j).1
    · exact (ht j).2

/-- The literal star-tree baseline scales exactly at all integer scales. -/
theorem bridge_baseline_scale (a b : J→ℕ) (r : J) (m : ℤ) :
    bridgeTable a b r m 0=m • bridgeTable a b r 1 0 := by
  funext p
  cases p with
  | inr j=>simp [bridgeTable]
  | inl q=>rcases q with ⟨j,i,k,v⟩; cases v <;> simp [bridgeTable,ternaryTable,localTable]


/-- Literal sharp bridge-cactus target reduces to the exact two-row coin box. -/
theorem bridge_boundary_actual_iff (Δ t : ℕ) (m : ℤ) (hm : 0≤m) :
    (∃ z,bridgeTarget (boundaryACol Δ t) boundaryBCol (0:Fin 5) m m 0 z ∧ ∀ p,0≤z p) ↔
    ∃ w : Fin 5→ℤ,(∀ j,0≤w j ∧ w j≤m) ∧ boundaryMatrix Δ t *ᵥ w=m • boundaryTarget := by
  rw [bridge_actual_box_iff _ _ _ _ _ _ hm,← ternary_actual_box_iff]
  exact ternary_boundary_actual_iff Δ t m

theorem bridge_boundary_signed_target (Δ t : ℕ) :
    ∃ z,bridgeTarget (boundaryACol Δ t) boundaryBCol (0:Fin 5) 1 1 0 z := by
  obtain ⟨x,hx⟩ := ternary_boundary_signed_target Δ t
  let z : BridgeCells (boundaryACol Δ t) boundaryBCol (0:Fin 5)→ℤ := Sum.elim x (fun _=>1)
  exact ⟨z,(bridge_target_iff _ _ _ _ _ _ z).mpr ⟨hx,fun _=>rfl⟩⟩

theorem bridge_boundary_owner_positive (Δ t : ℕ)
    (z : BridgeCells (boundaryACol Δ t) boundaryBCol (0:Fin 5)→ℤ)
    (h : bridgeTarget (boundaryACol Δ t) boundaryBCol (0:Fin 5) 1 1 0 z) :
    (∀ v,0<marginal (bridgeFirst _ _ _ ) z v) ∧
    (∀ v,0<marginal (bridgeSecond _ _ _) z v) ∧
    ∀ v,0<marginal (bridgeThird _ _ _) z v := by
  obtain ⟨hc,hb⟩ := (bridge_target_iff _ _ _ _ _ _ z).mp h
  have H := ternary_boundary_owner_positive Δ t (z∘Sum.inl) hc
  have hB : z∘Sum.inr=(fun _ : BridgeIndex (0:Fin 5)=>1) := funext hb
  have hnon (f : BridgeIndex (0:Fin 5)→TernaryVertices (boundaryACol Δ t) boundaryBCol) (v) :
      0≤marginal f (z∘Sum.inr) v := by
    rw [hB]; unfold marginal
    exact Finset.sum_nonneg (fun i _=>by split <;> norm_num)
  refine ⟨fun v=>?_,fun v=>?_,?_⟩
  · change 0<marginal (Sum.elim (ternaryFirst _ _) (fun _ : BridgeIndex (0:Fin 5)=>⟨0,(0,0)⟩)) z v
    rw [marginal_sum_carrier]
    exact add_pos_of_pos_of_nonneg (H.1 v) (hnon _ v)
  · change 0<marginal (Sum.elim (ternarySecond _ _) (fun j : BridgeIndex (0:Fin 5)=>⟨j.1,(0,0)⟩)) z v
    rw [marginal_sum_carrier]
    exact add_pos_of_pos_of_nonneg (H.2.1 v) (hnon _ v)
  · intro v
    change 0<marginal (Sum.elim (ternaryThird _ _) (fun _ : BridgeIndex (0:Fin 5)=>0)) z v
    rw [marginal_sum_carrier]
    apply add_pos_of_pos_of_nonneg (H.2.2 v)
    rw [hB]; unfold marginal
    exact Finset.sum_nonneg (fun i _=>by split <;> norm_num)

#print axioms bridge_boundary_actual_iff
#print axioms bridge_boundary_signed_target
#print axioms bridge_boundary_owner_positive

#print axioms bridge_default_margin
#print axioms bridge_nonnegative_cap
#print axioms bridge_baseline_scale
#print axioms bridge_first_two_connected
#print axioms bridge_cut_characterization
#print axioms bridge_no_outward_crossing
#print axioms marginal_pushforward
#print axioms marginal_sum_carrier
#print axioms bridge_cycle_difference
#print axioms bridge_forced
#print axioms bridge_target_iff
#print axioms bridge_actual_box_iff
#print axioms bridge_zero_fibre
end D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalTernaryBridgeCactus
