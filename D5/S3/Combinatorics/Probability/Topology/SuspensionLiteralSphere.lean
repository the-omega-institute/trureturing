/- GID: D5/S3/Combinatorics/Probability/Topology/SuspensionLiteralSphere
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/Topology/SuspensionLiteralSphere
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Explicit finite cyclic suspension simplicial flags have exact complete ambient two-way incidence, primitive alternating connected flag fibres, forced zero masks and bounded integral marginal targets in {0,3,5}. -/
import D5.S3.Combinatorics.Probability.Topology.FacetDualIntegral
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic

open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.Topology.SuspensionLiteralSphere
set_option autoImplicit false
noncomputable section

variable {R : Type*}

abbrev Vertex (R : Type*) := Bool ⊕ R
abbrev Edge (R : Type*) := R ⊕ (Bool × R)
abbrev Face (R : Type*) := Bool × R
abbrev Flag (R : Type*) := Face R × (Fin 3 × Bool)
abbrev Cell (R : Type*) := Vertex R × (Edge R × Face R)
abbrev PairRow (R : Type*) := (Vertex R × Edge R) ⊕ ((Vertex R × Face R) ⊕ (Edge R × Face R))

/-- The two apexes and the cyclic equator. Face (b,i) uses vertices apex b,i,next i. -/
def edgeAt (next : Equiv.Perm R) (f : Face R) (j : Fin 3) : Edge R :=
  if j=0 then Sum.inr f else if j=1 then Sum.inl f.2 else Sum.inr (f.1,next f.2)

def endpoint (next : Equiv.Perm R) (e : Edge R) (b : Bool) : Vertex R :=
  match e with
  | Sum.inl i => Sum.inr (if b then next i else i)
  | Sum.inr f => if b then Sum.inr f.2 else Sum.inl f.1

def flagVertex (next : Equiv.Perm R) (h : Flag R) : Vertex R :=
  endpoint next (edgeAt next h.1 h.2.1) (if h.2.1=2 then !h.2.2 else h.2.2)

def flagCell (next : Equiv.Perm R) (h : Flag R) : Cell R :=
  (flagVertex next h,edgeAt next h.1 h.2.1,h.1)

def veKey (next : Equiv.Perm R) (h : Flag R) : Vertex R × Edge R :=
  (flagVertex next h,edgeAt next h.1 h.2.1)
def vfKey (next : Equiv.Perm R) (h : Flag R) : Vertex R × Face R :=
  (flagVertex next h,h.1)
def efKey (next : Equiv.Perm R) (h : Flag R) : Edge R × Face R :=
  (edgeAt next h.1 h.2.1,h.1)

def flagSign (h : Flag R) : ℤ := if h.1.1=h.2.2 then 1 else -1
def flipEF (h : Flag R) : Flag R := (h.1,h.2.1,!h.2.2)
def flipVF (h : Flag R) : Flag R :=
  (h.1,if h.2.2 then (if h.2.1=0 then 1 else if h.2.1=1 then 2 else 0)
    else (if h.2.1=0 then 2 else if h.2.1=1 then 0 else 1),!h.2.2)
def flipVE (next : Equiv.Perm R) (h : Flag R) : Flag R :=
  if h.2.1=0 then ((h.1.1,next.symm h.1.2),2,!h.2.2)
  else if h.2.1=1 then ((!h.1.1,h.1.2),1,h.2.2)
  else ((h.1.1,next h.1.2),0,!h.2.2)

theorem edgeAt_injective (next : Equiv.Perm R) (hn : ∀ i, next i≠i)
    (f : Face R) : Function.Injective (edgeAt next f) := by
  intro j k h
  rcases f with ⟨s,i⟩
  have hns : i≠next i := Ne.symm (hn i)
  fin_cases j <;> fin_cases k <;> simp [edgeAt, hns, eq_comm] at h ⊢

theorem endpoint_injective (next : Equiv.Perm R) (hn : ∀ i, next i≠i)
    (e : Edge R) : Function.Injective (endpoint next e) := by
  intro b c h
  have hns : ∀ i, i≠next i := fun i => Ne.symm (hn i)
  cases e <;> cases b <;> cases c <;> simp [endpoint,hns,eq_comm] at h ⊢

theorem ef_key_iff (next : Equiv.Perm R) (hn : ∀ i, next i≠i) (h g : Flag R) :
    efKey next g=efKey next h ↔ g=h ∨ g=flipEF h := by
  rcases h with ⟨f,j,b⟩
  rcases g with ⟨k,l,c⟩
  constructor
  · intro he
    have hf : k=f := congrArg Prod.snd he
    subst k
    have hj : l=j := edgeAt_injective next hn f (congrArg Prod.fst he)
    subst l
    cases b <;> cases c <;> simp [flipEF]
  · rintro (he | he)
    · rw [he]
    · rw [he]
      rfl

theorem vf_key_iff (next : Equiv.Perm R) (hn : ∀ i, next i≠i) (h g : Flag R) :
    vfKey next g=vfKey next h ↔ g=h ∨ g=flipVF h := by
  rcases h with ⟨f,j,b⟩
  rcases g with ⟨k,l,c⟩
  constructor
  · intro he
    have hf : k=f := congrArg Prod.snd he
    subst k
    rcases f with ⟨s,i⟩
    have hns : i≠next i := Ne.symm (hn i)
    fin_cases j <;> fin_cases l <;> cases b <;> cases c <;>
      simp [vfKey,flagVertex,edgeAt,endpoint,flipVF,hns,eq_comm] at he ⊢
  · rintro (he | he)
    · rw [he]
    · rw [he]
      rcases f with ⟨s,i⟩
      fin_cases j <;> cases b <;> simp [vfKey,flagVertex,edgeAt,endpoint,flipVF]

set_option linter.unusedSimpArgs false in
theorem ve_key_iff (next : Equiv.Perm R) (hn : ∀ i, next i≠i) (h g : Flag R) :
    veKey next g=veKey next h ↔ g=h ∨ g=flipVE next h := by
  rcases h with ⟨⟨s,i⟩,j,b⟩
  rcases g with ⟨⟨t,k⟩,l,c⟩
  constructor
  · intro he
    have hns : ∀ i, i≠next i := fun i => Ne.symm (hn i)
    fin_cases j <;> fin_cases l <;> cases b <;> cases c <;>
      cases s <;> cases t <;>
      simp [veKey,flagVertex,edgeAt,endpoint,flipVE,hns,eq_comm,Equiv.eq_symm_apply] at he ⊢ <;>
      aesop
  · rintro (he | he)
    · rw [he]
    · rw [he]
      fin_cases j <;> cases b <;> cases s <;>
        simp [veKey,flagVertex,edgeAt,endpoint,flipVE]

theorem flipEF_ne (h : Flag R) : flipEF h ≠ h := by
  rcases h with ⟨f,j,b⟩
  cases b <;> simp [flipEF]

theorem flipVF_ne (h : Flag R) : flipVF h ≠ h := by
  rcases h with ⟨f,j,b⟩
  cases b <;> simp [flipVF]

theorem flipVE_ne (next : Equiv.Perm R) (h : Flag R) : flipVE next h ≠ h := by
  rcases h with ⟨⟨s,i⟩,j,b⟩
  fin_cases j <;> cases s <;> cases b <;> simp [flipVE]

theorem sign_cases (h : Flag R) : flagSign h=1 ∨ flagSign h= -1 := by
  unfold flagSign
  split <;> simp

theorem sign_flipEF (h : Flag R) : flagSign (flipEF h) = -flagSign h := by
  rcases h with ⟨⟨s,i⟩,j,b⟩
  cases s <;> cases b <;> simp [flagSign,flipEF]

theorem sign_flipVF (h : Flag R) : flagSign (flipVF h) = -flagSign h := by
  rcases h with ⟨⟨s,i⟩,j,b⟩
  cases s <;> cases b <;> simp [flagSign,flipVF]

theorem sign_flipVE (next : Equiv.Perm R) (h : Flag R) : flagSign (flipVE next h) = -flagSign h := by
  rcases h with ⟨⟨s,i⟩,j,b⟩
  fin_cases j <;> cases s <;> cases b <;> simp [flagSign,flipVE]

theorem flipEF_vertex_ne (next : Equiv.Perm R) (hn : ∀ i, next i≠i) (h : Flag R) :
    flagVertex next (flipEF h) ≠ flagVertex next h := by
  rcases h with ⟨f,j,b⟩
  intro he
  change endpoint next (edgeAt next f j) (if j=2 then !(!b) else !b) =
    endpoint next (edgeAt next f j) (if j=2 then !b else b) at he
  have hh := endpoint_injective next hn _ he
  by_cases hj : j=2 <;> cases b <;> simp [hj] at hh

theorem flagCell_injective (next : Equiv.Perm R) (hn : ∀ i, next i≠i) :
    Function.Injective (flagCell next) := by
  intro g h he
  have hf : efKey next g=efKey next h := congrArg Prod.snd he
  rcases (ef_key_iff next hn h g).mp hf with heq | heq
  · exact heq
  · have hv : flagVertex next g=flagVertex next h := congrArg Prod.fst he
    rw [heq] at hv
    exact (flipEF_vertex_ne next hn h hv).elim

def incident (next : Equiv.Perm R) (r : PairRow R) (h : Flag R) : Prop :=
  match r with
  | Sum.inl q => veKey next h=q
  | Sum.inr (Sum.inl q) => vfKey next h=q
  | Sum.inr (Sum.inr q) => efKey next h=q

def incidentCell (r : PairRow R) (c : Cell R) : Prop :=
  match r with
  | Sum.inl q => (c.1,c.2.1)=q
  | Sum.inr (Sum.inl q) => (c.1,c.2.2)=q
  | Sum.inr (Sum.inr q) => c.2=q

theorem incident_cell_iff (next : Equiv.Perm R) (r : PairRow R) (h : Flag R) :
    incidentCell r (flagCell next h) ↔ incident next r h := by
  rcases r with q | (q | q) <;> rfl

variable [Fintype R] [DecidableEq R]
open D5.S3.Combinatorics.Probability.Topology.FacetDualIntegral

def flagRows (next : Equiv.Perm R) (r : PairRow R) : Finset (Flag R) := by
  classical
  exact Finset.univ.filter fun h => incident next r h

omit [DecidableEq R] in
theorem row_mem (next : Equiv.Perm R) (r : PairRow R) (h : Flag R) :
    h∈flagRows next r ↔ incident next r h := by
  simp [flagRows]

theorem row_ve_pair (next : Equiv.Perm R) (hn : ∀ i, next i≠i) (h : Flag R) :
    flagRows next (Sum.inl (veKey next h))={h,flipVE next h} := by
  ext g
  simp [row_mem,incident,ve_key_iff next hn]

theorem row_vf_pair (next : Equiv.Perm R) (hn : ∀ i, next i≠i) (h : Flag R) :
    flagRows next (Sum.inr (Sum.inl (vfKey next h)))={h,flipVF h} := by
  ext g
  simp [row_mem,incident,vf_key_iff next hn]

theorem row_ef_pair (next : Equiv.Perm R) (hn : ∀ i, next i≠i) (h : Flag R) :
    flagRows next (Sum.inr (Sum.inr (efKey next h)))={h,flipEF h} := by
  ext g
  simp [row_mem,incident,ef_key_iff next hn]

theorem active_row_opposite (next : Equiv.Perm R) (hn : ∀ i, next i≠i)
    (r : PairRow R) (h : Flag R) (hh : h∈flagRows next r) :
    ∃ g, g≠h ∧ flagRows next r={h,g} ∧ flagSign g = -flagSign h := by
  rw [row_mem] at hh
  rcases r with q | (q | q)
  · change veKey next h=q at hh
    subst q
    exact ⟨flipVE next h,flipVE_ne next h,row_ve_pair next hn h,sign_flipVE next h⟩
  · change vfKey next h=q at hh
    subst q
    exact ⟨flipVF h,flipVF_ne h,row_vf_pair next hn h,sign_flipVF h⟩
  · change efKey next h=q at hh
    subst q
    exact ⟨flipEF h,flipEF_ne h,row_ef_pair next hn h,sign_flipEF h⟩

theorem flag_alternating (next : Equiv.Perm R) (hn : ∀ i, next i≠i) :
    Alternating (flagRows next) flagSign := by
  refine ⟨sign_cases,?_⟩
  intro h g he
  obtain ⟨hne,r,hr⟩ := he
  have hm : h∈flagRows next r := by simp [hr]
  obtain ⟨k,hkh,hrow,hs⟩ := active_row_opposite next hn r h hm
  have hg : g∈({h,k}:Finset (Flag R)) := by rw [← hrow,hr]; simp
  have heq : g=k := (Finset.mem_insert.mp hg).resolve_left (Ne.symm hne) |> Finset.mem_singleton.mp
  rw [heq,hs]

theorem dual_ve (next : Equiv.Perm R) (hn : ∀ i, next i≠i) (h : Flag R) :
    Dual (flagRows next) h (flipVE next h) :=
  ⟨Ne.symm (flipVE_ne next h), Sum.inl (veKey next h), row_ve_pair next hn h⟩

theorem dual_vf (next : Equiv.Perm R) (hn : ∀ i, next i≠i) (h : Flag R) :
    Dual (flagRows next) h (flipVF h) :=
  ⟨Ne.symm (flipVF_ne h), Sum.inr (Sum.inl (vfKey next h)), row_vf_pair next hn h⟩

theorem dual_ef (next : Equiv.Perm R) (hn : ∀ i, next i≠i) (h : Flag R) :
    Dual (flagRows next) h (flipEF h) :=
  ⟨Ne.symm (flipEF_ne h), Sum.inr (Sum.inr (efKey next h)), row_ef_pair next hn h⟩

def Reach (next : Equiv.Perm R) (h g : Flag R) : Prop :=
  ∃ n, Walk (flagRows next) h g n

theorem reach_refl (next : Equiv.Perm R) (h : Flag R) : Reach next h h :=
  ⟨0,Walk.nil h⟩

theorem reach_dual (next : Equiv.Perm R) {h g : Flag R}
    (he : Dual (flagRows next) h g) : Reach next h g :=
  ⟨1,Walk.snoc (Walk.nil h) he⟩

theorem reach_trans (next : Equiv.Perm R) {h g k : Flag R}
    (h1 : Reach next h g) (h2 : Reach next g k) : Reach next h k := by
  obtain ⟨n,p⟩ := h1
  obtain ⟨m,q⟩ := h2
  exact ⟨n+m,walk_append _ p q⟩

theorem reach_symm (next : Equiv.Perm R) {h g : Flag R} (he : Reach next h g) :
    Reach next g h := by
  obtain ⟨n,p⟩ := he
  exact ⟨n,walk_reverse _ p⟩

theorem face_reachable (next : Equiv.Perm R) (hn : ∀ i, next i≠i)
    (f : Face R) (j : Fin 3) (b : Bool) :
    Reach next (f,0,false) (f,j,b) := by
  have h0 := reach_dual next (dual_ef next hn (f,0,false))
  have h1 := reach_trans next h0 (reach_dual next (dual_vf next hn (f,0,true)))
  have h2 := reach_trans next h1 (reach_dual next (dual_ef next hn (f,1,false)))
  have h3 := reach_trans next h2 (reach_dual next (dual_vf next hn (f,1,true)))
  have h4 := reach_trans next h3 (reach_dual next (dual_ef next hn (f,2,false)))
  fin_cases j <;> cases b
  · exact reach_refl next _
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem suspension_next_reachable (next : Equiv.Perm R) (hn : ∀ i, next i≠i)
    (b : Bool) (i : R) :
    Reach next ((b,i),0,false) ((b,next i),0,false) := by
  have h1 := face_reachable next hn (b,i) 2 true
  have h2 := reach_dual next (dual_ve next hn ((b,i),2,true))
  exact reach_trans next h1 h2

theorem suspension_apex_reachable (next : Equiv.Perm R) (hn : ∀ i, next i≠i)
    (b : Bool) (i : R) :
    Reach next ((b,i),0,false) ((!b,i),0,false) := by
  have h1 := face_reachable next hn (b,i) 1 false
  have h2 := reach_dual next (dual_ve next hn ((b,i),1,false))
  exact reach_trans next (reach_trans next h1 h2)
    (reach_symm next (face_reachable next hn (!b,i) 1 false))

theorem suspension_cycle_reachable (next : Equiv.Perm R) (hn : ∀ i, next i≠i)
    (b : Bool) (i : R) (k : ℕ) :
    Reach next ((b,i),0,false) ((b,(next^[k]) i),0,false) := by
  induction k with
  | zero => exact reach_refl next _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact reach_trans next ih (suspension_next_reachable next hn b _)

theorem suspension_connected (next : Equiv.Perm R) (hn : ∀ i, next i≠i)
    (i0 : R) (hc : ∀ i, ∃ k, (next^[k]) i0=i) (h : Flag R) :
    Reach next ((false,i0),0,false) h := by
  rcases h with ⟨⟨b,i⟩,j,c⟩
  obtain ⟨k,hk⟩ := hc i
  have h0 := suspension_cycle_reachable next hn false i0 k
  rw [hk] at h0
  cases b
  · exact reach_trans next h0 (face_reachable next hn (false,i) j c)
  · exact reach_trans next (reach_trans next h0 (suspension_apex_reachable next hn false i))
      (face_reachable next hn (true,i) j c)

theorem fin_cycle_fixedpoint_free (n : ℕ) (i : Fin (n+3)) : finRotate (n+3) i ≠ i := by
  intro h
  have hh := congrArg Fin.val h
  rw [coe_finRotate] at hh
  split at hh <;> simp_all

theorem fin_cycle_iterate_zero (n k : ℕ) (hk : k<n+3) :
    ((finRotate (n+3))^[k]) (0:Fin (n+3)) = ⟨k,hk⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih (by omega)]
    exact finRotate_of_lt (by omega : k<n+2)

theorem finite_suspension_connected (n : ℕ) (h : Flag (Fin (n+3))) :
    Reach (finRotate (n+3)) ((false,0),0,false) h := by
  apply suspension_connected _ (fin_cycle_fixedpoint_free n) 0 _ h
  intro i
  exact ⟨i.val,fin_cycle_iterate_zero n i.val i.isLt⟩

omit [Fintype R] [DecidableEq R] in
theorem same_edge_vertices (next : Equiv.Perm R) (g h : Flag R)
    (he : edgeAt next g.1 g.2.1=edgeAt next h.1 h.2.1) :
    flagVertex next g=flagVertex next h ∨ flagVertex next g=flagVertex next (flipEF h) := by
  rcases g with ⟨f,j,b⟩
  rcases h with ⟨k,l,c⟩
  change edgeAt next f j=edgeAt next k l at he
  unfold flagVertex flipEF
  rw [he]
  by_cases hj : j=2 <;> by_cases hl : l=2 <;> cases b <;> cases c <;> simp [hj,hl]

omit [Fintype R] [DecidableEq R] in
theorem complete_pair_flag (next : Equiv.Perm R) (c : Cell R) :
    (∃ g : Flag R, incidentCell (Sum.inl (c.1,c.2.1)) (flagCell next g)) ∧
    (∃ h : Flag R, incidentCell (Sum.inr (Sum.inr c.2)) (flagCell next h)) ↔
    ∃ h : Flag R, flagCell next h=c := by
  constructor
  · rintro ⟨⟨g,hg⟩,⟨h,hh⟩⟩
    change veKey next g=(c.1,c.2.1) at hg
    change efKey next h=c.2 at hh
    have he : edgeAt next g.1 g.2.1=edgeAt next h.1 h.2.1 := by
      exact (congrArg Prod.snd hg).trans (congrArg Prod.fst hh).symm
    have hv : flagVertex next g=c.1 := congrArg Prod.fst hg
    rcases same_edge_vertices next g h he with hv' | hv'
    · refine ⟨h,?_⟩
      exact Prod.ext (hv'.symm.trans hv) hh
    · refine ⟨flipEF h,?_⟩
      exact Prod.ext (hv'.symm.trans hv) hh
  · rintro ⟨h,hh⟩
    exact ⟨⟨h,by simp [hh,incidentCell]⟩,⟨h,by simp [hh,incidentCell]⟩⟩

def baseline (special : Flag R) (h : Flag R) : ℤ :=
  if flagSign h=1 then 1 else if h=special then 4 else 2

def target (next : Equiv.Perm R) (special : Flag R) (r : PairRow R) : ℤ :=
  ∑ h∈flagRows next r, baseline special h

omit [Fintype R] in
theorem baseline_positive (special h : Flag R) : 0<baseline special h := by
  unfold baseline
  split <;> (try split) <;> decide

omit [Fintype R] in
theorem pair_target_values (special h g : Flag R) (hs : flagSign special= -1)
    (_hg : g≠h) (hop : flagSign g = -flagSign h) :
    baseline special h+baseline special g =
      if h=special ∨ g=special then 5 else 3 := by
  rcases sign_cases h with hpos | hneg
  · have hgneg : flagSign g= -1 := by simpa [hpos] using hop
    have hne : h≠special := by intro he; rw [he,hs] at hpos; omega
    by_cases he : g=special <;> simp [baseline,hpos,hgneg,hne,he,hs]
  · have hgpos : flagSign g=1 := by simpa [hneg] using hop
    have hne : g≠special := by intro he; rw [he,hs] at hgpos; omega
    by_cases he : h=special <;> simp [baseline,hneg,hgpos,hne,he,hs]

theorem target_alphabet (next : Equiv.Perm R) (hn : ∀ i, next i≠i)
    (special : Flag R) (hs : flagSign special= -1) (r : PairRow R) :
    target next special r=0 ∨ target next special r=3 ∨ target next special r=5 := by
  by_cases he : (flagRows next r).Nonempty
  · obtain ⟨h,hh⟩ := he
    obtain ⟨g,hg,hrow,hop⟩ := active_row_opposite next hn r h hh
    rw [target,hrow,Finset.sum_insert (by simp [Ne.symm hg]),Finset.sum_singleton,
      pair_target_values special h g hs hg hop]
    split <;> simp
  · left
    have hem : flagRows next r = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    simp [target,hem]

theorem target_empty_iff (next : Equiv.Perm R) (special : Flag R) (r : PairRow R) :
    target next special r=0 ↔ flagRows next r=∅ := by
  constructor
  · intro he
    by_contra hne
    obtain ⟨h,hh⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hp : 0<baseline special h := baseline_positive special h
    have hl := Finset.single_le_sum (f:=baseline special) (fun _ _ => (baseline_positive _ _).le) hh
    change baseline special h ≤ target next special r at hl
    omega
  · intro he
    simp [target,he]

theorem base_feasible (next : Equiv.Perm R) (special : Flag R) :
    Feasible (flagRows next) (target next special) (fun h => (baseline special h:ℝ)) := by
  intro r
  unfold Incidence target
  push_cast
  rfl

def ambientWeight (next : Equiv.Perm R) (x : Flag R → ℝ) (c : Cell R) : ℝ :=
  ∑ h : Flag R, if flagCell next h=c then x h else 0

def ambientMarginal (w : Cell R → ℝ) (r : PairRow R) : ℝ := by
  classical
  exact ∑ c : Cell R, if incidentCell r c then w c else 0

theorem ambient_weight_on_flag (next : Equiv.Perm R) (hn : ∀ i, next i≠i)
    (x : Flag R → ℝ) (h : Flag R) :
    ambientWeight next x (flagCell next h) = x h := by
  unfold ambientWeight
  simp [flagCell_injective next hn |>.eq_iff]

theorem ambient_weight_off_flag (next : Equiv.Perm R) (x : Flag R → ℝ) (c : Cell R)
    (hc : ¬ ∃ h, flagCell next h=c) : ambientWeight next x c=0 := by
  unfold ambientWeight
  apply Finset.sum_eq_zero
  intro h _
  exact ite_eq_right (fun he=>hc ⟨h,he⟩)

theorem ambient_weight_nonneg (next : Equiv.Perm R) (x : Flag R → ℝ)
    (hx : ∀ h, 0≤x h) (c : Cell R) : 0≤ambientWeight next x c := by
  unfold ambientWeight
  apply Finset.sum_nonneg
  intro h _
  split <;> simp [hx]

theorem ambient_marginal_transfer (next : Equiv.Perm R) (x : Flag R → ℝ) (r : PairRow R) :
    ambientMarginal (ambientWeight next x) r=Incidence (flagRows next) x r := by
  classical
  unfold ambientMarginal ambientWeight Incidence flagRows
  simp only [Finset.sum_filter]
  calc
    _ = ∑ c : Cell R, ∑ h : Flag R,
      if incidentCell r c then (if flagCell next h=c then x h else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro c _
        by_cases hh : incidentCell r c <;> simp [hh]
    _ = ∑ h : Flag R, ∑ c : Cell R,
      if incidentCell r c then (if flagCell next h=c then x h else 0) else 0 := Finset.sum_comm
    _ = ∑ h : Flag R, if incident next r h then x h else 0 := by
      apply Finset.sum_congr rfl
      intro h _
      rw [← incident_cell_iff next]
      rw [Finset.sum_eq_single (flagCell next h)]
      · simp
      · intro c _ hc
        simp [Ne.symm hc]
      · simp

omit [DecidableEq R] in
theorem weight_le_ambient_marginal (w : Cell R → ℝ) (hw : ∀ c, 0≤w c)
    (r : PairRow R) (c : Cell R) (hi : incidentCell r c) :
    w c≤ambientMarginal w r := by
  classical
  unfold ambientMarginal
  have h := Finset.single_le_sum (f:=fun c => if incidentCell r c then w c else 0)
    (fun a _ => by split <;> simp [hw]) (Finset.mem_univ c)
  simpa [hi] using h

theorem ambient_forced_flag_support (next : Equiv.Perm R) (special : Flag R)
    (w : Cell R → ℝ) (hw : ∀ c, 0≤w c)
    (hm : ∀ r, ambientMarginal w r=target next special r) (c : Cell R)
    (hc : ¬ ∃ h,flagCell next h=c) : w c=0 := by
  by_contra hne
  have hp : 0<w c := lt_of_le_of_ne (hw c) (Ne.symm hne)
  have hnon (r : PairRow R) (hi : incidentCell r c) : ∃ h : Flag R, incidentCell r (flagCell next h) := by
    have hl := weight_le_ambient_marginal w hw r c hi
    rw [hm r] at hl
    have he : flagRows next r ≠ ∅ := by
      intro hz
      have z := (target_empty_iff next special r).mpr hz
      rw [z] at hl
      norm_num at hl
      linarith
    obtain ⟨h,hh⟩ := Finset.nonempty_iff_ne_empty.mpr he
    exact ⟨h,(incident_cell_iff next r h).mpr ((row_mem next r h).mp hh)⟩
  apply hc
  apply (complete_pair_flag next c).mp
  exact ⟨hnon (Sum.inl (c.1,c.2.1)) (by rfl),hnon (Sum.inr (Sum.inr c.2)) (by rfl)⟩

theorem ambient_decode (next : Equiv.Perm R) (hn : ∀ i, next i≠i)
    (w : Cell R → ℝ) (h : ∀ c, (¬ ∃ f,flagCell next f=c) → w c=0) :
    ambientWeight next (fun f=>w (flagCell next f))=w := by
  funext c
  by_cases hc : ∃ f,flagCell next f=c
  · obtain ⟨f,rfl⟩ := hc
    exact ambient_weight_on_flag next hn _ _
  · rw [ambient_weight_off_flag next _ _ hc,h c hc]

theorem ambient_signed_fibre (next : Equiv.Perm R) (hn : ∀ i, next i≠i)
    (i0 : R) (hc : ∀ i, ∃ k, (next^[k]) i0=i)
    (special : Flag R) (w : Cell R → ℝ) (hw : ∀ c,0≤w c)
    (hm : ∀ r, ambientMarginal w r=target next special r) :
    ∃ t : ℝ, w=ambientWeight next (fun h=>(baseline special h:ℝ)+(flagSign h:ℝ)*t) := by
  let root : Flag R := ((false,i0),0,false)
  let x : Flag R → ℝ := fun h=>w (flagCell next h)
  have he : ambientWeight next x=w := ambient_decode next hn w
    (fun c h => ambient_forced_flag_support next special w hw hm c h)
  have hx : Feasible (flagRows next) (target next special) x := by
    intro r
    rw [← ambient_marginal_transfer,he]
    exact hm r
  let t := x root-(baseline special root:ℝ)
  refine ⟨t,?_⟩
  rw [← he]
  congr 1
  funext h
  obtain ⟨n,p⟩ := suspension_connected next hn i0 hc h
  have hd := signed_walk_difference (flagRows next) flagSign (flag_alternating next hn)
    (target next special) (fun h=>(baseline special h:ℝ)) x (base_feasible next special) hx p
      (by simp [flagSign])
  change x h=(baseline special h:ℝ)+(flagSign h:ℝ)*t
  dsimp [t,root]
  linarith

def edgeVertices (next : Equiv.Perm R) (e : Edge R) : Finset (Vertex R) :=
  {endpoint next e false,endpoint next e true}

def faceVertices (next : Equiv.Perm R) (f : Face R) : Finset (Vertex R) :=
  {Sum.inl f.1,Sum.inr f.2,Sum.inr (next f.2)}

omit [Fintype R] in
theorem edge_vertices_card (next : Equiv.Perm R) (hn : ∀ i,next i≠i) (e : Edge R) :
    (edgeVertices next e).card=2 := by
  have he : endpoint next e false≠endpoint next e true := by
    intro h
    exact Bool.false_ne_true (endpoint_injective next hn e h)
  simp [edgeVertices,he]

omit [Fintype R] in
theorem face_vertices_card (next : Equiv.Perm R) (hn : ∀ i,next i≠i) (f : Face R) :
    (faceVertices next f).card=3 := by
  rcases f with ⟨b,i⟩
  have hns : i≠next i := Ne.symm (hn i)
  simp [faceVertices,hns]

omit [Fintype R] in
theorem edge_vertices_injective (next : Equiv.Perm R) (hn : ∀ i,next i≠i)
    (hn2 : ∀ i,next (next i)≠i) : Function.Injective (edgeVertices next) := by
  intro e e' he
  cases e with
  | inl i =>
    cases e' with
    | inl j =>
      have hi : Sum.inr i∈edgeVertices next (Sum.inl j) := by rw [←he]; simp [edgeVertices,endpoint]
      have hnext : Sum.inr (next i)∈edgeVertices next (Sum.inl j) := by rw [←he]; simp [edgeVertices,endpoint]
      simp [edgeVertices,endpoint] at hi hnext
      rcases hi with rfl | hi
      · rfl
      · rw [hi] at hnext
        rcases hnext with hh | hh
        · exact (hn2 j hh).elim
        · exact (hn j hh).elim
    | inr f =>
      have hh : Sum.inl f.1∈edgeVertices next (Sum.inl i) := by rw [he]; simp [edgeVertices,endpoint]
      simp [edgeVertices,endpoint] at hh
  | inr f =>
    cases e' with
    | inl i =>
      have hh : Sum.inl f.1∈edgeVertices next (Sum.inl i) := by rw [←he]; simp [edgeVertices,endpoint]
      simp [edgeVertices,endpoint] at hh
    | inr g =>
      have h1 : Sum.inl f.1∈edgeVertices next (Sum.inr g) := by rw [←he]; simp [edgeVertices,endpoint]
      have h2 : Sum.inr f.2∈edgeVertices next (Sum.inr g) := by rw [←he]; simp [edgeVertices,endpoint]
      simp [edgeVertices,endpoint] at h1 h2
      exact congrArg Sum.inr (Prod.ext h1 h2)

omit [Fintype R] in
theorem face_vertices_injective (next : Equiv.Perm R) (hn : ∀ i,next i≠i)
    (hn2 : ∀ i,next (next i)≠i) : Function.Injective (faceVertices next) := by
  intro f g he
  have h1 : Sum.inl f.1∈faceVertices next g := by rw [←he]; simp [faceVertices]
  have h2 : Sum.inr f.2∈faceVertices next g := by rw [←he]; simp [faceVertices]
  have h3 : Sum.inr (next f.2)∈faceVertices next g := by rw [←he]; simp [faceVertices]
  simp [faceVertices] at h1 h2 h3
  apply Prod.ext h1
  rcases h2 with h | h
  · exact h
  · rw [h] at h3
    rcases h3 with h' | h'
    · exact (hn2 g.2 h').elim
    · exact (hn g.2 h').elim

omit [Fintype R] in
theorem edge_face_incidence (next : Equiv.Perm R) (hn : ∀ i,next i≠i)
    (hn2 : ∀ i,next (next i)≠i) (e : Edge R) (f : Face R) :
    edgeVertices next e ⊆ faceVertices next f ↔ ∃ j : Fin 3, edgeAt next f j=e := by
  rcases f with ⟨b,i⟩
  constructor
  · intro h
    cases e with
    | inl j =>
      have h1 := h (show Sum.inr j∈edgeVertices next (Sum.inl j) by simp [edgeVertices,endpoint])
      have h2 := h (show Sum.inr (next j)∈edgeVertices next (Sum.inl j) by simp [edgeVertices,endpoint])
      simp [faceVertices] at h1 h2
      rcases h1 with rfl | h1
      · exact ⟨1,by simp [edgeAt]⟩
      · rw [h1] at h2
        rcases h2 with h | h
        · exact (hn2 i h).elim
        · exact (hn i h).elim
    | inr g =>
      have h1 := h (show Sum.inl g.1∈edgeVertices next (Sum.inr g) by simp [edgeVertices,endpoint])
      have h2 := h (show Sum.inr g.2∈edgeVertices next (Sum.inr g) by simp [edgeVertices,endpoint])
      simp [faceVertices] at h1 h2
      rcases h2 with h2 | h2
      · have hg : g=(b,i) := Prod.ext h1 h2
        exact ⟨0,by simp [edgeAt,hg]⟩
      · have hg : g=(b,next i) := Prod.ext h1 h2
        exact ⟨2,by simp [edgeAt,hg]⟩
  · rintro ⟨j,rfl⟩
    fin_cases j <;> simp [edgeAt,edgeVertices,endpoint,faceVertices,Finset.insert_subset_iff]

omit [Fintype R] in
theorem flag_literal_simplicial (next : Equiv.Perm R) (hn : ∀ i,next i≠i)
    (hn2 : ∀ i,next (next i)≠i) (c : Cell R) :
    (∃ h,flagCell next h=c) ↔
      c.1∈edgeVertices next c.2.1 ∧ edgeVertices next c.2.1 ⊆ faceVertices next c.2.2 := by
  rcases c with ⟨v,e,f⟩
  constructor
  · rintro ⟨h,he⟩
    rw [←he]
    constructor
    · unfold flagCell flagVertex edgeVertices
      by_cases hj : h.2.1=2 <;> cases hb : h.2.2 <;> simp [hj]
    · exact (edge_face_incidence next hn hn2 _ _).mpr ⟨h.2.1,rfl⟩
  · rintro ⟨hv,he⟩
    obtain ⟨j,rfl⟩ := (edge_face_incidence next hn hn2 e f).mp he
    simp [edgeVertices] at hv
    rcases hv with rfl | rfl
    · refine ⟨(f,j,if j=2 then true else false),?_⟩
      by_cases hj : j=2 <;> simp [flagCell,flagVertex,hj]
    · refine ⟨(f,j,if j=2 then false else true),?_⟩
      by_cases hj : j=2 <;> simp [flagCell,flagVertex,hj]

theorem fin_cycle_no_two_cycle (n : ℕ) (i : Fin (n+3)) :
    finRotate (n+3) (finRotate (n+3) i)≠i := by
  intro he
  have h : i+1+1=i := by simpa only [finRotate_apply] using he
  have hh : i+((1:Fin (n+3))+1)=i+0 := by simpa [add_assoc] using h
  have h0 := congrArg Fin.val (add_left_cancel hh)
  simp [Fin.add_def, Nat.mod_eq_of_lt (by omega : 2<n+3)] at h0

theorem finite_suspension_is_literal_flags (n : ℕ) (c : Cell (Fin (n+3))) :
    (∃ h,flagCell (finRotate (n+3)) h=c) ↔
      c.1∈edgeVertices (finRotate (n+3)) c.2.1 ∧
      edgeVertices (finRotate (n+3)) c.2.1 ⊆ faceVertices (finRotate (n+3)) c.2.2 :=
  flag_literal_simplicial _ (fin_cycle_fixedpoint_free n) (fin_cycle_no_two_cycle n) c

end
end D5.S3.Combinatorics.Probability.Topology.SuspensionLiteralSphere
