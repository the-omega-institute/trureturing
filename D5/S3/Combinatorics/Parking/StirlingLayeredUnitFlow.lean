/- GID: D5/S3/Combinatorics/Parking/StirlingLayeredUnitFlow
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Parking/StirlingLayeredUnitFlow
   mirror-E: none(waiver:exact-finite-layer-flow)
   anchors: []
   utility: none
   digest: Integral unit flows on a finite observed layered graph are exactly path indicators. -/
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Parking.StirlingLayeredUnitFlow
open scoped BigOperators

variable {E V D : Type*} [DecidableEq E] [DecidableEq V]

/-- A finite edge set in layers 0 through T−1, with a source, target and observed
symbol for each edge. -/
structure LayeredGraph (E V D : Type*) where
  edges : Finset E
  layers : ℕ
  layer : E → ℕ
  src : E → V
  dst : E → V
  readout : E → D
  layer_bound : ∀ e∈edges,layer e<layers

/-- A path uses precisely one edge per layer, connects consecutive states,
and emits the prescribed readout. -/
def AcceptedPath (G : LayeredGraph E V D) (obs : ℕ → D)
    (f : Fin G.layers → E) : Prop :=
  (∀ t, f t∈G.edges ∧ G.layer (f t)=t.val ∧ G.readout (f t)=obs t.val) ∧
  ∀ t : Fin G.layers, ∀ h : t.val+1<G.layers,
    G.dst (f t)=G.src (f ⟨t.val+1,h⟩)

/-- A natural arc vector is its integral unit-flow with one total edge per layer,
observed-symbol compatibility and exact conservation at all interior states. -/
def UnitFlow (G : LayeredGraph E V D) (obs : ℕ → D) (x : E → ℕ) : Prop :=
  (∀ e, e∉G.edges → x e=0) ∧
  (∀ t : Fin G.layers, ∑ e ∈ G.edges.filter (fun e => G.layer e=t.val), x e=1) ∧
  (∀ t : Fin G.layers, ∀ h : t.val+1<G.layers, ∀ s : V,
    (∑ e ∈ G.edges.filter (fun e => G.layer e=t.val ∧ G.dst e=s), x e) =
     ∑ e ∈ G.edges.filter (fun e => G.layer e=t.val+1 ∧ G.src e=s), x e) ∧
  ∀ e∈G.edges, 0<x e → G.readout e=obs (G.layer e)

/-- The natural 0/1 indicator of a path. -/
noncomputable def pathIndicator (G : LayeredGraph E V D) (f : Fin G.layers → E) (e : E) : ℕ :=
  if e∈Finset.univ.image f then 1 else 0

private theorem sum_one_unique (s : Finset E) (x : E → ℕ) (h : ∑ e∈s,x e=1) :
    ∃ a∈s,x a=1 ∧ ∀ e∈s,e≠a → x e=0 := by
  obtain ⟨a,ha,hpos⟩ := Finset.sum_pos_iff.mp (by omega : 0<∑ e∈s,x e)
  have hle : x a≤∑ e∈s,x e := Finset.single_le_sum (fun i hi => Nat.zero_le _) ha
  have h1 : x a=1 := by omega
  refine ⟨a,ha,h1,?_⟩
  intro e he hne
  have hsum := Finset.sum_erase_add s x ha
  have hs0 : ∑ e∈s.erase a,x e=0 := by omega
  exact (Finset.sum_eq_zero_iff.mp hs0) e (Finset.mem_erase.mpr ⟨hne,he⟩)

private theorem layer_restricted_sum (G : LayeredGraph E V D)
    (x : E → ℕ) (t : ℕ) (a : E)
    (ha : a∈G.edges ∧ G.layer a=t) (h1 : x a=1)
    (hz : ∀ b∈G.edges, G.layer b=t → b≠a → x b=0)
    (p : E → Prop) [DecidablePred p] :
    (∑ e∈G.edges.filter (fun e => G.layer e=t ∧ p e),x e) =
      if p a then 1 else 0 := by
  by_cases hp : p a
  · rw [ite_eq_left hp]
    rw [Finset.sum_eq_single a]
    · exact h1
    · intro b hb hne
      have hs := Finset.mem_filter.mp hb
      exact hz b hs.1 hs.2.1 hne
    · intro hn
      exact False.elim (hn (Finset.mem_filter.mpr ⟨ha.1,ha.2,hp⟩))
  · rw [ite_eq_right hp]
    apply Finset.sum_eq_zero_iff.mpr
    intro b hb
    have hs := Finset.mem_filter.mp hb
    have hne : b≠a := fun h => hp (h ▸ hs.2.2)
    exact hz b hs.1 hs.2.1 hne

/-- Every nonnegative integral observed unit flow selects a unique edge per
layer, connects their states, and is exactly the corresponding path indicator. -/
theorem unitFlow_to_path (G : LayeredGraph E V D) (obs : ℕ → D) (x : E → ℕ)
    (hx : UnitFlow G obs x) :
    ∃ f, AcceptedPath G obs f ∧ x=pathIndicator G f := by
  classical
  obtain ⟨hOutside,hLayer,hBalance,hObs⟩ := hx
  have hChoose (t : Fin G.layers) :
      ∃ a, (a∈G.edges ∧ G.layer a=t.val) ∧ x a=1 ∧
      ∀ b∈G.edges,G.layer b=t.val → b≠a → x b=0 := by
    obtain ⟨a,ha,ha1,haz⟩ := sum_one_unique (G.edges.filter (fun e => G.layer e=t.val)) x (hLayer t)
    exact ⟨a,Finset.mem_filter.mp ha,ha1,fun b hb ht hne => haz b (Finset.mem_filter.mpr ⟨hb,ht⟩) hne⟩
  choose f hf hf1 hfz using hChoose
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro t
    exact ⟨(hf t).1,(hf t).2,by
      rw [← (hf t).2]
      exact hObs (f t) (hf t).1 (by rw [hf1 t]; decide)⟩
  · intro t ht
    let t' : Fin G.layers := ⟨t.val+1,ht⟩
    let s := G.dst (f t)
    have h₁ := layer_restricted_sum G x t.val (f t) (hf t) (hf1 t) (hfz t)
      (fun e => G.dst e=s)
    have h₂ := layer_restricted_sum G x t'.val (f t') (hf t') (hf1 t') (hfz t')
      (fun e => G.src e=s)
    have hb := hBalance t ht s
    change (∑ e∈G.edges.filter (fun e => G.layer e=t.val ∧ G.dst e=s),x e)=
      ∑ e∈G.edges.filter (fun e => G.layer e=t'.val ∧ G.src e=s),x e at hb
    rw [h₁,h₂] at hb
    have he : G.dst (f t)=s := rfl
    rw [ite_eq_left he] at hb
    by_contra! h
    have hn : ¬G.src (f t')=s := by
      intro hh
      exact h hh.symm
    simp [hn] at hb
  · funext e
    unfold pathIndicator
    by_cases hen : e∈G.edges
    · let t : Fin G.layers := ⟨G.layer e,G.layer_bound e hen⟩
      by_cases he : e=f t
      · have hx1 : x e=1 := (congrArg x he).trans (hf1 t)
        rw [hx1,ite_eq_left (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,he.symm⟩)]
      · rw [hfz t e hen rfl he,ite_eq_right]
        intro him
        obtain ⟨s,_,hs⟩ := Finset.mem_image.mp him
        have hst : s=t := Fin.ext (by
          have h := (hf s).2
          rw [hs] at h
          exact h.symm)
        subst s
        exact he hs.symm
    · rw [hOutside e hen,ite_eq_right]
      intro him
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp him
      exact hen (hf t).1

/-- An accepted path indicator is a nonnegative integral unit flow. -/
theorem path_to_unitFlow (G : LayeredGraph E V D) (obs : ℕ → D)
    (f : Fin G.layers → E) (hf : AcceptedPath G obs f) :
    UnitFlow G obs (pathIndicator G f) := by
  classical
  obtain ⟨hEdge,hLink⟩ := hf
  let x := pathIndicator G f
  have hf1 (t : Fin G.layers) : x (f t)=1 := by
    unfold x pathIndicator
    simp
  have hzero (t : Fin G.layers) (e : E) (he : G.layer e=t.val) (hne : e≠f t) : x e=0 := by
    unfold x pathIndicator
    rw [ite_eq_right]
    intro hm
    obtain ⟨s,_,hs⟩ := Finset.mem_image.mp hm
    have hst : s=t := Fin.ext (by have := (hEdge s).2.1; rw [hs,he] at this; exact this.symm)
    subst s
    exact hne hs.symm
  refine ⟨?_,?_,?_,?_⟩
  · intro e he
    unfold pathIndicator
    rw [ite_eq_right]
    intro hm
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hm
    exact he (hEdge t).1
  · intro t
    change ∑ e∈G.edges.filter (fun e => G.layer e=t.val),x e=1
    rw [Finset.sum_eq_single (f t)]
    · exact hf1 t
    · intro b hb hne
      exact hzero t b (Finset.mem_filter.mp hb).2 hne
    · intro hn
      exact False.elim (hn (Finset.mem_filter.mpr ⟨(hEdge t).1,(hEdge t).2.1⟩))
  · intro t ht s
    let t' : Fin G.layers := ⟨t.val+1,ht⟩
    have h₁ := layer_restricted_sum G x t.val (f t) ⟨(hEdge t).1,(hEdge t).2.1⟩ (hf1 t)
      (fun b hb ht hne => hzero t b ht hne) (fun e => G.dst e=s)
    have h₂ := layer_restricted_sum G x t'.val (f t') ⟨(hEdge t').1,(hEdge t').2.1⟩ (hf1 t')
      (fun b hb ht hne => hzero t' b ht hne) (fun e => G.src e=s)
    change (∑ e∈G.edges.filter (fun e => G.layer e=t.val ∧ G.dst e=s),x e)=
      ∑ e∈G.edges.filter (fun e => G.layer e=t'.val ∧ G.src e=s),x e
    rw [h₁,h₂,hLink t ht]
  · intro e he hp
    unfold pathIndicator at hp
    split_ifs at hp with h
    · obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp h
      rw [(hEdge t).2.1]
      exact (hEdge t).2.2
    · omega

/-- Exact integral path-flow correspondence for the finite observed layered graph. -/
theorem unitFlow_iff_path (G : LayeredGraph E V D) (obs : ℕ → D) (x : E → ℕ) :
    UnitFlow G obs x ↔ ∃ f, AcceptedPath G obs f ∧ x=pathIndicator G f := by
  constructor
  · exact unitFlow_to_path G obs x
  · rintro ⟨f,h,rfl⟩
    exact path_to_unitFlow G obs f h

end D5.S3.Combinatorics.Parking.StirlingLayeredUnitFlow

namespace D5.S3.Combinatorics.Parking.StirlingLayeredUnitFlow
open scoped BigOperators

variable {E V D : Type*} [DecidableEq E] [DecidableEq V] [DecidableEq D]

/-- Finite observed-output rows: all edge symbols and the prescribed symbol per layer. -/
def readoutRows (G : LayeredGraph E V D) (obs : ℕ → D) : Finset (ℕ × D) :=
  (G.edges.image (fun e => (G.layer e,G.readout e))) ∪
  ((Finset.range G.layers).image (fun t => (t,obs t)))

/-- Only states incident with an edge at an interior layer require a balance row. -/
def interiorRows (G : LayeredGraph E V D) : Finset (ℕ × V) :=
  ((G.edges.image (fun e => (G.layer e,G.src e))) ∪
    (G.edges.image (fun e => (G.layer e+1,G.dst e)))).filter
      (fun r => 0<r.1 ∧ r.1<G.layers)

def outAt (G : LayeredGraph E V D) (r : ℕ × V) (e : E) : Prop :=
  G.layer e=r.1 ∧ G.src e=r.2

def inAt (G : LayeredGraph E V D) (r : ℕ × V) (e : E) : Prop :=
  G.layer e+1=r.1 ∧ G.dst e=r.2

instance (G : LayeredGraph E V D) (r : ℕ × V) (e : E) : Decidable (outAt G r e) :=
  inferInstanceAs (Decidable (G.layer e=r.1 ∧ G.src e=r.2))

instance (G : LayeredGraph E V D) (r : ℕ × V) (e : E) : Decidable (inAt G r e) :=
  inferInstanceAs (Decidable (G.layer e+1=r.1 ∧ G.dst e=r.2))

/-- The ordinary nonnegative incidence coefficient 1+out−in. -/
def shiftedInc (G : LayeredGraph E V D) (r : ℕ × V) (e : E) : ℕ :=
  if inAt G r e then 0 else if outAt G r e then 2 else 1

/-- The observation row is an ordinary 0/1 monomial exponent. -/
def observedCoeff (G : LayeredGraph E V D) (r : ℕ × D) (e : E) : ℕ :=
  if G.layer e=r.1 ∧ G.readout e=r.2 then 1 else 0

/-- The finite nonnegative matrix fibre. The first row is total mass, the
readout rows are 0/1, and the shifted interior rows have entries 0,1,2. -/
def NonnegativeMatrixFiber (G : LayeredGraph E V D) (obs : ℕ → D) (x : E → ℕ) : Prop :=
  (∀ e,e∉G.edges → x e=0) ∧
  (∑ e∈G.edges,x e=G.layers) ∧
  (∀ r∈readoutRows G obs, ∑ e∈G.edges,x e*observedCoeff G r e =
    if r.2=obs r.1 then 1 else 0) ∧
  ∀ r∈interiorRows G, ∑ e∈G.edges,x e*shiftedInc G r e=G.layers

private theorem shift_pointwise (G : LayeredGraph E V D) (r : ℕ × V) (e : E) (x : ℕ) :
    x*shiftedInc G r e + (if inAt G r e then x else 0) =
      x + (if outAt G r e then x else 0) := by
  by_cases hi : inAt G r e
  · have hn : ¬outAt G r e := by
      intro ho
      exact (by unfold inAt at hi; unfold outAt at ho; omega : False)
    simp [shiftedInc,hi,hn]
  · by_cases ho : outAt G r e <;> simp [shiftedInc,hi,ho,Nat.mul_succ,Nat.add_comm]

/-- Adding the total row to the signed incidence row gives the same balance,
expressed using ordinary nonnegative coefficients. -/
theorem shifted_row_equation (G : LayeredGraph E V D) (r : ℕ × V) (x : E → ℕ) :
    (∑ e∈G.edges,x e*shiftedInc G r e) +
       (∑ e∈G.edges.filter (inAt G r),x e) =
      (∑ e∈G.edges,x e) +(∑ e∈G.edges.filter (outAt G r),x e) := by
  rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  exact shift_pointwise G r e (x e)

private theorem observed_sum (G : LayeredGraph E V D) (r : ℕ × D) (x : E → ℕ) :
    ∑ e∈G.edges,x e*observedCoeff G r e =
      ∑ e∈G.edges.filter (fun e => G.layer e=r.1 ∧ G.readout e=r.2), x e := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e he
  unfold observedCoeff
  split_ifs <;> simp

private theorem layer_matching_sum (G : LayeredGraph E V D) (obs : ℕ → D) (x : E → ℕ)
    (hObs : ∀ e∈G.edges,0<x e → G.readout e=obs (G.layer e)) (t : ℕ) :
    (∑ e∈G.edges.filter (fun e => G.layer e=t ∧ G.readout e=obs t),x e)=
      ∑ e∈G.edges.filter (fun e => G.layer e=t),x e := by
  apply Finset.sum_subset
  · intro e he
    have hh := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hh.1,hh.2.1⟩
  · intro e he hn
    have hh := Finset.mem_filter.mp he
    by_contra! hp
    have h := hObs e hh.1 (by omega)
    rw [hh.2] at h
    exact hn (Finset.mem_filter.mpr ⟨hh.1,hh.2,h⟩)

private theorem unit_total (G : LayeredGraph E V D) (obs : ℕ → D) (x : E → ℕ)
    (hx : UnitFlow G obs x) : ∑ e∈G.edges,x e=G.layers := by
  rw [← Finset.sum_fiberwise_of_maps_to (t:=Finset.range G.layers) (g:=G.layer)
    (fun e he => Finset.mem_range.mpr (G.layer_bound e he)) x]
  calc
    (∑ t∈Finset.range G.layers, ∑ e∈G.edges.filter (fun e => G.layer e=t),x e) =
        ∑ _t∈Finset.range G.layers,(1:ℕ) := by
          apply Finset.sum_congr rfl
          intro t ht
          exact hx.2.1 ⟨t,Finset.mem_range.mp ht⟩
    _=G.layers := by simp

/-- Exact equality of the nonnegative matrix fibre and observed integral unit
flows. The finite matrix has the same integer transport constraints. -/
theorem matrixFiber_iff_unitFlow (G : LayeredGraph E V D) (obs : ℕ → D) (x : E → ℕ) :
    NonnegativeMatrixFiber G obs x ↔ UnitFlow G obs x := by
  constructor
  · rintro ⟨hOutside,hTotal,hRows,hInc⟩
    have hObs : ∀ e∈G.edges,0<x e → G.readout e=obs (G.layer e) := by
      intro e he hp
      by_contra hh
      let r := (G.layer e,G.readout e)
      have hr : r∈readoutRows G obs := Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨e,he,rfl⟩)
      have hz := hRows r hr
      have hne : r.2≠obs r.1 := hh
      rw [ite_eq_right hne,observed_sum] at hz
      have hmem : e∈G.edges.filter (fun b => G.layer b=r.1 ∧ G.readout b=r.2) :=
        Finset.mem_filter.mpr ⟨he,rfl,rfl⟩
      have h := (Finset.sum_eq_zero_iff.mp hz) e hmem
      omega
    refine ⟨hOutside,?_,?_,hObs⟩
    · intro t
      let r := (t.val,obs t.val)
      have hr : r∈readoutRows G obs := Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨t.val,Finset.mem_range.mpr t.isLt,rfl⟩)
      have hh := hRows r hr
      rw [observed_sum] at hh
      change (∑ e∈G.edges.filter (fun e => G.layer e=t.val ∧ G.readout e=obs t.val),x e)=
        if obs t.val=obs t.val then 1 else 0 at hh
      rw [layer_matching_sum G obs x hObs,ite_eq_left rfl] at hh
      exact hh
    · intro t ht s
      let r := (t.val+1,s)
      have hbal : (∑ e∈G.edges.filter (inAt G r),x e) =
          ∑ e∈G.edges.filter (outAt G r),x e := by
        by_cases hr : r∈interiorRows G
        · have hh := shifted_row_equation G r x
          rw [hInc r hr,hTotal] at hh
          omega
        · have hi : G.edges.filter (inAt G r)=∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro e he
            have hh := Finset.mem_filter.mp he
            apply hr
            apply Finset.mem_filter.mpr
            refine ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,hh.1,?_⟩),by dsimp [r]; omega,ht⟩
            exact Prod.ext hh.2.1 hh.2.2
          have ho : G.edges.filter (outAt G r)=∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro e he
            have hh := Finset.mem_filter.mp he
            apply hr
            apply Finset.mem_filter.mpr
            refine ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e,hh.1,?_⟩),by dsimp [r]; omega,ht⟩
            exact Prod.ext hh.2.1 hh.2.2
          rw [hi,ho]
      have he : G.edges.filter (inAt G r)=G.edges.filter (fun e => G.layer e=t.val ∧ G.dst e=s) := by
        ext e; simp [inAt,r]
      rw [he] at hbal
      exact hbal
  · intro hx
    have hTotal := unit_total G obs x hx
    obtain ⟨hOutside,hLayer,hBalance,hObs⟩ := hx
    refine ⟨hOutside,hTotal,?_,?_⟩
    · intro r hr
      have ht : r.1<G.layers := by
        rcases Finset.mem_union.mp hr with hh|hh
        · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hh
          exact G.layer_bound e he
        · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hh
          exact Finset.mem_range.mp ht
      rw [observed_sum]
      by_cases he : r.2=obs r.1
      · rw [ite_eq_left he,he,layer_matching_sum G obs x hObs]
        exact hLayer ⟨r.1,ht⟩
      · rw [ite_eq_right he]
        apply Finset.sum_eq_zero_iff.mpr
        intro e hem
        have hh := Finset.mem_filter.mp hem
        by_contra! hp
        have h := hObs e hh.1 (by omega)
        rw [hh.2.1,hh.2.2] at h
        exact he h
    · intro r hr
      have hb := (Finset.mem_filter.mp hr).2
      let t : Fin G.layers := ⟨r.1-1,by omega⟩
      have ht : t.val+1<G.layers := by dsimp [t]; omega
      have hbal := hBalance t ht r.2
      have hi : G.edges.filter (inAt G r)=G.edges.filter (fun e => G.layer e=t.val ∧ G.dst e=r.2) := by
        ext e; simp [inAt,t]; omega
      have ho : G.edges.filter (outAt G r)=G.edges.filter (fun e => G.layer e=t.val+1 ∧ G.src e=r.2) := by
        ext e
        have he : t.val+1=r.1 := by dsimp [t]; omega
        simp [outAt,he]
      have hh := shifted_row_equation G r x
      rw [hTotal,hi,ho,hbal] at hh
      omega

/-- Exact accepted-path correspondence for the finite genuine nonnegative matrix. -/
theorem matrixFiber_iff_path (G : LayeredGraph E V D) (obs : ℕ → D) (x : E → ℕ) :
    NonnegativeMatrixFiber G obs x ↔ ∃ f, AcceptedPath G obs f ∧ x=pathIndicator G f := by
  rw [matrixFiber_iff_unitFlow,unitFlow_iff_path]

end D5.S3.Combinatorics.Parking.StirlingLayeredUnitFlow
