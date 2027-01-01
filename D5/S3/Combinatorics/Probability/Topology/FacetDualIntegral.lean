/- GID: D5/S3/Combinatorics/Probability/Topology/FacetDualIntegral
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/Topology/FacetDualIntegral
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Literal unary and binary facet incidence rows propagate integrality from boundary cells or half-integrality from odd closed dual walks; connected bipartite fibres have integer parameter intervals and primitive orientation moves. -/
import D5.S3.Combinatorics.Probability.Topology.LiteralFacetChainMask
import Mathlib.Tactic
import Mathlib.Data.Finset.Max
open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.Topology.FacetDualIntegral
set_option autoImplicit false
noncomputable section
variable {V E : Type*} [DecidableEq V]
/-- Actual finite row incidence: a row sums exactly its incident cell weights. -/
def Incidence (rows : E → Finset V) (x : V → ℝ) (e : E) : ℝ :=
  ∑ v ∈ rows e, x v
def Feasible (rows : E → Finset V) (b : E → ℤ) (x : V → ℝ) : Prop :=
  ∀ e, Incidence rows x e = (b e : ℝ)
def Dual (rows : E → Finset V) (v w : V) : Prop :=
  v ≠ w ∧ ∃ e, rows e = {v,w}
def Boundary (rows : E → Finset V) (v : V) : Prop :=
  ∃ e, rows e = {v}
theorem edge_sum (rows : E → Finset V) (b : E → ℤ) (x : V → ℝ)
    (h : Feasible rows b x) {v w : V} (he : Dual rows v w) :
    ∃ c : ℤ, x v + x w = (c : ℝ) := by
  obtain ⟨hne,e,hr⟩ := he
  refine ⟨b e, ?_⟩
  have hh := h e
  simp [Incidence, hr, Finset.sum_insert, hne] at hh
  exact hh
omit [DecidableEq V] in
theorem boundary_integral (rows : E → Finset V) (b : E → ℤ) (x : V → ℝ)
    (h : Feasible rows b x) {v : V} (he : Boundary rows v) :
    ∃ c : ℤ, x v = (c : ℝ) := by
  obtain ⟨e,hr⟩ := he
  refine ⟨b e, ?_⟩
  simpa [Feasible, Incidence, hr] using h e
/-- An actual dual walk records the number of crossed two-cell rows. -/
inductive Walk (rows : E → Finset V) : V → V → ℕ → Prop where
  | nil (v : V) : Walk rows v v 0
  | snoc {u v w : V} {n : ℕ} : Walk rows u v n → Dual rows v w → Walk rows u w (n+1)
theorem walk_affine (rows : E → Finset V) (b : E → ℤ) (x : V → ℝ)
    (h : Feasible rows b x) {u v : V} {n : ℕ} (p : Walk rows u v n) :
    ∃ c : ℤ, x v = (-1 : ℝ)^n * x u + (c : ℝ) := by
  induction p with
  | nil => exact ⟨0, by simp⟩
  | @snoc v w n p he ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨c,hc⟩ := edge_sum rows b x h he
    refine ⟨c-a, ?_⟩
    rw [pow_succ, Int.cast_sub]
    rw [ha] at hc
    linarith
theorem walk_preserves_integrality (rows : E → Finset V) (b : E → ℤ) (x : V → ℝ)
    (h : Feasible rows b x) {u v : V} {n : ℕ} (p : Walk rows u v n)
    (hu : ∃ a : ℤ, x u = (a : ℝ)) :
    ∃ c : ℤ, x v = (c : ℝ) := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨z,hz⟩ := walk_affine rows b x h p
  refine ⟨(-1 : ℤ)^n*a+z, ?_⟩
  push_cast
  rw [hz,ha]
theorem walk_preserves_half_integrality (rows : E → Finset V) (b : E → ℤ) (x : V → ℝ)
    (h : Feasible rows b x) {u v : V} {n : ℕ} (p : Walk rows u v n)
    (hu : ∃ a : ℤ, 2*x u = (a : ℝ)) :
    ∃ c : ℤ, 2*x v = (c : ℝ) := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨z,hz⟩ := walk_affine rows b x h p
  refine ⟨(-1 : ℤ)^n*a+2*z, ?_⟩
  push_cast
  rw [hz, ← ha]
  ring
theorem boundary_component_integral (rows : E → Finset V) (b : E → ℤ) (x : V → ℝ)
    (h : Feasible rows b x) (u : V) (hu : Boundary rows u)
    (hc : ∀ v, ∃ n, Walk rows u v n) :
    ∀ v, ∃ c : ℤ, x v = (c : ℝ) := by
  intro v
  obtain ⟨n,p⟩ := hc v
  exact walk_preserves_integrality rows b x h p (boundary_integral rows b x h hu)

theorem odd_component_half_integral (rows : E → Finset V) (b : E → ℤ) (x : V → ℝ)
    (h : Feasible rows b x) (u : V) (n : ℕ) (hp : Walk rows u u (2*n+1))
    (hc : ∀ v, ∃ n, Walk rows u v n) :
    ∀ v, ∃ c : ℤ, 2*x v = (c : ℝ) := by
  obtain ⟨z,hz⟩ := walk_affine rows b x h hp
  have hh : (-1 : ℝ)^(2*n+1) = -1 := by
    rw [pow_add, pow_mul]
    norm_num
  rw [hh] at hz
  intro v
  obtain ⟨m,p⟩ := hc v
  exact walk_preserves_half_integrality rows b x h p ⟨z,by linarith⟩

theorem walk_difference (rows : E → Finset V) (b : E → ℤ) (x y : V → ℝ)
    (hx : Feasible rows b x) (hy : Feasible rows b y)
    {u v : V} {n : ℕ} (p : Walk rows u v n) :
    y v - x v = (-1 : ℝ)^n * (y u - x u) := by
  induction p with
  | nil => simp
  | @snoc v w n p he ih =>
    obtain ⟨hne,e,hr⟩ := he
    have h1 := hx e
    have h2 := hy e
    simp [Incidence, hr, Finset.sum_insert, hne] at h1 h2
    rw [pow_succ]
    linarith

theorem root_determines_component (rows : E → Finset V) (b : E → ℤ) (x y : V → ℝ)
    (hx : Feasible rows b x) (hy : Feasible rows b y)
    (u : V) (hr : x u = y u) (hc : ∀ v, ∃ n, Walk rows u v n) :
    x = y := by
  funext v
  obtain ⟨n,p⟩ := hc v
  have h := walk_difference rows b x y hx hy p
  rw [hr,sub_self,mul_zero] at h
  linarith

theorem odd_component_unique (rows : E → Finset V) (b : E → ℤ) (x y : V → ℝ)
    (hx : Feasible rows b x) (hy : Feasible rows b y)
    (u : V) (n : ℕ) (hp : Walk rows u u (2*n+1))
    (hc : ∀ v, ∃ n, Walk rows u v n) :
    x = y := by
  apply root_determines_component rows b x y hx hy u _ hc
  have h := walk_difference rows b x y hx hy hp
  have hh : (-1 : ℝ)^(2*n+1) = -1 := by
    rw [pow_add, pow_mul]
    norm_num
  rw [hh] at h
  linarith

theorem boundary_component_unique (rows : E → Finset V) (b : E → ℤ) (x y : V → ℝ)
    (hx : Feasible rows b x) (hy : Feasible rows b y)
    (u : V) (hu : Boundary rows u) (hc : ∀ v, ∃ n, Walk rows u v n) :
    x = y := by
  apply root_determines_component rows b x y hx hy u _ hc
  obtain ⟨e,hr⟩ := hu
  have h1 := hx e
  have h2 := hy e
  simp [Incidence, hr] at h1 h2
  linarith

/-- Bipartition by literal alternating sign on every two-cell row. -/
def Alternating (rows : E → Finset V) (s : V → ℤ) : Prop :=
  (∀ v, s v = 1 ∨ s v = -1) ∧ (∀ v w, Dual rows v w → s w = -s v)

theorem signed_walk_affine (rows : E → Finset V) (s : V → ℤ) (hs : Alternating rows s)
    (b : E → ℤ) (x : V → ℝ) (h : Feasible rows b x)
    {u v : V} {n : ℕ} (p : Walk rows u v n) (hu : s u = 1) :
    ∃ c : ℤ, x v = (s v : ℝ)*x u + (c : ℝ) := by
  induction p with
  | nil => exact ⟨0, by simp [hu]⟩
  | @snoc v w n p he ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨c,hc⟩ := edge_sum rows b x h he
    refine ⟨c-a, ?_⟩
    rw [hs.2 v w he, Int.cast_neg, Int.cast_sub]
    rw [ha] at hc
    linarith

theorem signed_walk_difference (rows : E → Finset V) (s : V → ℤ) (hs : Alternating rows s)
    (b : E → ℤ) (x y : V → ℝ) (hx : Feasible rows b x) (hy : Feasible rows b y)
    {u v : V} {n : ℕ} (p : Walk rows u v n) (hu : s u = 1) :
    y v - x v = (s v : ℝ)*(y u - x u) := by
  induction p with
  | nil => simp [hu]
  | @snoc v w n p he ih =>
    obtain ⟨hne,e,hr⟩ := he
    have h1 := hx e
    have h2 := hy e
    simp [Incidence,hr,Finset.sum_insert,hne] at h1 h2
    rw [hs.2 v w ⟨hne,e,hr⟩, Int.cast_neg]
    linarith

theorem connected_bipartite_affine (rows : E → Finset V) (s : V → ℤ)
    (hs : Alternating rows s) (b : E → ℤ) (x : V → ℝ)
    (h : Feasible rows b x) (u : V) (hu : s u = 1)
    (hc : ∀ v, ∃ n, Walk rows u v n) :
    ∃ a : V → ℤ, a u = 0 ∧ ∀ v, x v = (s v : ℝ)*x u + (a v : ℝ) := by
  classical
  have hf : ∀ v, ∃ c : ℤ, x v = (s v : ℝ)*x u + (c : ℝ) := by
    intro v
    obtain ⟨n,p⟩ := hc v
    exact signed_walk_affine rows s hs b x h p hu
  choose a ha using hf
  refine ⟨a, ?_,ha⟩
  have h0 := ha u
  simp [hu] at h0
  exact_mod_cast h0

/-- The affine orientation parameterization; changing t alters every cell by its sign. -/
def parameter (s a : V → ℤ) (t : ℝ) (v : V) : ℝ :=
  (s v : ℝ)*t + (a v : ℝ)

def Closed (rows : E → Finset V) : Prop :=
  ∀ e, ∃ v w, v ≠ w ∧ rows e = {v,w}

theorem closed_parameter_feasible (rows : E → Finset V) (s a : V → ℤ)
    (hs : Alternating rows s) (hb : Closed rows) (b : E → ℤ) (t₀ : ℝ)
    (h : Feasible rows b (parameter s a t₀)) (t : ℝ) :
    Feasible rows b (parameter s a t) := by
  intro e
  obtain ⟨v,w,hne,hr⟩ := hb e
  have hw := hs.2 v w ⟨hne,e,hr⟩
  have he := h e
  simp [Incidence,hr,Finset.sum_insert,hne,parameter,hw] at he ⊢
  linarith

omit [DecidableEq V] in
theorem parameter_difference (s a : V → ℤ) (t u : ℝ) (v : V) :
    parameter s a t v - parameter s a u v = (s v : ℝ)*(t-u) := by
  unfold parameter
  ring

/-- At unit margins on each two-cell row, the alternating indicator is a solution. -/
def side (s : V → ℤ) (positive : Bool) (v : V) : ℝ :=
  if s v = (if positive then 1 else -1) then 1 else 0

theorem side_feasible (rows : E → Finset V) (s : V → ℤ)
    (hs : Alternating rows s) (hb : Closed rows) (p : Bool) :
    Feasible rows (fun _ => 1) (side s p) := by
  intro e
  obtain ⟨v,w,hne,hr⟩ := hb e
  have hw := hs.2 v w ⟨hne,e,hr⟩
  unfold Incidence
  rw [hr, Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
  obtain h | h := hs.1 v <;> cases p <;>
    simp [side, hw, h]

/-- Every codimension-one incidence row has at most two cells; nonempty rows
are literally one boundary incidence or one dual adjacency. -/
theorem row_cases (rows : E → Finset V) (e : E) (h : (rows e).card ≤ 2) :
    rows e = ∅ ∨ (∃ v, rows e = {v}) ∨ (∃ v w, v ≠ w ∧ rows e = {v,w}) := by
  have hc : (rows e).card = 0 ∨ (rows e).card = 1 ∨ (rows e).card = 2 := by omega
  rcases hc with h0 | h1 | h2
  · exact Or.inl (Finset.card_eq_zero.mp h0)
  · exact Or.inr (Or.inl (Finset.card_eq_one.mp h1))
  · exact Or.inr (Or.inr (Finset.card_eq_two.mp h2))

/-- All closed connected bipartite real solutions are exactly the affine parameter line. -/
theorem all_feasible_iff_parameter (rows : E → Finset V) (s a : V → ℤ)
    (hs : Alternating rows s) (hb : Closed rows) (b : E → ℤ)
    (u : V) (hu : s u = 1) (hau : a u = 0)
    (hc : ∀ v, ∃ n, Walk rows u v n) (t₀ : ℝ)
    (h : Feasible rows b (parameter s a t₀)) (y : V → ℝ) :
    Feasible rows b y ↔ ∃ t : ℝ, y = parameter s a t := by
  constructor
  · intro hy
    refine ⟨y u, ?_⟩
    funext v
    obtain ⟨n,p⟩ := hc v
    have hh := signed_walk_difference rows s hs b (parameter s a t₀) y h hy p hu
    simp [parameter,hu,hau] at hh
    unfold parameter
    linarith
  · rintro ⟨t,rfl⟩
    exact closed_parameter_feasible rows s a hs hb b t₀ h t

def Integral (x : V → ℝ) : Prop := ∀ v, ∃ z : ℤ, x v = (z : ℝ)

omit [DecidableEq V] in
theorem integral_parameter_iff (s a : V → ℤ) (u : V)
    (hu : s u = 1) (hau : a u = 0) (t : ℝ) :
    Integral (parameter s a t) ↔ ∃ z : ℤ, t = (z : ℝ) := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := h u
    exact ⟨z,by simpa [parameter,hu,hau] using hz⟩
  · rintro ⟨z,rfl⟩ v
    refine ⟨s v*z+a v, ?_⟩
    simp [parameter]

omit [DecidableEq V] in
theorem parameter_interval [Fintype V] (s a : V → ℤ)
    (hs : ∀ v, s v = 1 ∨ s v = -1)
    (hp : ∃ v, s v = 1) (hm : ∃ v, s v = -1) :
    ∃ L U : ℤ, ∀ t : ℝ,
      (∀ v, 0 ≤ parameter s a t v) ↔ (L : ℝ) ≤ t ∧ t ≤ (U : ℝ) := by
  classical
  let lo : Finset ℤ := (Finset.univ.filter fun v : V => s v = 1).image (fun v => -a v)
  let hi : Finset ℤ := (Finset.univ.filter fun v : V => s v = -1).image a
  have hlo : lo.Nonempty := by
    obtain ⟨v,hv⟩ := hp
    exact ⟨-a v, Finset.mem_image.mpr ⟨v, by simp [hv], rfl⟩⟩
  have hhi : hi.Nonempty := by
    obtain ⟨v,hv⟩ := hm
    exact ⟨a v, Finset.mem_image.mpr ⟨v, by simp [hv], rfl⟩⟩
  refine ⟨lo.max' hlo, hi.min' hhi, ?_⟩
  intro t
  constructor
  · intro h
    constructor
    · have hl := Finset.max'_mem lo hlo
      obtain ⟨v,hv,hv'⟩ := Finset.mem_image.mp hl
      have hv1 : s v = 1 := (Finset.mem_filter.mp hv).2
      have h0 := h v
      simp [parameter,hv1] at h0
      rw [← hv']
      push_cast
      linarith
    · have hh := Finset.min'_mem hi hhi
      obtain ⟨v,hv,hv'⟩ := Finset.mem_image.mp hh
      have hv1 : s v = -1 := (Finset.mem_filter.mp hv).2
      have h0 := h v
      simp [parameter,hv1] at h0
      rw [← hv']
      linarith
  · rintro ⟨hL,hU⟩ v
    rcases hs v with h | h
    · have hv : -a v ∈ lo := Finset.mem_image.mpr ⟨v, by simp [h], rfl⟩
      have hbound := Finset.le_max' lo (-a v) hv
      have hh : ((-a v : ℤ) : ℝ) ≤ (lo.max' hlo : ℝ) := by exact_mod_cast hbound
      simp [parameter,h]
      push_cast at hh
      linarith
    · have hv : a v ∈ hi := Finset.mem_image.mpr ⟨v, by simp [h], rfl⟩
      have hbound := Finset.min'_le hi (a v) hv
      have hh : (hi.min' hhi : ℝ) ≤ (a v : ℝ) := by exact_mod_cast hbound
      simp [parameter,h]
      linarith

/-- In the all-one literal binary marginal fibre there are exactly the two
orientation-side tables, not a relaxation to arbitrary signed solutions. -/
theorem unit_margin_two_tables (rows : E → Finset V) (s : V → ℤ)
    (hs : Alternating rows s) (hb : Closed rows) (u : V) (hu : s u = 1)
    (hm : ∃ v, s v = -1) (hc : ∀ v, ∃ n, Walk rows u v n)
    (y : V → ℝ) (hy : Feasible rows (fun _ => 1) y)
    (hy0 : ∀ v, 0 ≤ y v) (hyi : Integral y) :
    y = side s true ∨ y = side s false := by
  have hbase := side_feasible rows s hs hb false
  have hd : ∀ v, y v - side s false v = (s v : ℝ)*y u := by
    intro v
    obtain ⟨n,p⟩ := hc v
    have h := signed_walk_difference rows s hs (fun _ => 1) (side s false) y hbase hy p hu
    simpa [side,hu] using h
  obtain ⟨v,hv⟩ := hm
  have hh := hd v
  simp [side,hv] at hh
  have hU : y u ≤ 1 := by linarith [hy0 v]
  obtain ⟨z,hz⟩ := hyi u
  have hz0 : (0:ℤ) ≤ z := by exact_mod_cast (show (0:ℝ) ≤ (z:ℝ) by rw [←hz]; exact hy0 u)
  have hz1 : z ≤ (1:ℤ) := by exact_mod_cast (show (z:ℝ) ≤ 1 by rw [←hz]; exact hU)
  have hcases : z = 0 ∨ z = 1 := by omega
  rcases hcases with h | h
  · right
    funext v
    have hdiff := hd v
    simp [hz,h] at hdiff
    linarith
  · left
    funext v
    have hdiff := hd v
    rcases hs.1 v with hsign | hsign <;>
      simp [hz,h,side,hsign] at hdiff ⊢ <;> linarith

/-- Any nonzero integral move between tables in this fibre is the primitive
orientation sign vector or its negative. Thus any Markov connection must use it. -/
theorem unit_margin_primitive_move (rows : E → Finset V) (s : V → ℤ)
    (hs : Alternating rows s) (hb : Closed rows) (u : V) (hu : s u = 1)
    (hm : ∃ v, s v = -1) (hc : ∀ v, ∃ n, Walk rows u v n)
    (x y : V → ℝ) (hx : Feasible rows (fun _ => 1) x)
    (hy : Feasible rows (fun _ => 1) y)
    (hx0 : ∀ v, 0 ≤ x v) (hy0 : ∀ v, 0 ≤ y v)
    (hxi : Integral x) (hyi : Integral y) (hne : x ≠ y) :
    (∀ v, y v - x v = (s v : ℝ)) ∨ (∀ v, y v - x v = -(s v : ℝ)) := by
  rcases unit_margin_two_tables rows s hs hb u hu hm hc x hx hx0 hxi with hx1 | hx1 <;>
    rcases unit_margin_two_tables rows s hs hb u hu hm hc y hy hy0 hyi with hy1 | hy1
  · exact False.elim (hne (hx1.trans hy1.symm))
  · right
    intro v
    rw [hx1,hy1]
    rcases hs.1 v with h | h <;> simp [side,h]
  · left
    intro v
    rw [hx1,hy1]
    rcases hs.1 v with h | h <;> simp [side,h]
  · exact False.elim (hne (hx1.trans hy1.symm))

/-- The odd component has no transient integer scales. If a half-integral
root is not integral, exactly the even multipliers realize an integer table;
otherwise every multiplier does. -/
theorem odd_scale_integral_iff (rows : E → Finset V) (b : E → ℤ) (x : V → ℝ)
    (hx : Feasible rows b x) (hx0 : ∀ v, 0 ≤ x v) (u : V) (n : ℕ) (hp : Walk rows u u (2*n+1))
    (hc : ∀ v, ∃ n, Walk rows u v n) (m : ℕ) :
    (∃ y : V → ℝ, Feasible rows (fun e => (m : ℤ)*b e) y ∧ (∀ v, 0 ≤ y v) ∧ Integral y) ↔
      (∃ z : ℤ, x u = (z : ℝ)) ∨ Even m := by
  have hscale : Feasible rows (fun e => (m : ℤ)*b e) (fun v => (m : ℝ)*x v) := by
    intro e
    unfold Incidence
    rw [← Finset.mul_sum]
    have he := hx e
    unfold Incidence at he
    rw [he]
    push_cast
    rfl
  have hhalf := odd_component_half_integral rows b x hx u n hp hc
  constructor
  · rintro ⟨y,hy,_,hi⟩
    have he := odd_component_unique rows (fun e => (m : ℤ)*b e) y
      (fun v => (m : ℝ)*x v) hy hscale u n hp hc
    rw [he] at hi
    obtain ⟨a,ha⟩ := hi u
    obtain ⟨z,hz⟩ := hhalf u
    have hh : (m : ℤ)*z = a+a := by
      exact_mod_cast (show (m : ℝ)*(z : ℝ) = (a : ℝ)+(a : ℝ) by rw [←hz, ←ha]; ring)
    have heven : Even ((m : ℤ)*z) := ⟨a,hh⟩
    rcases Int.even_mul.mp heven with hm | hz2
    · exact Or.inr ((Int.even_coe_nat m).mp hm)
    · left
      obtain ⟨k,hk⟩ := hz2
      refine ⟨k, ?_⟩
      rw [hk, Int.cast_add] at hz
      linarith
  · intro h
    refine ⟨fun v => (m : ℝ)*x v,hscale,fun v => mul_nonneg (by positivity) (hx0 v),?_⟩
    intro v
    rcases h with hu | hm
    · obtain ⟨q,p⟩ := hc v
      obtain ⟨z,hz⟩ := walk_preserves_integrality rows b x hx p hu
      exact ⟨(m : ℤ)*z,by simp [hz]⟩
    · obtain ⟨k,hk⟩ := hm
      obtain ⟨z,hz⟩ := hhalf v
      refine ⟨(k : ℤ)*z, ?_⟩
      rw [hk, Nat.cast_add, Int.cast_mul, Int.cast_natCast, ←hz]
      ring

/-- A nonnegative integer parameter exists in every nonempty bipartite
real fibre, and all integer tables are indexed by its integer interval. -/
theorem bipartite_integral_fibre [Fintype V] (rows : E → Finset V) (s a : V → ℤ)
    (hs : Alternating rows s) (hb : Closed rows) (b : E → ℤ)
    (u : V) (hu : s u = 1) (hau : a u = 0)
    (hm : ∃ v, s v = -1) (hc : ∀ v, ∃ n, Walk rows u v n)
    (t₀ : ℝ) (h : Feasible rows b (parameter s a t₀))
    (h0 : ∀ v, 0 ≤ parameter s a t₀ v) :
    ∃ L U : ℤ, L ≤ U ∧ ∀ y : V → ℝ,
      (Feasible rows b y ∧ (∀ v, 0 ≤ y v) ∧ Integral y) ↔
      ∃ z : ℤ, L ≤ z ∧ z ≤ U ∧ y = parameter s a z := by
  obtain ⟨L,U,hI⟩ := parameter_interval s a hs.1 ⟨u,hu⟩ hm
  have hLU := (hI t₀).1 h0
  refine ⟨L,U,by exact_mod_cast (le_trans hLU.1 hLU.2),?_⟩
  intro y
  constructor
  · rintro ⟨hy,hy0,hyi⟩
    obtain ⟨t,rfl⟩ := (all_feasible_iff_parameter rows s a hs hb b u hu hau hc t₀ h y).1 hy
    obtain ⟨z,rfl⟩ := (integral_parameter_iff s a u hu hau t).1 hyi
    have hbound := (hI z).1 hy0
    exact ⟨z,by exact_mod_cast hbound.1,by exact_mod_cast hbound.2,rfl⟩
  · rintro ⟨z,hL,hU,rfl⟩
    exact ⟨closed_parameter_feasible rows s a hs hb b t₀ h z,
      (hI z).2 ⟨by exact_mod_cast hL,by exact_mod_cast hU⟩,
      (integral_parameter_iff s a u hu hau z).2 ⟨z,rfl⟩⟩

/-- A path of admissible unit parameter moves inside an integer interval. -/
inductive IntervalWalk (L U : ℤ) : ℤ → ℤ → Prop where
  | nil {z : ℤ} : L ≤ z → z ≤ U → IntervalWalk L U z z
  | step {a b c : ℤ} : IntervalWalk L U a b →
      L ≤ c → c ≤ U → (c = b+1 ∨ c = b-1) → IntervalWalk L U a c

theorem integer_interval_connected (L U a b : ℤ)
    (ha : L ≤ a) (ha' : a ≤ U) (hb : L ≤ b) (hb' : b ≤ U) :
    IntervalWalk L U a b := by
  by_cases hab : a ≤ b
  · let n := (b-a).toNat
    have hn : a + (n : ℤ) = b := by
      dsimp [n]
      omega
    have hstep : ∀ k : ℕ, k ≤ n → IntervalWalk L U a (a+k) := by
      intro k
      induction k with
      | zero => intro _; simpa using IntervalWalk.nil ha ha'
      | succ k ih =>
        intro hk
        have hi := ih (by omega)
        apply IntervalWalk.step hi
        · omega
        · omega
        · left; push_cast; ring
    rw [← hn]
    exact hstep n le_rfl
  · let n := (a-b).toNat
    have hn : a - (n : ℤ) = b := by
      dsimp [n]
      omega
    have hstep : ∀ k : ℕ, k ≤ n → IntervalWalk L U a (a-k) := by
      intro k
      induction k with
      | zero => intro _; simpa using IntervalWalk.nil ha ha'
      | succ k ih =>
        intro hk
        have hi := ih (by omega)
        apply IntervalWalk.step hi
        · omega
        · omega
        · right; push_cast; ring
    rw [← hn]
    exact hstep n le_rfl

omit [DecidableEq V] in
theorem parameter_unit_step (s a : V → ℤ) (b c : ℤ)
    (h : c = b+1 ∨ c = b-1) :
    (∀ v, parameter s a c v - parameter s a b v = (s v : ℝ)) ∨
    (∀ v, parameter s a c v - parameter s a b v = -(s v : ℝ)) := by
  rcases h with rfl | rfl
  · left; intro v; unfold parameter; push_cast; ring
  · right; intro v; unfold parameter; push_cast; ring

theorem dual_symm (rows : E → Finset V) {v w : V} (h : Dual rows v w) :
    Dual rows w v := by
  obtain ⟨hne,e,hr⟩ := h
  refine ⟨Ne.symm hne,e,?_⟩
  rw [hr, Finset.pair_comm]

theorem walk_append (rows : E → Finset V) {u v w : V} {n m : ℕ}
    (p : Walk rows u v n) (q : Walk rows v w m) :
    Walk rows u w (n+m) := by
  induction q with
  | nil => simpa using p
  | @snoc v w m q he ih =>
    simpa [Nat.add_assoc] using Walk.snoc ih he

theorem walk_reverse (rows : E → Finset V) {u v : V} {n : ℕ}
    (p : Walk rows u v n) : Walk rows v u n := by
  induction p with
  | nil => exact Walk.nil _
  | @snoc v w n p he ih =>
    have h : Walk rows w v 1 := Walk.snoc (Walk.nil w) (dual_symm rows he)
    simpa [Nat.add_comm] using walk_append rows h ih

def EvenWalk (rows : E → Finset V) (u v : V) : Prop :=
  ∃ k : ℕ, Walk rows u v (2*k)

def OddWalk (rows : E → Finset V) (u v : V) : Prop :=
  ∃ k : ℕ, Walk rows u v (2*k+1)

theorem walk_parity (rows : E → Finset V) {u v : V} {n : ℕ}
    (p : Walk rows u v n) : EvenWalk rows u v ∨ OddWalk rows u v := by
  by_cases h : n % 2 = 0
  · left
    refine ⟨n/2,?_⟩
    have he : n = 2*(n/2) := by omega
    rw [← he]
    exact p
  · right
    refine ⟨n/2,?_⟩
    have he : n = 2*(n/2)+1 := by omega
    rw [← he]
    exact p

theorem parity_conflict_gives_odd_closed (rows : E → Finset V) {u v : V}
    (hp : EvenWalk rows u v) (hq : OddWalk rows u v) : OddWalk rows u u := by
  obtain ⟨n,p⟩ := hp
  obtain ⟨m,q⟩ := hq
  refine ⟨n+m,?_⟩
  have h := walk_append rows p (walk_reverse rows q)
  convert h using 1; omega

/-- Actual connected dual graph dichotomy, not a supplied parity label.
Absence of an odd closed walk constructs the alternating sign from
the existence of even root-to-cell paths. -/
theorem connected_dual_dichotomy (rows : E → Finset V) (u : V)
    (hc : ∀ v, ∃ n, Walk rows u v n) :
    OddWalk rows u u ∨ ∃ s : V → ℤ, Alternating rows s ∧ s u = 1 := by
  classical
  by_cases h : OddWalk rows u u
  · exact Or.inl h
  · right
    let s : V → ℤ := fun v => if EvenWalk rows u v then 1 else -1
    have hu : EvenWalk rows u u := ⟨0,by simpa using Walk.nil u⟩
    refine ⟨s,⟨?_,?_⟩,by simp [s,hu]⟩
    · intro v
      by_cases hv : EvenWalk rows u v <;> simp [s,hv]
    · intro v w he
      by_cases hv : EvenWalk rows u v
      · obtain ⟨n,p⟩ := hv
        have ho : OddWalk rows u w := ⟨n,Walk.snoc p he⟩
        have hn : ¬ EvenWalk rows u w := fun hp => h (parity_conflict_gives_odd_closed rows hp ho)
        simp [s, show EvenWalk rows u v from ⟨n,p⟩, hn]
      · obtain ⟨n,p⟩ := hc v
        rcases walk_parity rows p with hv' | hv'
        · exact False.elim (hv hv')
        · obtain ⟨k,q⟩ := hv'
          have hw : EvenWalk rows u w := by
            refine ⟨k+1,?_⟩
            exact Walk.snoc q he
          simp [s,hv,hw]

section Degree
variable [Fintype V] [Fintype E]

/-- Every actual binary row meets precisely one positive and one negative cell.
Double counting those incidences under constant row-degree k gives equal side
sizes: the primitive move has degree half the total number of cells. -/
theorem regular_side_count (rows : E → Finset V) (s : V → ℤ)
    (hs : Alternating rows s) (hb : Closed rows) (k : ℕ)
    (hreg : ∀ v : V, (∑ e : E, if v ∈ rows e then (1:ℕ) else 0) = k)
    (c : ℤ) (hc : c = 1 ∨ c = -1) :
    k * (∑ v : V, if s v = c then (1:ℕ) else 0) = Fintype.card E := by
  classical
  let p : V → ℕ := fun v => if s v = c then 1 else 0
  have hrow (e : E) : (∑ v : V, if v ∈ rows e then p v else 0) = 1 := by
    rw [←Finset.sum_filter]
    have he : Finset.univ.filter (fun v => v ∈ rows e) = rows e := by
      ext v
      simp
    rw [he]
    obtain ⟨v,w,hne,hr⟩ := hb e
    have hw := hs.2 v w ⟨hne,e,hr⟩
    rw [hr, Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
    rcases hc with h|h <;> rcases hs.1 v with hv|hv <;> simp [p,h,hv,hw]
  have hcol (v : V) : (∑ e : E, if v ∈ rows e then p v else 0) = k*p v := by
    calc
      _ = ∑ e : E, (if v ∈ rows e then (1:ℕ) else 0)*p v := by
        apply Finset.sum_congr rfl
        intro e _
        split <;> simp
      _ = k*p v := by rw [←Finset.sum_mul,hreg]
  have ht : (∑ e : E, ∑ v : V, if v ∈ rows e then p v else 0) = Fintype.card E := by simp [hrow]
  rw [Finset.sum_comm] at ht
  simp_rw [hcol] at ht
  rw [←Finset.mul_sum] at ht
  exact ht

theorem primitive_degree_half (rows : E → Finset V) (s : V → ℤ)
    (hs : Alternating rows s) (hb : Closed rows) (k : ℕ) (hk : 0 < k)
    (hreg : ∀ v : V, (∑ e : E, if v ∈ rows e then (1:ℕ) else 0) = k) :
    (∑ v : V, if s v = 1 then (1:ℕ) else 0) =
      (∑ v : V, if s v = -1 then (1:ℕ) else 0) ∧
    2*(∑ v : V, if s v = 1 then (1:ℕ) else 0) = Fintype.card V := by
  classical
  have hp := regular_side_count rows s hs hb k hreg 1 (Or.inl rfl)
  have hm := regular_side_count rows s hs hb k hreg (-1) (Or.inr rfl)
  have he := Nat.eq_of_mul_eq_mul_left hk (hp.trans hm.symm)
  refine ⟨he,?_⟩
  have hh : (∑ v : V, ((if s v = 1 then (1:ℕ) else 0)+(if s v = -1 then (1:ℕ) else 0))) =
      ∑ _v : V, 1 := by
    apply Finset.sum_congr rfl
    intro v _
    rcases hs.1 v with h|h <;> simp [h]
  rw [Finset.sum_add_distrib, ←he] at hh
  simpa [two_mul] using hh

end Degree

section Literal
open D5.S3.Combinatorics.Probability.Topology.LiteralFacetChainMask
variable {n : ℕ} {X : Fin n → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- Every actual observed codimension-one cell, indexed by its missing color. -/
abbrev CompleteRow (X : Fin n → Type*) := Σ j : Fin n, Facet X j

/-- Discard only truly empty incidence rows, not arbitrary supported flags. -/
abbrev ActiveRow (R : ∀ i k : Fin n, X i → X k → Prop) :=
  {e : CompleteRow X // (supportedRow R e.1 e.2).Nonempty}

noncomputable instance activeRowFintype (R : ∀ i k : Fin n, X i → X k → Prop) :
    Fintype (ActiveRow R) := Fintype.ofFinite _

def literalRows (R : ∀ i k : Fin n, X i → X k → Prop)
    (e : ActiveRow R) : Finset (TopCell R) := supportedRow R e.val.1 e.val.2

/-- The literal marginal-to-incidence equality instantiated with actual full
nonnegative table and exact integral targets; no surrogate edge system. -/
theorem literal_zero_mask_feasible (hn : 3 ≤ n)
    (R : ∀ i k : Fin n, X i → X k → Prop)
    (w : Cell X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hmask : ∀ j y, ¬ FacetChain R j y → marginal w j y = 0)
    (b : ActiveRow R → ℤ)
    (hb : ∀ e : ActiveRow R, marginal w e.val.1 e.val.2 = b e) :
    Feasible (literalRows R) b (fun x : TopCell R => w x.val) := by
  intro e
  rw [Incidence,literalRows,← zero_mask_incidence_transfer hn R w hw hmask]
  exact hb e

/-- A nonnegative solution of the actual active-row graph is not a surrogate:
zero extension realizes exactly those marginals in the complete table and
all forbidden marginal rows vanish. -/
theorem literal_feasible_extend (hn : 3 ≤ n)
    (R : ∀ i k : Fin n, X i → X k → Prop)
    (b : ActiveRow R → ℤ) (q : TopCell R → ℝ)
    (h : Feasible (literalRows R) b q) (hq : ∀ x, 0 ≤ q x) :
    ∃ w : Cell X → ℝ,
      (∀ x, 0 ≤ w x) ∧
      (∀ j y, ¬ FacetChain R j y → marginal w j y = 0) ∧
      (∀ e : ActiveRow R, marginal w e.val.1 e.val.2 = b e) ∧
      (∀ j y, supportedRow R j y = ∅ → marginal w j y = 0) ∧
      (∀ x : TopCell R, w x.val = q x) := by
  refine ⟨extendSupported R q,extend_supported_nonneg R q hq,?_,?_,?_,extend_supported_at R q⟩
  · exact (zero_mask_iff_chain_support hn R _ (extend_supported_nonneg R q hq)).2
      (extend_supported_zero R q)
  · intro e
    rw [extend_supported_marginal]
    exact h e
  · intro j y he
    rw [extend_supported_marginal,he,Finset.sum_empty]


/-- A top flag has exactly one incident deleted-face row for every color.
This is an actual dependent equivalence with Fin n, not a regularity assumption. -/
def incidentRowEquiv (R : ∀ i k : Fin n, X i → X k → Prop) (x : TopCell R) :
    Fin n ≃ {e : ActiveRow R // x ∈ literalRows R e} where
  toFun j :=
    ⟨⟨⟨j, delete j x.val⟩,⟨x,by simp [supportedRow]⟩⟩,by simp [literalRows,supportedRow]⟩
  invFun e := e.val.val.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨⟨j,y⟩,hne⟩,hx⟩
    have hy : delete j x.val = y := by simpa [literalRows,supportedRow] using hx
    subst y
    rfl

theorem literal_degree (R : ∀ i k : Fin n, X i → X k → Prop) (x : TopCell R) :
    (∑ e : ActiveRow R, if x ∈ literalRows R e then (1:ℕ) else 0) = n := by
  classical
  let Q := {e : ActiveRow R // x ∈ literalRows R e}
  have hcard : Fintype.card Q = n := by
    calc
      _ = Fintype.card (Fin n) := Fintype.card_congr (incidentRowEquiv R x).symm
      _ = n := Fintype.card_fin n
  -- Convert the cardinality of actual incident rows to the literal sum of indicators.
  rw [←Finset.sum_filter]
  calc
    _ = Fintype.card Q := by
      simp [Q, Fintype.card_subtype]
    _ = n := hcard

theorem literal_primitive_degree_half (hn : 0 < n)
    (R : ∀ i k : Fin n, X i → X k → Prop)
    (s : TopCell R → ℤ) (hs : Alternating (literalRows R) s)
    (hb : Closed (literalRows R)) :
    (∑ v : TopCell R, if s v = 1 then (1:ℕ) else 0) =
      (∑ v : TopCell R, if s v = -1 then (1:ℕ) else 0) ∧
    2*(∑ v : TopCell R, if s v = 1 then (1:ℕ) else 0) = Fintype.card (TopCell R) := by
  exact primitive_degree_half (literalRows R) s hs hb n hn (literal_degree R)

/-- The fixed missing-color row sign is exactly the oriented top boundary
component for color-ordered flags. Lower homology groups are separate. -/
def literalOrientedBoundary (R : ∀ i k : Fin n, X i → X k → Prop)
    (s : TopCell R → ℤ) (e : ActiveRow R) : ℤ :=
  (-1 : ℤ)^e.val.1.val * ∑ x ∈ literalRows R e, s x

theorem literal_orientation_cycle_iff (R : ∀ i k : Fin n, X i → X k → Prop)
    (s : TopCell R → ℤ) (hb : Closed (literalRows R)) :
    Alternating (literalRows R) s ↔
      (∀ v, s v = 1 ∨ s v = -1) ∧
      (∀ e, literalOrientedBoundary R s e = 0) := by
  constructor
  · intro hs
    refine ⟨hs.1,?_⟩
    intro e
    obtain ⟨v,w,hne,hr⟩ := hb e
    have hw := hs.2 v w ⟨hne,e,hr⟩
    simp [literalOrientedBoundary,hr,Finset.sum_insert,hne,hw]
  · rintro ⟨hs,hc⟩
    refine ⟨hs,?_⟩
    intro v w he
    obtain ⟨hne,e,hr⟩ := he
    have heq := hc e
    have hnonzero : (-1 : ℤ)^e.val.1.val ≠ 0 := pow_ne_zero _ (by norm_num)
    unfold literalOrientedBoundary at heq
    have hsum := (mul_eq_zero.mp heq).resolve_left hnonzero
    rw [hr,Finset.sum_insert (by simp [hne]),Finset.sum_singleton] at hsum
    omega

/-- The actual literal active row graph has the boundary / odd closed walk /
closed alternating alternatives whenever every incidence row has degree ≤2.
No arbitrary graph is silently substituted. -/
theorem literal_connected_trichotomy (R : ∀ i k : Fin n, X i → X k → Prop)
    (hdeg : ∀ e, (literalRows R e).card ≤ 2) (u : TopCell R)
    (hc : ∀ v, ∃ n, Walk (literalRows R) u v n) :
    (∃ v, Boundary (literalRows R) v) ∨ OddWalk (literalRows R) u u ∨
      (Closed (literalRows R) ∧ ∃ s, Alternating (literalRows R) s ∧ s u = 1) := by
  classical
  by_cases hb : ∃ v, Boundary (literalRows R) v
  · exact Or.inl hb
  · right
    rcases connected_dual_dichotomy (literalRows R) u hc with hodd | hsign
    · exact Or.inl hodd
    · right
      refine ⟨?_,hsign⟩
      intro e
      rcases row_cases (literalRows R) e (hdeg e) with h0|h1|h2
      · have hn : (literalRows R e).Nonempty := e.property
        rw [h0] at hn
        simp at hn
      · obtain ⟨v,hv⟩ := h1
        exact False.elim (hb ⟨v,e,hv⟩)
      · exact h2


end Literal
end
