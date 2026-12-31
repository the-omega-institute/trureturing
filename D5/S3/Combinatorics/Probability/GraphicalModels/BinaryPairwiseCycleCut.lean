/- GID: D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleCut
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleCut
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact binary pairwise cycle cut sufficiency and normality from native parity cost recurrence and endpoint interval gluing. -/
import D5.S3.Combinatorics.Probability.GraphicalModels.BinaryPairwiseCycleGap
import Mathlib.Tactic.Linarith
import D5.S3.Combinatorics.Probability.GraphicalModels.BinaryPairwiseCycleNormality

set_option autoImplicit false
namespace D5.S3.Combinatorics.Probability.GraphicalModels.BinaryPairwiseCycleCut
open D5.S3.Combinatorics.Probability.GraphicalModels.BinaryPairwiseCycleNormality
def endLo (p a : ℤ) : ℤ := max (p-a) (a-p)
def endHi (N p a : ℤ) : ℤ := min (p+a) (2*N-p-a)

def deltaValid (N a b d : ℤ) : Prop :=
  a-b ≤ d ∧ b-a ≤ d ∧ d ≤ a+b ∧ d ≤ 2*N-a-b

theorem lower_clip (N p a b d L U : ℤ)
    (h : deltaValid N a b d) :
    max (endLo p b) (max (d-min (endHi N p a) U) (max (endLo p a) L-d)) =
      max (endLo p b) (max 0 (max (L-d) (d-U))) := by
  rcases h with ⟨h1,h2,h3,h4⟩
  unfold endLo endHi
  omega

theorem upper_clip (N p a b d L U : ℤ)
    (h : deltaValid N a b d) :
    min (endHi N p b) (min (min (endHi N p a) U+d) (2*N-d-max (endLo p a) L)) =
      min (endHi N p b) (min N (min (U+d) (2*N-d-L))) := by
  rcases h with ⟨h1,h2,h3,h4⟩
  unfold endLo endHi
  omega

inductive ParityCost (N : ℤ) : List ℤ → Bool → ℤ → Prop
  | nil : ParityCost N [] false 0
  | zero {ds : List ℤ} {p : Bool} {c : ℤ} (d : ℤ)
      (h : ParityCost N ds p c) : ParityCost N (d::ds) p (d+c)
  | one {ds : List ℤ} {p : Bool} {c : ℤ} (d : ℤ)
      (h : ParityCost N ds p c) : ParityCost N (d::ds) (!p) (N-d+c)

def minCosts (N : ℤ) : List ℤ → ℤ×ℤ
  | [] => (0,N)
  | d::ds =>
    let (ec,oc) := minCosts N ds
    (min N (min (d+ec) (N-d+oc)), min N (min (d+oc) (N-d+ec)))

def minCost (N : ℤ) (ds : List ℤ) (p : Bool) : ℤ :=
  if p then (minCosts N ds).2 else (minCosts N ds).1

theorem minCost_cons (N d : ℤ) (ds : List ℤ) (p : Bool) :
    minCost N (d::ds) p = min N (min (d+minCost N ds p) (N-d+minCost N ds (!p))) := by
  cases p <;> rfl

theorem minCost_threshold (N : ℤ) (ds : List ℤ)
    (hd : ∀ d ∈ ds, 0 ≤ d ∧ d ≤ N)
    (p : Bool) (z : ℤ) (hz : z ≤ N) :
    z ≤ minCost N ds p ↔ ∀ c, ParityCost N ds p c → z ≤ c := by
  induction ds generalizing p z with
  | nil =>
    cases p
    · change z ≤ 0 ↔ _
      constructor
      · intro h c hc
        cases hc
        exact h
      · intro h
        exact h 0 ParityCost.nil
    · change z ≤ N ↔ _
      constructor
      · intro _ c hc
        cases hc
      · intro _
        exact hz
  | cons d ds ih =>
    have hδ := hd d (by simp)
    have hrest : ∀ a∈ds, 0 ≤ a ∧ a ≤ N := fun a ha => hd a (by simp [ha])
    have hzd : z-d ≤ N := by omega
    have hznot : z-(N-d) ≤ N := by omega
    have H0 := ih hrest p (z-d) hzd
    have H1 := ih hrest (!p) (z-(N-d)) hznot
    rw [minCost_cons]
    constructor
    · intro h c hc
      have hm0 : z-d ≤ minCost N ds p := by omega
      have hm1 : z-(N-d) ≤ minCost N ds (!p) := by omega
      have HH0 := H0.mp hm0
      have HH1 := H1.mp hm1
      cases hc with
      | zero _ h' =>
          have H := HH0 _ h'
          omega
      | @one _ p' c' d' h' =>
          have hpp : !(!p') = p' := by simp
          have HH : ∀ c, ParityCost N ds p' c → z-(N-d) ≤ c := by
            simpa using HH1
          have H := HH _ h'
          omega
    · intro h
      have ha : z-d ≤ minCost N ds p := H0.mpr (fun c hc => by
        have H := h (d+c) (ParityCost.zero d hc)
        omega)
      have hb : z-(N-d) ≤ minCost N ds (!p) := H1.mpr (fun c hc => by
        have H : ParityCost N (d::ds) p (N-d+c) := by
          simpa using ParityCost.one d hc
        have H' := h _ H
        omega)
      omega

def pathLo (N : ℤ) (ds : List ℤ) : ℤ := N-minCost N ds true
def pathHi (N : ℤ) (ds : List ℤ) : ℤ := minCost N ds false

theorem pathLo_cons (N d : ℤ) (ds : List ℤ) :
    pathLo N (d::ds) = max 0 (max (pathLo N ds-d) (d-pathHi N ds)) := by
  unfold pathLo pathHi
  rw [minCost_cons]
  simp only [Bool.not_true]
  omega

theorem pathHi_cons (N d : ℤ) (ds : List ℤ) :
    pathHi N (d::ds) = min N (min (pathHi N ds+d) (2*N-d-pathLo N ds)) := by
  unfold pathLo pathHi
  rw [minCost_cons]
  simp only [Bool.not_false]
  omega

theorem closing_cut_iff_path (N : ℤ) (ds : List ℤ)
    (hd : ∀ d∈ds, 0 ≤ d ∧ d ≤ N) (x : ℤ) (hx0 : 0 ≤ x) (hxN : x ≤ N) :
    (∀ c, ParityCost N (x::ds) true c → N ≤ c) ↔
      pathLo N ds ≤ x ∧ x ≤ pathHi N ds := by
  have H := minCost_threshold N (x::ds) (fun d hd' => by
    simp only [List.mem_cons] at hd'
    rcases hd' with rfl|hd'
    · exact ⟨hx0,hxN⟩
    · exact hd d hd') true N le_rfl
  rw [←H,minCost_cons]
  simp only [Bool.not_true,pathLo,pathHi]
  omega


def disagreement (a b r : ℤ) : ℤ := a+b-2*r

theorem deltaValid_of_box (N a b r : ℤ) (h : Box N a b r) :
    deltaValid N a b (disagreement a b r) := by
  rcases h with ⟨h1,h2,h3,h4⟩
  unfold deltaValid disagreement
  omega

theorem disagreement_range (N a b r : ℤ) (h : Box N a b r) :
    0 ≤ disagreement a b r ∧ disagreement a b r ≤ N := by
  rcases h with ⟨h1,h2,h3,h4⟩
  unfold disagreement
  omega

def deltaList (a e : ℕ → ℤ) : ℕ → List ℤ
  | 0 => []
  | i+1 => disagreement (a i) (a (i+1)) (e i) :: deltaList a e i

theorem deltaList_valid (N : ℤ) (a e : ℕ → ℤ) (n : ℕ)
    (he : ∀ i<n, Box N (a i) (a (i+1)) (e i)) :
    ∀ d ∈ deltaList a e n, 0≤d ∧ d≤N := by
  induction n with
  | zero => simp [deltaList]
  | succ n ih =>
    intro d hd
    simp only [deltaList,List.mem_cons] at hd
    rcases hd with rfl|hd
    · exact disagreement_range _ _ _ _ (he n (by omega))
    · exact ih (fun i hi => he i (by omega)) d hd

theorem next_disagreement_lower (N p a b r l u : ℤ) :
    p+b-2*nextHi N p a b r l u =
      max (endLo p b) (max
        (disagreement a b r-(p+a-2*l)) ((p+a-2*u)-disagreement a b r)) := by
  unfold nextHi endLo disagreement
  omega

theorem next_disagreement_upper (N p a b r l u : ℤ) :
    p+b-2*nextLo N p a b r l u =
      min (endHi N p b) (min
        ((p+a-2*l)+disagreement a b r) (2*N-disagreement a b r-(p+a-2*u))) := by
  unfold nextLo endHi disagreement
  omega

theorem range_disagreement_endpoints (N p : ℤ) (a e : ℕ → ℤ) (h0 : a 0 = p)
    (hp : 0≤p ∧ p≤N) (n : ℕ) (he : ∀ i<n, Box N (a i) (a (i+1)) (e i)) :
    p+a n-2*(ranges N p a e n).2 =
      max (endLo p (a n)) (pathLo N (deltaList a e n)) ∧
    p+a n-2*(ranges N p a e n).1 =
      min (endHi N p (a n)) (pathHi N (deltaList a e n)) := by
  induction n with
  | zero =>
    simp [ranges,h0,endLo,endHi,pathLo,pathHi,deltaList,minCost,minCosts]
    omega
  | succ n ih =>
    obtain ⟨ihL,ihU⟩ := ih (fun j hj => he j (by omega))
    have hv := deltaValid_of_box _ _ _ _ (he n (by omega))
    constructor
    · change p+a (n+1)-2*nextHi N p (a n) (a (n+1)) (e n)
        (ranges N p a e n).1 (ranges N p a e n).2 = _
      rw [next_disagreement_lower,ihL,ihU,deltaList,pathLo_cons]
      exact lower_clip N p (a n) (a (n+1)) (disagreement (a n) (a (n+1)) (e n))
        (pathLo N (deltaList a e n)) (pathHi N (deltaList a e n)) hv
    · change p+a (n+1)-2*nextLo N p (a n) (a (n+1)) (e n)
        (ranges N p a e n).1 (ranges N p a e n).2 = _
      rw [next_disagreement_upper,ihL,ihU,deltaList,pathHi_cons]
      exact upper_clip N p (a n) (a (n+1)) (disagreement (a n) (a (n+1)) (e n))
        (pathLo N (deltaList a e n)) (pathHi N (deltaList a e n)) hv

theorem step_exists_of_boxes (N p a b r x : ℤ) (hr : Box N a b r)
    (hx : Box N p a x) : ∃ y, Step N p a b r x y := by
  rcases hr with ⟨hr0,hra,hrb,hrN⟩
  rcases hx with ⟨hx0,hxp,hxa,hxN⟩
  let y := max (max 0 (p+b-N)) (max (x+r-a) (p+b-r-N+a-x))
  have hY0 : 0≤y := by unfold y; omega
  have hYN : p+b-N≤y := by unfold y; omega
  have hY1 : x+r-a≤y := by unfold y; omega
  have hY2 : p+b-r-N+a-x≤y := by unfold y; omega
  have hYp : y≤p := by unfold y; omega
  have hYb : y≤b := by unfold y; omega
  have hY3 : y≤x+b-r := by unfold y; omega
  have hY4 : y≤p+r-x := by unfold y; omega
  exact ⟨y,⟨hx0,hxp,hxa,hxN⟩,⟨hY0,hYp,hYb,hYN⟩,by omega,by omega,by omega,by omega⟩

theorem next_integer_sound (N p a b r l u x y : ℤ) (hL : l≤x) (hU : x≤u)
    (hs : Step N p a b r x y) :
    nextLo N p a b r l u ≤ y ∧ y ≤ nextHi N p a b r l u := by
  rcases hs with ⟨_,⟨hy0,hyp,hyb,hyN⟩,h1,h2,h3,h4⟩
  unfold nextLo nextHi
  omega

theorem ranges_nonempty_boxes (N p : ℤ) (a e : ℕ → ℤ) (h0 : a 0=p)
    (hp : 0≤p ∧ p≤N) (n : ℕ) (he : ∀ i<n, Box N (a i) (a (i+1)) (e i)) :
    (ranges N p a e n).1 ≤ (ranges N p a e n).2 := by
  induction n with
  | zero => simp [ranges]
  | succ n ih =>
    have hprior := ih (fun i hi => he i (by omega))
    have hx := ranges_in_box N p a e h0 hp n (ranges N p a e n).1 le_rfl hprior
    obtain ⟨y,hy⟩ := step_exists_of_boxes N p (a n) (a (n+1)) (e n)
      (ranges N p a e n).1 (he n (by omega)) hx
    obtain ⟨hL,hU⟩ := next_integer_sound N p (a n) (a (n+1)) (e n)
      (ranges N p a e n).1 (ranges N p a e n).2 (ranges N p a e n).1 y le_rfl hprior hy
    exact hL.trans hU


def CycleBoxes (n N : ℕ) (a e : Fin (n+1) → ℤ) : Prop :=
  ∀ v, Box N (a v) (a (successor n v)) (e v)

def cycleDeltas (n : ℕ) (a e : Fin (n+1) → ℤ) : List ℤ :=
  let aa := fun i => a (cyclicVertex n i)
  let ee := fun i => e (cyclicVertex n i)
  disagreement (aa n) (aa 0) (ee n) :: deltaList aa ee n

def CycleCuts (n N : ℕ) (a e : Fin (n+1) → ℤ) : Prop :=
  ∀ c, ParityCost N (cycleDeltas n a e) true c → (N:ℤ) ≤ c

/-- The binary cycle cut inequalities plus its literal edge boxes are
sufficient for an integer table with the prescribed integer margins. -/
theorem integer_cycle_cut_sufficiency (n N : ℕ) (a e : Fin (n+1) → ℤ)
    (hb : CycleBoxes n N a e) (hc : CycleCuts n N a e) :
    ∃ z : (Fin (n+1) → Bool) → ℤ, (∀ x,0≤z x) ∧
      CycleFits n N a e (fun x => (z x:ℝ)) := by
  let aa (i : ℕ) := a (cyclicVertex n i)
  let ee (i : ℕ) := e (cyclicVertex n i)
  let p := aa 0
  have hed (i : ℕ) (hi : i<n) : Box N (aa i) (aa (i+1)) (ee i) := by
    unfold aa ee
    rw [← cyclicVertex_successor n i (by omega)]
    exact hb _
  have hclose : Box N (aa n) p (ee n) := by
    unfold p aa ee
    rw [← closing_successor n]
    exact hb _
  have hpn : 0≤p ∧ p≤(N:ℤ) := by
    rcases hclose with ⟨h1,h2,h3,h4⟩
    omega
  have hd := disagreement_range _ _ _ _ hclose
  have hv := deltaValid_of_box _ _ _ _ hclose
  have hcut : ∀ c, ParityCost N (disagreement (aa n) p (ee n)::deltaList aa ee n) true c →
      (N:ℤ)≤c := hc
  obtain ⟨hdl,hdu⟩ := (closing_cut_iff_path N (deltaList aa ee n)
    (deltaList_valid N aa ee n hed) _ hd.1 hd.2).mp hcut
  obtain ⟨hL,hU⟩ := range_disagreement_endpoints N p aa ee rfl hpn n hed
  rcases hv with ⟨hv1,hv2,hv3,hv4⟩
  have hyL : (ranges N p aa ee n).1 ≤ ee n := by
    unfold endHi disagreement at *
    omega
  have hyU : ee n ≤ (ranges N p aa ee n).2 := by
    unfold endLo disagreement at *
    omega
  obtain ⟨P,_,hP⟩ := subset_int_card (Finset.univ : Finset (Fin N)) p hpn.1
    (by simpa using hpn.2)
  have hNcard : (Fintype.card (Fin N) : ℤ) = N := by simp
  have h0' : aa 0 = (P.card:ℤ) := hP.symm
  have hne (i : ℕ) (hi : i≤n) :
      (ranges (N:ℤ) p aa ee i).1 ≤ (ranges (N:ℤ) p aa ee i).2 :=
    ranges_nonempty_boxes N p aa ee rfl hpn i (fun j hj => hed j (by omega))
  obtain ⟨C,hC0,hCv,hCe,hCx⟩ := realize_integer_path P aa ee h0' n
    (by rw [hNcard]; exact hed)
    (by rw [hNcard,hP]; exact hne)
    (ee n) (by rw [hNcard,hP]; exact hyL) (by rw [hNcard,hP]; exact hyU)
  refine ⟨columnTable (R:=ℤ) C,columnTable_nonneg C,?_,?_,?_⟩
  · exact columnTable_total C
  · intro v
    rw [columnTable_one]
    exact_mod_cast (show ((C v.val).card:ℤ)=a v from by
      rw [hCv v.val (by have h := v.isLt; omega)]
      simp [aa,cyclicVertex_self])
  · intro v
    have hv := v.isLt
    rw [columnTable_pair11]
    by_cases hlast : v.val=n
    · have he : v=cyclicVertex n n := by
        apply Fin.ext
        rw [cyclicVertex_val n n (by omega),hlast]
      rw [he,closing_successor,cyclicVertex_val n n (by omega),cyclicVertex_val n 0 (by omega),
        hC0,Finset.inter_comm]
      exact_mod_cast hCx
    · have hi : v.val<n := by omega
      have hsucc : (successor n v).val=v.val+1 := cyclicVertex_val n (v.val+1) (by omega)
      rw [hsucc]
      have H := hCe v.val hi
      exact_mod_cast (show ((C v.val∩C (v.val+1)).card:ℤ)=e v from by
        rw [H]
        simp [ee,cyclicVertex_self])

theorem real_cycle_cut_necessity (n N : ℕ) (a e : Fin (n+1) → ℤ)
    (t : (Fin (n+1) → Bool) → ℝ) (ht : ∀ x,0≤t x) (hf : CycleFits n N a e t) :
    CycleBoxes n N a e ∧ CycleCuts n N a e := by
  have hb : CycleBoxes n N a e := by
    intro v
    have H := actual_pair_box t ht v (successor n v)
    rw [hf.1,hf.2.1,hf.2.1,hf.2.2] at H
    apply box_of_real_cast
    push_cast
    exact H
  refine ⟨hb,?_⟩
  let aa (i : ℕ) := a (cyclicVertex n i)
  let ee (i : ℕ) := e (cyclicVertex n i)
  let p := aa 0
  let s (i : ℕ) := pair11Mass t (cyclicVertex n 0) (cyclicVertex n i)
  have h0 : s 0 = (p:ℝ) := by
    unfold s p aa
    rw [pair11_self,hf.2.1]
  have heq (i : ℕ) (hi : i<n) :
      pair11Mass t (cyclicVertex n i) (cyclicVertex n (i+1)) = (ee i:ℝ) := by
    rw [← cyclicVertex_successor n i (by omega)]
    exact hf.2.2 _
  have hstep (i : ℕ) (hi : i<n) : RealStep (N:ℤ) p (aa i) (aa (i+1))
      (ee i) (s i) (s (i+1)) := by
    have H := actual_triple_step t ht (cyclicVertex n 0) (cyclicVertex n i) (cyclicVertex n (i+1))
    rw [hf.1,hf.2.1,hf.2.1,hf.2.1,heq i hi] at H
    push_cast
    exact H
  have hed (i : ℕ) (hi : i<n) : Box N (aa i) (aa (i+1)) (ee i) := by
    unfold aa ee
    rw [← cyclicVertex_successor n i (by omega)]
    exact hb _
  have hclose : Box N (aa n) p (ee n) := by
    unfold p aa ee
    rw [← closing_successor n]
    exact hb _
  have hpn : 0≤p ∧ p≤(N:ℤ) := by
    rcases hclose with ⟨h1,h2,h3,h4⟩
    omega
  have hcloseS : s n = (ee n:ℝ) := by
    unfold s ee
    rw [pair11_symm,← closing_successor n]
    exact hf.2.2 _
  obtain ⟨hL,hU⟩ := ranges_contain_real N p aa ee s h0 n hstep
  rw [hcloseS] at hL hU
  have hyL : (ranges (N:ℤ) p aa ee n).1≤ee n := by exact_mod_cast hL
  have hyU : ee n≤(ranges (N:ℤ) p aa ee n).2 := by exact_mod_cast hU
  obtain ⟨hDL,hDU⟩ := range_disagreement_endpoints N p aa ee rfl hpn n hed
  have l : pathLo N (deltaList aa ee n) ≤ disagreement (aa n) p (ee n) := by
    unfold disagreement
    omega
  have u : disagreement (aa n) p (ee n) ≤ pathHi N (deltaList aa ee n) := by
    unfold disagreement
    omega
  have hR := disagreement_range _ _ _ _ hclose
  exact (closing_cut_iff_path N (deltaList aa ee n) (deltaList_valid N aa ee n hed)
    (disagreement (aa n) p (ee n)) hR.1 hR.2).mpr ⟨l,u⟩

/-- Exact cycle-cut characterization at integer margins: no hidden
cut-polytope sufficiency or normality premise is required. -/
theorem actual_cycle_integer_cut_characterization (n N : ℕ) (a e : Fin (n+1) → ℤ) :
    (CycleBoxes n N a e ∧ CycleCuts n N a e) ↔
      ∃ t : (Fin (n+1) → Bool) → ℝ, (∀ x,0≤t x) ∧ CycleFits n N a e t := by
  constructor
  · rintro ⟨hb,hc⟩
    obtain ⟨z,hz,hzf⟩ := integer_cycle_cut_sufficiency n N a e hb hc
    exact ⟨fun x => (z x:ℝ),fun x => by change (0:ℝ) ≤ (z x:ℝ); exact_mod_cast hz x,hzf⟩
  · rintro ⟨t,ht,hf⟩
    exact real_cycle_cut_necessity n N a e t ht hf


inductive SignedPattern : List ℤ → Bool → ℕ → ℤ → Prop
  | nil : SignedPattern [] false 0 0
  | unmarked {ds : List ℤ} {p : Bool} {k : ℕ} {s : ℤ} (d : ℤ)
      (h : SignedPattern ds p k s) : SignedPattern (d::ds) p k (s-d)
  | marked {ds : List ℤ} {p : Bool} {k : ℕ} {s : ℤ} (d : ℤ)
      (h : SignedPattern ds p k s) : SignedPattern (d::ds) (!p) (k+1) (s+d)

theorem signed_to_cost (N : ℤ) {ds : List ℤ} {p : Bool} {k : ℕ} {s : ℤ}
    (h : SignedPattern ds p k s) : ParityCost N ds p ((k:ℤ)*N-s) := by
  induction h with
  | nil => simp; exact ParityCost.nil
  | @unmarked ds p k s d h ih =>
    convert ParityCost.zero d ih using 1
    ring
  | @marked ds p k s d h ih =>
    convert ParityCost.one d ih using 1
    push_cast
    ring

theorem cost_to_signed (N : ℤ) {ds : List ℤ} {p : Bool} {c : ℤ}
    (h : ParityCost N ds p c) :
    ∃ k : ℕ, ∃ s : ℤ, SignedPattern ds p k s ∧ c=(k:ℤ)*N-s := by
  induction h with
  | nil => exact ⟨0,0,SignedPattern.nil,by simp⟩
  | @zero ds p c d h ih =>
    obtain ⟨k,s,hs,hc⟩ := ih
    refine ⟨k,s-d,SignedPattern.unmarked d hs,?_⟩
    rw [hc]
    ring
  | @one ds p c d h ih =>
    obtain ⟨k,s,hs,hc⟩ := ih
    refine ⟨k+1,s+d,SignedPattern.marked d hs,?_⟩
    rw [hc]
    push_cast
    ring

theorem signed_mark_count {ds : List ℤ} {p : Bool} {k : ℕ} {s : ℤ}
    (h : SignedPattern ds p k s) :
    k ≤ ds.length ∧ (p=true ↔ k%2=1) := by
  induction h with
  | nil => simp
  | @unmarked ds p k s d h ih => simp [ih.2]; omega
  | @marked ds p k s d h ih =>
    rcases ih with ⟨hk,hp⟩
    simp only [List.length_cons]
    constructor
    · omega
    · cases p <;> simp at hp ⊢ <;> omega

theorem signed_scale_forward (D : ℤ) {ds : List ℤ} {p : Bool} {k : ℕ} {s : ℤ}
    (h : SignedPattern ds p k s) :
    SignedPattern (ds.map (fun d=>D*d)) p k (D*s) := by
  induction h with
  | nil => simp; exact SignedPattern.nil
  | @unmarked ds p k s d h ih =>
    simp only [List.map_cons]
    rw [mul_sub]
    exact SignedPattern.unmarked (D*d) ih
  | @marked ds p k s d h ih =>
    simp only [List.map_cons]
    rw [mul_add]
    exact SignedPattern.marked (D*d) ih

theorem signed_scale_backward (D : ℤ) (ds : List ℤ) (p : Bool) (k : ℕ) (s : ℤ)
    (h : SignedPattern (ds.map (fun d=>D*d)) p k s) :
    ∃ u : ℤ, SignedPattern ds p k u ∧ s=D*u := by
  induction ds generalizing p k s with
  | nil => cases h; exact ⟨0,SignedPattern.nil,by simp⟩
  | cons d ds ih =>
    cases h with
    | unmarked _ h' =>
      obtain ⟨u,hu,hue⟩ := ih _ _ _ h'
      refine ⟨u-d,SignedPattern.unmarked d hu,?_⟩
      rw [hue,mul_sub]
    | marked _ h' =>
      obtain ⟨u,hu,hue⟩ := ih _ _ _ h'
      refine ⟨u+d,SignedPattern.marked d hu,?_⟩
      rw [hue,mul_add]

theorem signed_cut_iff (N : ℤ) (ds : List ℤ) :
    (∀ c, ParityCost N ds true c → N≤c) ↔
      ∀ k s, SignedPattern ds true k s → s≤((k:ℤ)-1)*N := by
  constructor
  · intro h k s hs
    have H := h _ (signed_to_cost N hs)
    linarith
  · intro h c hc
    obtain ⟨k,s,hs,hc'⟩ := cost_to_signed N hc
    have H := h k s hs
    linarith

def terms : List ℤ → List (Bool × ℕ × ℤ)
  | [] => [(false,0,0)]
  | d::ds =>
      (terms ds).map (fun z => (z.1,z.2.1,z.2.2-d)) ++
      (terms ds).map (fun z => (!z.1,z.2.1+1,z.2.2+d))

theorem term_mem_iff (ds : List ℤ) (p : Bool) (k : ℕ) (s : ℤ) :
    (p,k,s) ∈ terms ds ↔ SignedPattern ds p k s := by
  induction ds generalizing p k s with
  | nil =>
    simp only [terms,List.mem_singleton]
    constructor
    · intro h
      cases h
      exact SignedPattern.nil
    · intro h
      cases h
      rfl
  | cons d ds ih =>
    simp only [terms,List.mem_append,List.mem_map]
    constructor
    · rintro (⟨⟨p',k',s'⟩,hm,he⟩|⟨⟨p',k',s'⟩,hm,he⟩)
      · have h := (ih p' k' s').mp hm
        cases he
        exact SignedPattern.unmarked d h
      · have h := (ih p' k' s').mp hm
        cases he
        exact SignedPattern.marked d h
    · intro h
      cases h with
      | unmarked _ h => exact Or.inl ⟨_,(ih _ _ _).mpr h,rfl⟩
      | marked _ h => exact Or.inr ⟨_,(ih _ _ _).mpr h,rfl⟩

theorem deltaList_scale (D : ℤ) (a e : ℕ→ℤ) (i : ℕ) :
    deltaList (fun j=>D*a j) (fun j=>D*e j) i =
      (deltaList a e i).map (fun d=>D*d) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [deltaList,List.map_cons,ih,disagreement]
    congr 1
    ring

theorem cycleDeltas_scale (D : ℤ) (n : ℕ) (a e : Fin (n+1)→ℤ) :
    cycleDeltas n (fun v=>D*a v) (fun v=>D*e v) =
      (cycleDeltas n a e).map (fun d=>D*d) := by
  simp only [cycleDeltas,List.map_cons]
  rw [deltaList_scale]
  congr 1
  unfold disagreement
  ring

#print axioms minCost_threshold
#print axioms closing_cut_iff_path
#print axioms lower_clip
#print axioms upper_clip
#print axioms range_disagreement_endpoints
#print axioms ranges_nonempty_boxes
#print axioms integer_cycle_cut_sufficiency
#print axioms real_cycle_cut_necessity
#print axioms actual_cycle_integer_cut_characterization
#print axioms signed_to_cost
#print axioms cost_to_signed
#print axioms signed_mark_count
#print axioms signed_scale_backward
#print axioms signed_cut_iff
#print axioms term_mem_iff
#print axioms cycleDeltas_scale

end D5.S3.Combinatorics.Probability.GraphicalModels.BinaryPairwiseCycleCut
