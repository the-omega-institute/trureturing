/- GID: D5/S3/Observer/Conditioning/FourMultiplePhaseClearance
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/FourMultiplePhaseClearance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The starting phases whose entire forward segment clears every integer for four multiples have an explicit three-cell length formula and a two-piece zero-displacement value. -/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Observer.Conditioning.FourMultiplePhaseClearance
open Set MeasureTheory
open scoped NNReal

/-- All four multiples remain farther than the tolerance from every integer. -/
def clears (t x : ℝ) : Prop :=
  ∀ k : ℤ, 1 ≤ k → k ≤ 4 → ∀ j : ℤ, t < |(k : ℝ)*x-j|

/-- The surviving phases in one turn with tolerance t. -/
def surviving (t : ℝ) : Set ℝ := {x | x ∈ Icc 0 1 ∧ clears t x}

private structure Cell where
  a : ℤ
  q : ℤ
  b : ℤ
  r : ℤ

private def cells : Fin 6 → Cell := ![
  ⟨0,1,1,4⟩, ⟨1,4,1,3⟩, ⟨1,3,1,2⟩,
  ⟨1,2,2,3⟩, ⟨2,3,3,4⟩, ⟨3,4,1,1⟩]

private def left (c : Cell) (t : ℝ) := ((c.a : ℝ)+t)/c.q
private def right (c : Cell) (t : ℝ) := ((c.b : ℝ)-t)/c.r
private def window (i : Fin 6) (t : ℝ) := Ioo (left (cells i) t) (right (cells i) t)

private theorem cellFacts (i : Fin 6) :
    let c := cells i
    1≤c.q ∧ c.q≤4 ∧ 1≤c.r ∧ c.r≤4 ∧ 4<c.q+c.r ∧ c.q*c.b-c.r*c.a=1 := by
  revert i
  decide +kernel

private theorem local_survival (i : Fin 6) (t x : ℝ) (ht : 0≤t)
    (bounds : x ∈ Icc (left (cells i) 0) (right (cells i) 0)) :
    clears t x ↔ x ∈ window i t := by
  let c := cells i
  obtain ⟨qpos,qcap,rpos,rcap,wide,det⟩ := cellFacts i
  change 1≤c.q at qpos
  change c.q≤4 at qcap
  change 1≤c.r at rpos
  change c.r≤4 at rcap
  change 4<c.q+c.r at wide
  change c.q*c.b-c.r*c.a=1 at det
  have hq : 0<(c.q:ℝ) := by exact_mod_cast (show 0<c.q by omega)
  have hr : 0<(c.r:ℝ) := by exact_mod_cast (show 0<c.r by omega)
  change ((c.a:ℝ)+0)/c.q ≤ x ∧ x ≤ ((c.b:ℝ)-0)/c.r at bounds
  have lo := (div_le_iff₀ hq).1 bounds.1
  have hi := (le_div_iff₀ hr).1 bounds.2
  change clears t x ↔ ((c.a:ℝ)+t)/c.q < x ∧ x < ((c.b:ℝ)-t)/c.r
  rw [div_lt_iff₀ hq,lt_div_iff₀ hr]
  constructor
  · intro hit
    have hl := hit c.q qpos qcap c.a
    have hh := hit c.r rpos rcap c.b
    rw [abs_of_nonneg (by linarith [mul_comm x (c.q:ℝ)])] at hl
    rw [abs_of_nonpos (by linarith [mul_comm x (c.r:ℝ)])] at hh
    constructor <;> linarith [mul_comm x (c.q:ℝ),mul_comm x (c.r:ℝ)]
  · rintro ⟨hl,hh⟩ k hk hk' j
    let u := c.b*k-c.r*j
    let v := c.q*j-c.a*k
    have kId : u*c.q+v*c.r=k := by dsimp [u,v]; linear_combination k*det
    have jId : u*c.a+v*c.b=j := by dsimp [u,v]; linear_combination j*det
    have signs : (1≤u ∧ v≤0) ∨ (1≤v ∧ u≤0) := by
      by_cases up : 0<u
      · left
        refine ⟨up,?_⟩
        by_contra! vp
        have uq : c.q ≤ u*c.q := by nlinarith [mul_nonneg (show 0≤u-1 by omega) (show 0≤c.q by omega)]
        have vr : c.r ≤ v*c.r := by nlinarith [mul_nonneg (show 0≤v-1 by omega) (show 0≤c.r by omega)]
        omega
      · right
        refine ⟨?_,by omega⟩
        by_contra! vn
        have un : u*c.q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        have vr : v*c.r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        omega
    have kReal : (u:ℝ)*c.q+(v:ℝ)*c.r=k := by exact_mod_cast kId
    have jReal : (u:ℝ)*c.a+(v:ℝ)*c.b=j := by exact_mod_cast jId
    let L := (c.q:ℝ)*x-c.a
    let R := (c.b:ℝ)-(c.r:ℝ)*x
    have hL : t<L := by dsimp [L]; linarith [mul_comm x (c.q:ℝ)]
    have hR : t<R := by dsimp [R]; linarith [mul_comm x (c.r:ℝ)]
    have eq : (k:ℝ)*x-j=(u:ℝ)*L-(v:ℝ)*R := by
      dsimp [L,R]
      linear_combination -(x*kReal)+jReal
    rw [eq,lt_abs]
    rcases signs with ⟨up,vn⟩|⟨vp,un⟩
    · left
      have ur : 1≤(u:ℝ) := by exact_mod_cast up
      have vr : (v:ℝ)≤0 := by exact_mod_cast vn
      nlinarith [mul_nonneg (sub_nonneg.mpr ur) (show 0≤L by linarith),
        mul_nonpos_of_nonpos_of_nonneg vr (show 0≤R by linarith)]
    · right
      have ur : (u:ℝ)≤0 := by exact_mod_cast un
      have vr : 1≤(v:ℝ) := by exact_mod_cast vp
      nlinarith [mul_nonneg (sub_nonneg.mpr vr) (show 0≤R by linarith),
        mul_nonpos_of_nonpos_of_nonneg ur (show 0≤L by linarith)]

private theorem cover (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ i : Fin 6, x ∈ Icc (left (cells i) 0) (right (cells i) 0) := by
  obtain ⟨hx,hy⟩ := hx
  by_cases a : x≤1/4
  · exact ⟨0,by norm_num [left,right,cells]; constructor <;> linarith⟩
  by_cases b : x≤1/3
  · exact ⟨1,by norm_num [left,right,cells]; constructor <;> linarith⟩
  by_cases c : x≤1/2
  · exact ⟨2,by norm_num [left,right,cells]; constructor <;> linarith⟩
  by_cases d : x≤2/3
  · exact ⟨3,by norm_num [left,right,cells]; constructor <;> linarith⟩
  by_cases e : x≤3/4
  · exact ⟨4,by norm_num [left,right,cells]; constructor <;> linarith⟩
  exact ⟨5,by norm_num [left,right,cells]; constructor <;> linarith⟩

private theorem window_bounds (i : Fin 6) (t x : ℝ) (ht : 0≤t) (hx : x∈window i t) :
    x∈Icc (left (cells i) 0) (right (cells i) 0) ∧ x∈Icc (0:ℝ) 1 := by
  fin_cases i <;> norm_num [window,left,right,cells,Set.mem_Ioo,Set.mem_Icc] at hx ⊢ <;>
    rcases hx with ⟨lo,hi⟩ <;> constructor <;> constructor <;> linarith

private theorem good_set (t : ℝ) (ht : 0≤t) : surviving t = ⋃ i, window i t := by
  ext x
  constructor
  · rintro ⟨hx,pass⟩
    obtain ⟨i,hi⟩ := cover x hx
    exact mem_iUnion.mpr ⟨i,(local_survival i t x ht hi).1 pass⟩
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    obtain ⟨inCell,inUnit⟩ := window_bounds i t x ht hi
    exact ⟨inUnit,(local_survival i t x ht inCell).2 hi⟩

private theorem separate (t : ℝ) (ht : 0≤t) :
    Pairwise (Function.onFun Disjoint (fun i => window i t)) := by
  intro i j ne
  apply Set.disjoint_left.mpr
  intro x hx hy
  fin_cases i <;> fin_cases j <;> first
    | exact ne rfl
    | norm_num [window,left,right,cells,Set.mem_Ioo] at hx hy
      rcases hx with ⟨lo,hi⟩
      rcases hy with ⟨lo',hi'⟩
      linarith

/-- Starting phases for which every point of a forward segment in one turn clears the four tests. -/
def swept (t d : ℝ) : Set ℝ := {x | ∀ y ∈ Icc x (x+d), y∈surviving t}

private def narrowed (i : Fin 6) (t d : ℝ) :=
  Ioo (left (cells i) t) (right (cells i) t-d)

private theorem right_blocked (i : Fin 6) (t : ℝ) (ht : 0≤t) :
    ¬clears t (right (cells i) 0) := by
  intro h
  obtain ⟨_,_,hp,hcap,_,_⟩ := cellFacts i
  have test := h (cells i).r hp hcap (cells i).b
  have pos : (0:ℝ)<(cells i).r := by exact_mod_cast (show 0<(cells i).r by omega)
  have cancel : ((cells i).r:ℝ)*right (cells i) 0-(cells i).b=0 := by
    dsimp [right]
    field_simp
    ring
  rw [cancel,abs_zero] at test
  linarith

private theorem swept_set (t d : ℝ) (ht : 0≤t) (hd : 0≤d) :
    swept t d = ⋃ i, narrowed i t d := by
  ext x
  constructor
  · intro allpass
    have start := allpass x ⟨le_rfl,by linarith⟩
    obtain ⟨i,old⟩ := cover x start.1
    have hi := (local_survival i t x ht old).1 start.2
    have before : x+d < right (cells i) 0 := by
      by_contra! overshoots
      have stop := allpass (right (cells i) 0) ⟨old.2,overshoots⟩
      exact right_blocked i t ht stop.2
    have atEnd := allpass (x+d) ⟨by linarith,le_rfl⟩
    have endCell : x+d ∈ Icc (left (cells i) 0) (right (cells i) 0) :=
      ⟨by linarith [old.1],before.le⟩
    have hj := (local_survival i t (x+d) ht endCell).1 atEnd.2
    exact mem_iUnion.mpr ⟨i,hi.1,by linarith [hj.2]⟩
  · intro keep
    obtain ⟨i,hi⟩ := mem_iUnion.mp keep
    rintro y ⟨hxy,hy⟩
    apply (Set.ext_iff.mp (good_set t ht) y).mpr
    exact mem_iUnion.mpr ⟨i,lt_of_lt_of_le hi.1 hxy,by linarith [hi.2]⟩

private theorem narrowed_subset (i : Fin 6) (t d : ℝ) (hd : 0≤d) :
    narrowed i t d ⊆ window i t := by
  rintro x ⟨lo,hi⟩
  exact ⟨lo,by linarith⟩

/-- Nonnegative tolerance and forward displacement, both measured in turns. -/
structure Scan where
  tolerance : ℝ≥0
  displacement : ℝ≥0

/-- Length of the starting phases for which the whole scan passes. -/
def observed (s : Scan) : ℝ := volume.real (swept s.tolerance s.displacement)

/-- Total length of starting phases surviving every intermediate displacement, together
with the zero-displacement length of the original clearance test at this tolerance. -/
theorem clearance_volume (s : Scan) :
    observed s = 2*(max ((1-5*(s.tolerance:ℝ))/4-s.displacement) 0 +
                    max ((1-7*(s.tolerance:ℝ))/12-s.displacement) 0 +
                    max ((1-5*(s.tolerance:ℝ))/6-s.displacement) 0) ∧
    volume.real (surviving s.tolerance) =
      5/6 * max (1-5*(s.tolerance:ℝ)) 0 + 1/6 * max (1-7*(s.tolerance:ℝ)) 0 := by
  let t : ℝ := s.tolerance
  let d : ℝ := s.displacement
  have ht : 0≤t := s.tolerance.2
  have hd : 0≤d := s.displacement.2
  constructor
  · change volume.real (swept t d)=_
    have disjoint : Pairwise (Function.onFun Disjoint (fun i => narrowed i t d)) := by
      intro i j ne
      exact (separate t ht ne).mono (narrowed_subset i t d hd) (narrowed_subset j t d hd)
    rw [swept_set t d ht hd,measureReal_iUnion_fintype disjoint (fun _ => measurableSet_Ioo)
      (fun _ => measure_Ioo_lt_top.ne)]
    simp only [narrowed,Real.volume_real_Ioo,Fin.sum_univ_succ]
    norm_num [left,right,cells]
    change _ = 2*(max ((1-5*t)/4-d) 0 + max ((1-7*t)/12-d) 0 + max ((1-5*t)/6-d) 0)
    ring_nf
  · change volume.real (surviving t)=_
    rw [good_set t ht,measureReal_iUnion_fintype (separate t ht) (fun _ => measurableSet_Ioo)
      (fun _ => measure_Ioo_lt_top.ne)]
    simp only [window,Real.volume_real_Ioo,Fin.sum_univ_succ]
    norm_num [left,right,cells]
    change _ = 5/6 * max (1-5*t) 0 + 1/6 * max (1-7*t) 0
    by_cases a : 5*t≤1 <;> by_cases b : 7*t≤1 <;>
      (repeat' first | rw [max_eq_left (by linarith)] | rw [max_eq_right (by linarith)]) <;> ring

end D5.S3.Observer.Conditioning.FourMultiplePhaseClearance
