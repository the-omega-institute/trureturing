/- GID: D5/S3/Observer/Conditioning/ParitySmallNoisePhaseDiagram
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/ParitySmallNoisePhaseDiagram
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exactly four closed phase neighbourhoods admit a thirty-sixth noisy six-bit parity match at small tolerance, with total angular length twenty times the tolerance. -/
import D5.S3.Observer.Conditioning.HalfTurnParityAntichains
import D5.S3.Observer.Conditioning.QuarterTurnParityNoise
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real

noncomputable section
namespace D5.S3.Observer.Conditioning.ParitySmallNoisePhaseDiagram
open NonwrappingCubePhaseFits Set MeasureTheory Function

private def value (a : Word 6) : ℤ := (a.card%2:ℕ)

/-- The actual number of parity addresses inside a closed circle-error window. -/
def score (x r : ℝ) (a : Phase) (e : Fin 6 → Phase) :=
  HalfTurnParityAntichains.observed ⟨x,r,a,e⟩

private theorem digit_eq (w : Word 6) : (if decide (w.card%2=1) then (1:ℤ) else 0)=value w := by
  have bounds := Nat.mod_lt w.card (by decide : 0<2)
  by_cases h : w.card%2=1
  · simp [value,h]
  · have zero : w.card%2=0 := by omega
    simp [value,zero]

private theorem count (x r : ℝ) (a : Phase) (e : Fin 6 → Phase) :
    score x r a e = (Finset.univ.filter fun w : Word 6 =>
      ‖a+(∑ i∈w,e i)-value w • (x:Phase)‖≤r).card := by
  classical
  change (Finset.univ.filter fun w : Word 6 =>
    ‖a+(∑ i∈w,e i)-(if decide (w.card%2=1) then (1:ℤ) else 0) • (x:Phase)‖≤r).card=_
  simp_rw [digit_eq]

private def half : Phase := ((1/2 : ℝ) : Phase)

private theorem parity_shift (w : Word 6) : w.card • half = value w • half := by
  have two : (2:ℕ) • half=0 := by
    change (2:ℕ) • (((1/2:ℝ)):Phase)=0
    rw [← AddCircle.coe_nsmul,nsmul_eq_mul]
    norm_num [AddCircle.coe_period]
  have n := Nat.mod_add_div w.card 2
  calc
    w.card • half = ((w.card%2)+2*(w.card/2)) • half := by rw [n]
    _ = (w.card%2) • half := by rw [add_nsmul,mul_nsmul,two,nsmul_zero,add_zero]
    _ = _ := by rw [value, natCast_zsmul]

private theorem shift_score (x r : ℝ) (a : Phase) (e : Fin 6 → Phase) :
    score (x+1/2) r a (fun i => e i+half) = score x r a e := by
  rw [count,count]
  congr 1
  ext w
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.sum_add_distrib,Finset.sum_const,
    parity_shift,AddCircle.coe_add,zsmul_add]
  have eq : ((1/2 : ℝ) : Phase) = half := rfl
  rw [eq]
  abel

private theorem reflected_score (x r : ℝ) (a : Phase) (e : Fin 6 → Phase) :
    score (-x) r (-a) (fun i => -e i) = score x r a e := by
  rw [count,count]
  congr 1
  ext w
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.sum_neg_distrib,AddCircle.coe_neg,smul_neg]
  have eq : -a + -(∑ i∈w,e i) - -(value w • (x:Phase)) = -(a+(∑ i∈w,e i)-value w • (x:Phase)) := by abel
  rw [eq,norm_neg]

/-- Phases at which some offset and six independent increments achieve at least 36 matches. -/
def succeeds (x r : ℝ) : Prop := ∃ a e, 36 ≤ score x r a e

private theorem shifted (x r : ℝ) : succeeds (x+1/2) r ↔ succeeds x r := by
  constructor
  · rintro ⟨a,e,hit⟩
    refine ⟨a,fun i => e i-half,?_⟩
    have eq := shift_score x r a (fun i => e i-half)
    rw [← eq]
    simpa using hit
  · rintro ⟨a,e,hit⟩
    exact ⟨a,fun i => e i+half,(shift_score x r a e).symm ▸ hit⟩

private theorem reflected (x r : ℝ) : succeeds (-x) r ↔ succeeds x r := by
  constructor
  · rintro ⟨a,e,hit⟩
    refine ⟨-a,fun i => -e i,?_⟩
    have eq := reflected_score (-x) r a e
    simp only [neg_neg] at eq
    rw [eq]
    exact hit
  · rintro ⟨a,e,hit⟩
    exact ⟨-a,fun i => -e i,(reflected_score x r a e).symm ▸ hit⟩

private theorem folded (x r : ℝ) (lo : 0≤x) (hi : x≤1/4) (rr : 0≤r) (small : r<1/26) :
    succeeds x r ↔ x≤3*r ∨ 1/4-x≤2*r := by
  constructor
  · rintro ⟨a,e,hit⟩
    by_cases short : x≤3/22
    · have law := (HalfTurnParityAntichains.half_turn_noise_threshold ⟨x,r,a,e⟩).1 lo short
      have low : x/3≤r := law.1 hit
      exact Or.inl (by linarith)
    · by_cases early : x≤1/6
      · have below : r < max ((1-4*x)/10) (min (2*x) (1-4*x)/8) := by
          rw [min_eq_left (by linarith)]
          by_cases left : x≤2/13
          · exact lt_max_of_lt_left (by linarith)
          · exact lt_max_of_lt_right (by linarith)
        have cap := ((HalfTurnParityAntichains.half_turn_noise_threshold ⟨x,r,a,e⟩).2.2.2.2.1
          (le_of_not_ge short) (by change x≤1/5; linarith)).1 below
        change score x r a e ≤ 35 at cap
        omega
      · by_cases middle : x≤1/5
        · have lower := ((HalfTurnParityAntichains.half_turn_noise_threshold ⟨x,r,a,e⟩).2.2.2.2.2.1
            (le_of_not_ge early) middle).1 hit
          change (1-4*x)/8≤r at lower
          exact Or.inr (by linarith)
        · have lower := (QuarterTurnParityNoise.parity_noise_threshold ⟨x,r,a,e⟩
            (le_of_not_ge middle) (by change x≤2/7; linarith) rr).1 hit
          change |4*x-1|/8≤r at lower
          rw [abs_of_nonpos (by linarith)] at lower
          exact Or.inr (by linarith)
  · rintro (near|near)
    · have short : x≤3/22 := by linarith
      let p := HalfTurnParityAntichains.thirdFit x r
      have law := (HalfTurnParityAntichains.half_turn_noise_threshold p).1 lo short
      exact ⟨p.origin,p.increments,law.2 (by change x/3≤r; linarith)⟩
    · let p := QuarterTurnParityNoise.quarterFit x r
      refine ⟨p.origin,p.increments,?_⟩
      by_cases middle : x≤1/5
      · have law := ((HalfTurnParityAntichains.half_turn_noise_threshold p).2.2.2.2.2.1
          (by change 1/6≤x; linarith) middle).2
        exact law (by change (1-4*x)/8≤r; linarith)
      · have law := (QuarterTurnParityNoise.parity_noise_threshold p (le_of_not_ge middle)
          (by change x≤2/7; linarith) rr).2
        apply law
        change |4*x-1|/8≤r
        rw [abs_of_nonpos (by linarith)]
        linarith


/-- The two half-turn and two odd-quarter neighbourhoods in the unit interval. -/
def bands (r x : ℝ) : Prop :=
  x≤3*r ∨ 1/4-2*r≤x ∧ x≤1/4+2*r ∨ 1/2-3*r≤x ∧ x≤1/2+3*r ∨
    3/4-2*r≤x ∧ x≤3/4+2*r ∨ 1-3*r≤x

private theorem classification (x r : ℝ) (xlo : 0≤x) (xhi : x≤1) (rr : 0≤r) (small : r<1/26) :
    succeeds x r ↔ bands r x := by
  unfold bands
  by_cases first : x≤1/4
  · rw [folded x r xlo first rr small]
    grind
  by_cases second : x≤1/2
  · have move : succeeds x r ↔ succeeds (1/2-x) r := by
      rw [show x= -((1/2)-x)+1/2 by ring] at ⊢
      simp only [shifted,reflected]
      ring_nf
    rw [move,folded (1/2-x) r (by linarith) (by linarith) rr small]
    grind
  by_cases third : x≤3/4
  · have move : succeeds x r ↔ succeeds (x-1/2) r := by
      convert shifted (x-1/2) r using 1; ring_nf
    rw [move,folded (x-1/2) r (by linarith) (by linarith) rr small]
    grind
  · have move : succeeds x r ↔ succeeds (1-x) r := by
      calc
        succeeds x r ↔ succeeds ((x-1/2)+1/2) r := by rw [sub_add_cancel]
        _ ↔ succeeds (x-1/2) r := shifted _ _
        _ ↔ succeeds ((x-1)+1/2) r := by ring_nf
        _ ↔ succeeds (x-1) r := shifted _ _
        _ ↔ succeeds (-(x-1)) r := (reflected _ _).symm
        _ ↔ succeeds (1-x) r := by ring_nf
    rw [move,folded (1-x) r (by linarith) (by linarith) rr small]
    grind

private def left (r : ℝ) : Fin 5 → ℝ := ![0,1/4-2*r,1/2-3*r,3/4-2*r,1-3*r]
private def right (r : ℝ) : Fin 5 → ℝ := ![3*r,1/4+2*r,1/2+3*r,3/4+2*r,1]
private def cell (r : ℝ) (i : Fin 5) := Icc (left r i) (right r i)

/-- Successful contrasts with their canonical representatives in one full turn. -/
def region (r : ℝ) := {x : ℝ | x∈Icc 0 1 ∧ succeeds x r}

private theorem cells (r : ℝ) (rr : 0≤r) (small : r<1/26) : region r = ⋃ i : Fin 5, cell r i := by
  ext x
  change (x∈Icc 0 1 ∧ succeeds x r) ↔ _
  simp only [mem_iUnion]
  constructor
  · rintro ⟨⟨lo,hi⟩,hit⟩
    rcases (classification x r lo hi rr small).mp hit with h|h|h|h|h
    · exact ⟨0,lo,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h,hi⟩
  · rintro ⟨i,hi⟩
    have inside (j : Fin 5) : 0≤left r j ∧ right r j≤1 := by
      fin_cases j <;> simp [left,right] <;> grind
    obtain ⟨lo,up⟩ := inside i
    obtain ⟨a,b⟩ := hi
    refine ⟨⟨lo.trans a,b.trans up⟩,(classification x r (lo.trans a) (b.trans up) rr small).mpr ?_⟩
    fin_cases i
    · exact Or.inl b
    · exact Or.inr (Or.inl ⟨a,b⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a,b⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a,b⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr a)))

private theorem length (r : ℝ) (rr : 0≤r) (small : r<1/26) :
    volume (region r) = ENNReal.ofReal (20*r) := by
  rw [cells r rr small]
  have dis : Pairwise (Disjoint on cell r) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,b⟩ := hx
    obtain ⟨c,d⟩ := hy
    fin_cases i <;> fin_cases j <;> first | exact ne rfl | (simp [left,right] at a b c d; linarith)
  rw [measure_iUnion dis (fun _ => measurableSet_Icc),tsum_fintype]
  have len (i : Fin 5) : 0 ≤ right r i-left r i := by
    fin_cases i <;> simp [left,right] <;> linarith
  simp only [cell,Real.volume_Icc]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => len i)]
  congr 1
  simp [Fin.sum_univ_succ,left,right]
  ring

/-- The membership test and the Lebesgue measure of the same successful phase region. -/
def diagramLaw (s : Set ℝ) (r : ℝ) : Prop :=
  (∀ x : ℝ, x∈s ↔ x∈Icc (0:ℝ) 1 ∧ bands r x) ∧ volume s=ENNReal.ofReal (20*r)

/-- In one turn the small-noise event is exactly the four closed neighbourhoods, of total
Lebesgue length 20r, including the zero-noise endpoint. -/
theorem parity_phase_diagram (r : ℝ) (rr : 0≤r) (small : r<1/26) : diagramLaw (region r) r := by
  refine ⟨fun x => ?_,length r rr small⟩
  change (x∈Icc (0:ℝ) 1 ∧ succeeds x r) ↔ _
  constructor <;> rintro ⟨hx,yes⟩
  · exact ⟨hx,(classification x r hx.1 hx.2 rr small).mp yes⟩
  · exact ⟨hx,(classification x r hx.1 hx.2 rr small).mpr yes⟩

end D5.S3.Observer.Conditioning.ParitySmallNoisePhaseDiagram
