/- GID: D5/S3/Geometry/AngularReadouts/SectionRayBands
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SectionRayBands
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sparse observation endpoints partition a bounded start range without multiplicities. Nine residue sums per interval give the exact weighted total without expanding the frame count. -/
import D5.S3.Geometry.AngularReadouts.SectionRayWeights

namespace D5.S3.Geometry.AngularReadouts.SectionRayBands
open UnitWidthDecision (cuts)
open WidthTwoDecision WidthTwoFrames SectionRayWeights
open IntervalSlotReader SparseSlotOrientations IntervalTape
set_option autoImplicit false

def starts (js : List ℕ) (N : ℕ) := (cuts js).toFinset.filter (·<N)

private def later (cs : Finset ℕ) (N b : ℕ) := insert N (cs.filter (b<·))
def stop (cs : Finset ℕ) (N b : ℕ) := (later cs N b).min' ⟨N,Finset.mem_insert_self ..⟩

private theorem stop_le (cs : Finset ℕ) (N b : ℕ) : stop cs N b≤N :=
  Finset.min'_le _ _ (Finset.mem_insert_self ..)

private theorem separated {cs : Finset ℕ} {N b j : ℕ} (member : j∈cs) (after : b<j) :
    stop cs N b≤j := Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨member,after⟩))

theorem cell (js : List ℕ) (N k : ℕ) (lt : k<N) :
    ∃! b, b∈starts js N ∧ b≤k ∧ k<stop (starts js N) N b := by
  let cs := starts js N
  let low := cs.filter (·≤k)
  have nz : low.Nonempty := ⟨0,by simp [low,cs,starts,cuts,show 0<N by omega]⟩
  let b := low.max' nz
  obtain ⟨hb,bk⟩ := Finset.mem_filter.mp (Finset.max'_mem low nz)
  refine ⟨b,⟨hb,bk,?_⟩,fun d hd => ?_⟩
  · change k+1≤(later cs N b).min' _
    apply Finset.le_min'
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact lt
    · obtain ⟨mem,after⟩ := Finset.mem_filter.mp hj
      by_contra! bad
      have bound : j≤b := Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨mem,by omega⟩)
      omega
  · obtain ⟨mem,lo,hi⟩ := hd
    change k<stop cs N d at hi
    have db : d≤b := Finset.le_max' low d (Finset.mem_filter.mpr ⟨mem,lo⟩)
    by_contra ne
    have := separated (N:=N) hb (show d<b by omega)
    omega

theorem intervals {R : Type*} [AddCommMonoid R] (js : List ℕ) (N : ℕ) (f : ℕ → R) :
    (∑ b ∈ starts js N, ∑ k ∈ Finset.Ico b (stop (starts js N) N b), f k) =
      ∑ k ∈ Finset.range N, f k := by
  let cs := starts js N
  rw [Finset.sum_sigma']
  apply Finset.sum_bij (fun x _ => x.2)
  · rintro ⟨b,k⟩ hx
    obtain ⟨_,_,hi⟩ := Finset.mem_sigma.mp hx |>.imp_right Finset.mem_Ico.mp
    exact Finset.mem_range.mpr (hi.trans_le (stop_le cs N b))
  · rintro ⟨b,k⟩ hx ⟨d,l⟩ hy eq
    change k=l at eq
    subst l
    obtain ⟨hb,bk,ks⟩ := (Finset.mem_sigma.mp hx).imp_right Finset.mem_Ico.mp
    obtain ⟨hd,dk,kt⟩ := (Finset.mem_sigma.mp hy).imp_right Finset.mem_Ico.mp
    dsimp only at hb bk ks hd dk kt
    have same : b=d := by
      rcases lt_trichotomy b d with lt|e|gt
      · have := separated (N:=N) hd lt; omega
      · exact e
      · have := separated (N:=N) hb gt; omega
    subst d
    rfl
  · intro k hk
    obtain ⟨b,⟨hb,bk,hi⟩,_⟩ := cell js N k (Finset.mem_range.mp hk)
    exact ⟨⟨b,k⟩,Finset.mem_sigma.mpr ⟨hb,Finset.mem_Ico.mpr ⟨bk,hi⟩⟩,rfl⟩
  · intros; rfl

/-- Number of offsets d+9i strictly below the length of the interval. -/
def terms (b e d : ℕ) := (e-b+8-d)/9

theorem inside_terms {b e d i : ℕ} (hd : d<9) (hi : i<terms b e d) : b+d+9*i<e := by
  unfold terms at hi
  omega

theorem residues {R : Type*} [AddCommMonoid R] (b e : ℕ) (f : ℕ → R) :
    (∑ d ∈ Finset.range 9, ∑ i ∈ Finset.range (terms b e d), f (b+d+9*i)) =
      ∑ k ∈ Finset.Ico b e, f k := by
  rw [Finset.sum_sigma']
  apply Finset.sum_bij (fun x _ => b+x.1+9*x.2)
  · rintro ⟨d,i⟩ hx
    obtain ⟨hd,hi⟩ := Finset.mem_sigma.mp hx
    dsimp only at hd hi ⊢
    simp only [Finset.mem_range] at hd hi
    exact Finset.mem_Ico.mpr ⟨by omega,inside_terms hd hi⟩
  · rintro ⟨d,i⟩ hx ⟨r,j⟩ hy eq
    have hd := Finset.mem_range.mp (Finset.mem_sigma.mp hx).1
    have hr := Finset.mem_range.mp (Finset.mem_sigma.mp hy).1
    change d<9 at hd
    change r<9 at hr
    change b+d+9*i=b+r+9*j at eq
    have h : d=r := by omega
    have g : i=j := by omega
    subst r; subst j; rfl
  · intro k hk
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hk
    refine ⟨⟨(k-b)%9,(k-b)/9⟩,Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩,by dsimp only; omega⟩
    apply Finset.mem_range.mpr
    dsimp only [terms]
    omega
  · intros; rfl

theorem comparisons (js : List ℕ) (N b u v : ℕ) (hu : b≤u) (uv : u≤v)
    (end_ : v<stop (starts js N) N b) : ∀ j∈js, (j<u ↔ j<v) ∧ (j≤u ↔ j≤v) := by
  intro j hj
  have gap (z : ℕ) (hz : z∈[j,j+1]) : z≤b ∨ v<z := by
    by_contra! bad
    have zn : z<N := by have := stop_le (starts js N) N b; omega
    have mem : z∈starts js N := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
      (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j,hj,hz⟩)),zn⟩
    have := separated (N:=N) mem bad.1
    omega
  have := gap j (by simp)
  have := gap (j+1) (by simp)
  omega

variable {R : Type*} [CommSemiring R] {n : ℕ}

private theorem binary_power (x : R) (e : ℕ) : npowBinRec e x=x^e := by
  induction e with
  | zero => simp [npowBinRec_zero]
  | succ e ih => rw [npowBinRec_succ,ih,pow_succ]

/-- Only the first observation in each nonempty residue class is evaluated. -/
def evaluate (row : Slot → R) (ps : Pins n) (ws : List Window) (N : ℕ) (h : Gate) (mid : List Gate) :=
  let cs := starts (shifted (max 1 mid.length) ps ws) N
  let A := row (slot h)
  let D := row (slot 63)
  let C := product row mid
  ∑ b ∈ cs,
    let end_ := stop cs N b
    ∑ d ∈ Finset.range 9,
      let m := terms b end_ d
      if m=0 then 0 else if observed ps ws (b+d) h mid then
        npowBinRec (b+d) A*C*npowBinRec (n-(b+d+9*(m-1))-mid.length) D*
          (binary (A^9) (D^9) m).2.2 else 0

theorem exact_sum (row : Slot → R) (ps : Pins n) (ws : List Window) (N : ℕ) (h : Gate) (mid : List Gate)
    (fit : ∀ k<N, k+mid.length≤n) :
    evaluate row ps ws N h mid = ∑ k ∈ Finset.range N, if observed ps ws k h mid then
      SlotWeightFilter.term (List.replicate n row) ((tape n k h mid).map slot) else 0 := by
  let js := shifted (max 1 mid.length) ps ws
  let cs := starts js N
  rw [←intervals js N]
  unfold evaluate
  apply Finset.sum_congr rfl
  intro b _
  rw [←residues]
  apply Finset.sum_congr rfl
  intro d hd
  have lt := Finset.mem_range.mp hd
  let m := terms b (stop cs N b) d
  by_cases zero : m=0
  · change (if m=0 then _ else _) = ∑ i ∈ Finset.range m, _
    simp [zero]
  · have bound : b+d+9*(m-1)<stop cs N b := by dsimp [m,terms] at *; omega
    have fit' := fit _ (bound.trans_le (stop_le cs N b))
    have sides := comparisons js N b (b+d) (b+d+9*(m-1)) (by omega) (by omega) bound
    rw [progression row ps ws (b+d) m h mid fit' sides]
    change (if m=0 then _ else _) = _
    rw [ite_eq_right zero,binary_exact,binary_power,binary_power]

theorem group_bound (js : List ℕ) (N : ℕ) :
    (starts js N).card*9 ≤ (1+2*js.length)*9 := by
  apply Nat.mul_le_mul_right
  rw [←UnitWidthDecision.cuts_length]
  exact (Finset.card_filter_le ..).trans (List.toFinset_card_le _)

end D5.S3.Geometry.AngularReadouts.SectionRayBands
