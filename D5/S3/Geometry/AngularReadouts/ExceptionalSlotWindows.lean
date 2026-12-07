/- GID: D5/S3/Geometry/AngularReadouts/ExceptionalSlotWindows
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExceptionalSlotWindows
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For a supplied laminar remainder and k arbitrary exceptional windows, joint residue vectors check all window constraints on the same ordered completion. -/
import D5.S3.Geometry.AngularReadouts.LaminarSlotWindows

namespace D5.S3.Geometry.AngularReadouts.ExceptionalSlotWindows
open IntervalTape FreeSlotPolynomial PartialSlotFeasibility LaminarSlotWindows
set_option autoImplicit false

abbrev Summary (k : ℕ) := Fin 9 × (Fin k → Fin 9)
theorem summary_count (k : ℕ) : Fintype.card (Summary k) = 9^(k+1) := by
  simp [Summary,pow_succ,Nat.mul_comm]

variable {k : ℕ}
def contribution (ex : Fin k → Window) (i : ℕ) (d : Fin 9) : Summary k :=
  (d,fun j => if (ex j).first ≤ i ∧ i < (ex j).last then d else 0)

def values (mask : ℕ → Option Name) (ws : List Window) (ex : Fin k → Window)
    (a len : ℕ) : Finset (Summary k) :=
  match len with
  | 0 => {0}
  | 1 => ((digits (mask a)).image (contribution ex a)).filter (fun u => whole ws a (a+1) u.1=true)
  | n+2 =>
    let b := a+(n+2)
    let m := divider ws a b
    have hm : a < m ∧ m < b := bounds ws (by dsimp [b]; omega)
    let l := values mask ws ex a (m-a)
    let r := values mask ws ex m (b-m)
    (Finset.image₂ (·+·) l r).filter (fun u => whole ws a b u.1=true)
termination_by len
decreasing_by all_goals dsimp [m,b] at hm; omega

private def segmentSum {G : Type*} [AddCommMonoid G] (f : ℕ → G) (a b : ℕ) :=
  ∑ i ∈ Finset.Ico a b, f i
private def vector (ex : Fin k → Window) (d : ℕ → Fin 9) := fun i => contribution ex i (d i)
private def good (mask : ℕ → Option Name) (ws : List Window) (d : ℕ → Fin 9) (a b : ℕ) :=
  (∀ i, a ≤ i → i < b → step (mask i) (d i)) ∧
  ∀ w ∈ ws, a ≤ w.first → w.first < w.last → w.last ≤ b → segmentSum d w.first w.last=target w

private theorem fst_sum (ex : Fin k → Window) (d : ℕ → Fin 9) (a b : ℕ) :
    (segmentSum (vector ex d) a b).1=segmentSum d a b := by
  simp [segmentSum,Prod.fst_sum,vector,contribution]

private theorem restrict {mask : ℕ → Option Name} {ws : List Window} {d : ℕ → Fin 9}
    {a b i j : ℕ} (ok : good mask ws d a b) (lo : a ≤ i) (hi : j ≤ b) : good mask ws d i j :=
  ⟨fun x hx hy => ok.1 x (lo.trans hx) (hy.trans_le hi),
   fun w hw x y z => ok.2 w hw (lo.trans x) y (z.trans hi)⟩

private theorem same_sum {G : Type*} [AddCommMonoid G] {f g : ℕ → G} {a b : ℕ}
    (h : ∀ i, a ≤ i → i < b → f i=g i) : segmentSum f a b=segmentSum g a b :=
  Finset.sum_congr rfl (fun i hi => h i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2)

private theorem paste {mask : ℕ → Option Name} {ws : List Window} (ex : Fin k → Window)
    {a m b : ℕ} (lo : a ≤ m) (hi : m ≤ b) {d e : ℕ → Fin 9}
    (left : good mask ws d a m) (right : good mask ws e m b)
    (splitAt : ∀ w ∈ ws, a ≤ w.first → w.last ≤ b → w.last ≤ m ∨ m ≤ w.first ∨ (w.first=a ∧ w.last=b))
    (full : whole ws a b ((segmentSum (vector ex d) a m + segmentSum (vector ex e) m b).1)=true) :
    ∃ f, good mask ws f a b ∧ segmentSum (vector ex f) a b =
      segmentSum (vector ex d) a m + segmentSum (vector ex e) m b := by
  let f (i : ℕ) := if i<m then d i else e i
  have L : segmentSum (vector ex f) a m=segmentSum (vector ex d) a m :=
    same_sum (fun i _ h => by simp [vector,f,h])
  have R : segmentSum (vector ex f) m b=segmentSum (vector ex e) m b :=
    same_sum (fun i h _ => by simp [vector,f,Nat.not_lt.mpr h])
  have eq : segmentSum (vector ex f) a b=_ := (Finset.sum_Ico_consecutive _ lo hi).symm.trans
    (congrArg₂ (·+·) L R)
  refine ⟨f,⟨?_,?_⟩,eq⟩
  · intro i a' b'
    by_cases h : i<m
    · simpa [f,h] using left.1 i a' h
    · simpa [f,h] using right.1 i (by omega) b'
  · intro w hw aw ne wb
    rcases splitAt w hw aw wb with l|r|⟨wa,wb'⟩
    · exact (same_sum (fun i _ h => by simp [f,show i<m by omega])).trans (left.2 w hw aw ne l)
    · exact (same_sum (fun i h _ => by simp [f,show ¬i<m by omega])).trans (right.2 w hw r ne wb)
    · have test := (whole_iff ..).mp full w hw wa wb'
      rw [←eq,fst_sum] at test
      simpa [wa,wb'] using test

private theorem exact_values (mask : ℕ → Option Name) (ws : List Window) (lam : Laminar ws)
    (ex : Fin k → Window) (a n : ℕ) (u : Summary k) :
    u ∈ values mask ws ex a n ↔
    ∃ d, good mask ws d a (a+n) ∧ segmentSum (vector ex d) a (a+n)=u := by
  induction n using Nat.strong_induction_on generalizing a u with
  | h n ih =>
    cases n with
    | zero =>
      simp only [values,Nat.add_zero,Finset.mem_singleton,segmentSum,Finset.Ico_self,Finset.sum_empty]
      constructor
      · rintro rfl
        exact ⟨fun _ => 0,⟨fun _ _ _ => by omega,fun _ _ _ _ _ => by omega⟩,rfl⟩
      · rintro ⟨_,_,eq⟩; exact eq.symm
    | succ n =>
      cases n with
      | zero =>
        rw [values,Finset.mem_filter,Finset.mem_image]
        simp only [segmentSum,Nat.Ico_succ_singleton,Finset.sum_singleton,whole_iff,mem_digits]
        constructor
        · rintro ⟨⟨d,hd,rfl⟩,full⟩
          refine ⟨fun _ => d,⟨?_,?_⟩,rfl⟩
          · intro i lo hi; have l : i=a := by omega
            simpa [l] using hd
          · intro w hw lo ne hi
            have l : w.first=a := by omega
            have r : w.last=a+1 := by omega
            simpa [segmentSum,l,r,Nat.Ico_succ_singleton,contribution] using full w hw l r
        · rintro ⟨d,ok,rfl⟩
          refine ⟨⟨d a,ok.1 a le_rfl (by omega),rfl⟩,fun w hw l r => ?_⟩
          have h := ok.2 w hw (by omega) (by omega) (by omega)
          simpa [segmentSum,l,r,Nat.Ico_succ_singleton,vector,contribution] using h
      | succ n =>
        let b := a+(n+2)
        let m := divider ws a b
        have hm : a < m ∧ m < b := bounds ws (by dsimp [b]; omega)
        have L := ih (m-a) (by dsimp [b] at hm; omega) a
        have R := ih (b-m) (by dsimp [b] at hm; omega) m
        rw [show a+(m-a)=m by omega] at L
        rw [show m+(b-m)=b by omega] at R
        rw [values,Finset.mem_filter,Finset.mem_image₂]
        change ((∃ x ∈ values mask ws ex a (m-a), ∃ y ∈ values mask ws ex m (b-m), x+y=u) ∧
          whole ws a b u.1=true) ↔ ∃ d, good mask ws d a b ∧ segmentSum (vector ex d) a b=u
        constructor
        · rintro ⟨⟨x,hx,y,hy,rfl⟩,full⟩
          obtain ⟨d,hd,rfl⟩ := (L x).mp hx
          obtain ⟨e,he,rfl⟩ := (R y).mp hy
          exact paste ex hm.1.le hm.2.le hd he (fun _ hw lo hi => separates ws lam hw lo hi) full
        · rintro ⟨d,ok,rfl⟩
          refine ⟨⟨_,(L _).mpr ⟨d,restrict ok le_rfl hm.2.le,rfl⟩,
            _,(R _).mpr ⟨d,restrict ok hm.1.le le_rfl,rfl⟩,Finset.sum_Ico_consecutive _ hm.1.le hm.2.le⟩,?_⟩
          rw [fst_sum,whole_iff]
          intro w hw l r
          simpa only [l,r] using ok.2 w hw (by omega) (by omega) (by omega)

private theorem extra_sum (ex : Fin k → Window) (d : ℕ → Fin 9) (n : ℕ) (j : Fin k)
    (fit : Fits n (ex j)) :
    (segmentSum (vector ex d) 0 n).2 j=segmentSum d (ex j).first (ex j).last := by
  simp only [segmentSum,Prod.snd_sum,Finset.sum_apply,vector,contribution]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_Ico]
  have := fit.2
  omega

def meetsTargets (ex : Fin k → Window) (u : Summary k) : Bool :=
  decide (∀ j, u.2 j=target (ex j))

/-- The caller supplies the exceptional sublist; all its constraints are enforced at the root. -/
def accepts (mask : Array (Option Name)) (ws : List Window) (ex : Fin k → Window) : Bool :=
  inputs mask.size (ws++List.ofFn ex) && decide (Laminar ws) &&
    decide (∃ u ∈ values (fun i => mask.getD i none) ws ex 0 mask.size, meetsTargets ex u=true)

private theorem raw_good (mask : Array (Option Name)) (all : List Window)
    (fit : ∀ w ∈ all, Fits mask.size w) (empty : ∀ w ∈ all, w.first=w.last → target w=0) :
    (∃ d, good (fun i => mask.getD i none) all d 0 mask.size) ↔
    feasible (fun i : Fin mask.size => mask[i]) all := by
  rw [←raw mask all fit empty]
  constructor
  · rintro ⟨d,ds,dw⟩
    let p i := ∑ j ∈ Finset.range i, d j
    refine ⟨p,⟨fun i lo hi => ?_,fun w hw lo pos hi => ?_⟩⟩
    · simpa [p,Finset.sum_range_succ] using ds i lo hi
    · rw [show p w.last-p w.first=segmentSum d w.first w.last from
          (Finset.sum_Ico_eq_sub d pos.le).symm]
      exact dw w hw lo pos hi
  · rintro ⟨p,ds,dw⟩
    refine ⟨fun i => p (i+1)-p i,⟨ds,fun w hw lo pos hi => ?_⟩⟩
    exact (Finset.sum_Ico_sub p pos.le).trans (dw w hw lo pos hi)

theorem correct (mask : Array (Option Name)) (ws : List Window) (ex : Fin k → Window) :
    accepts mask ws ex=true ↔ Laminar ws ∧ (∀ w ∈ ws++List.ofFn ex, Fits mask.size w) ∧
      feasible (fun i : Fin mask.size => mask[i]) (ws++List.ofFn ex) := by
  simp only [accepts,inputs,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,meetsTargets]
  have mem (j : Fin k) : ex j ∈ ws++List.ofFn ex :=
    List.mem_append_right ws (List.mem_ofFn.mpr ⟨j,rfl⟩)
  constructor
  · rintro ⟨⟨h,lam⟩,u,hu,ok⟩
    have fit : ∀ w ∈ ws++List.ofFn ex, Fits mask.size w := fun w hw => ⟨(h w hw).1,(h w hw).2.1⟩
    obtain ⟨d,hd,eq⟩ := (exact_values _ _ lam ex 0 mask.size u).mp hu
    simp only [Nat.zero_add] at hd eq
    refine ⟨lam,fit,(raw_good mask _ fit (fun w hw => (h w hw).2.2)).mp ⟨d,⟨hd.1,?_⟩⟩⟩
    intro w hw lo pos hi
    rcases List.mem_append.mp hw with regular|extra
    · exact hd.2 w regular lo pos hi
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp extra
      rw [← extra_sum ex d _ j (fit _ (mem j)),eq]; exact ok j
  · rintro ⟨lam,fit,ok⟩
    have empty (w : Window) (hw : w ∈ ws++List.ofFn ex) (eq : w.first=w.last) : target w=0 := by
      obtain ⟨p,_,win,_⟩ := (paths ..).mp ok
      have h := win w hw
      simp only [FreeSlotPrefixSum.endpoint,eq,Nat.max_self] at h
      unfold target
      rw [←h]; abel
    obtain ⟨d,ds,dw⟩ := (raw_good mask _ fit empty).mpr ok
    refine ⟨⟨fun w hw => ⟨(fit w hw).1,(fit w hw).2,empty w hw⟩,lam⟩,
      segmentSum (vector ex d) 0 mask.size, (exact_values _ _ lam ..).mpr ?_,?_⟩
    · simp only [Nat.zero_add]
      exact ⟨d,⟨ds,fun w hw => dw w (List.mem_append_left _ hw)⟩,rfl⟩
    · intro j
      have f := fit _ (mem j)
      rw [extra_sum ex d _ j f]
      rcases eq_or_lt_of_le f.1 with eq|ne
      · simp [segmentSum,eq,empty _ (mem j) eq]
      · exact dw _ (mem j) (Nat.zero_le _) ne f.2

end D5.S3.Geometry.AngularReadouts.ExceptionalSlotWindows
