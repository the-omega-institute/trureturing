/- GID: D5/S3/Geometry/AngularReadouts/LaminarSlotWindows
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/LaminarSlotWindows
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For noncrossing windows, splitting at the longest proper left-aligned window and adding sets of nine residues solves feasibility for arbitrary masks. -/
import D5.S3.Geometry.AngularReadouts.PartialSlotFeasibility

namespace D5.S3.Geometry.AngularReadouts.LaminarSlotWindows
open IntervalTape IntervalRayColoring FreeSlotPolynomial PartialSlotFeasibility FreeSlotPrefixSum
set_option autoImplicit false

def compatible (u v : Window) : Prop :=
  u.last ≤ v.first ∨ v.last ≤ u.first ∨
  (u.first ≤ v.first ∧ v.last ≤ u.last) ∨ (v.first ≤ u.first ∧ u.last ≤ v.last)

def Laminar (ws : List Window) := ∀ u ∈ ws, ∀ v ∈ ws, compatible u v

private def cuts (ws : List Window) (a b : ℕ) : List ℕ :=
  (a+1) :: ((ws.filter (fun w => decide (w.first=a ∧ a < w.last ∧ w.last < b))).map Window.last)

private def divider (ws : List Window) (a b : ℕ) := (cuts ws a b).max (by simp [cuts])

private theorem cut_mem (ws : List Window) (a b j : ℕ) :
    j ∈ cuts ws a b ↔ j=a+1 ∨ ∃ w ∈ ws, w.first=a ∧ a < w.last ∧ w.last < b ∧ w.last=j := by
  simp [cuts,and_assoc]

private theorem bounds (ws : List Window) {a b : ℕ} (h : a+1 < b) :
    a < divider ws a b ∧ divider ws a b < b := by
  have mem := (cut_mem ws a b (divider ws a b)).mp (List.max_mem (l:=cuts ws a b) (by simp [cuts]))
  rcases mem with eq|⟨w,_,_,lo,hi,eq⟩ <;> omega

private theorem separates (ws : List Window) (lam : Laminar ws) {a b : ℕ}
    {w : Window} (hw : w ∈ ws) (lo : a ≤ w.first) (hi : w.last ≤ b) :
    w.last ≤ divider ws a b ∨ divider ws a b ≤ w.first ∨ (w.first=a ∧ w.last=b) := by
  let m := divider ws a b
  change w.last ≤ m ∨ m ≤ w.first ∨ _
  by_contra! bad
  have aligned : w.first ≠ a := by
    intro eq
    have lm : a+1 ≤ m := List.le_max_of_mem ((cut_mem ws a b _).mpr (Or.inl rfl))
    have mem := (cut_mem ws a b w.last).mpr (Or.inr ⟨w,hw,eq,by omega,by omega,rfl⟩)
    have hm : w.last ≤ m := List.le_max_of_mem mem
    omega
  have hm := (cut_mem ws a b m).mp (List.max_mem (l:=cuts ws a b) (by simp [cuts]))
  rcases hm with small|⟨v,hv,first,_,_,last⟩
  · omega
  · have rel := lam v hv w hw
    unfold compatible at rel
    omega

private def target (w : Window) := obs w.color - 1
private def whole (ws : List Window) (a b : ℕ) (r : Fin 9) : Bool :=
  ws.all (fun w => decide (w.first=a ∧ w.last=b → r=target w))

private theorem whole_iff (ws : List Window) (a b : ℕ) (r : Fin 9) :
    whole ws a b r = true ↔ ∀ w ∈ ws, w.first=a → w.last=b → r=target w := by
  simp only [whole,List.all_eq_true,decide_eq_true_eq,and_imp]

private def digits : Option Name → Finset (Fin 9)
  | none => Finset.univ
  | some s => {delta s,-delta s}

private theorem mem_digits (s : Option Name) (r : Fin 9) : r ∈ digits s ↔ step s r := by
  cases s <;> simp [digits,step]

/-- A state is the total displacement of a segment. -/
def values (mask : ℕ → Option Name) (ws : List Window) (a : ℕ) (len : ℕ) : Finset (Fin 9) :=
  match len with
  | 0 => {0}
  | 1 => (digits (mask a)).filter (fun r => whole ws a (a+1) r = true)
  | k+2 =>
    let b := a+(k+2)
    let m := divider ws a b
    have hm : a < m ∧ m < b := bounds ws (by dsimp [b]; omega)
    let left := values mask ws a (m-a)
    let right := values mask ws m (b-m)
    (Finset.image₂ (·+·) left right).filter (fun r => whole ws a b r = true)
termination_by len
decreasing_by all_goals dsimp [m,b] at hm; omega

private def localPath (mask : ℕ → Option Name) (ws : List Window) (a b : ℕ) (p : ℕ → Fin 9) :=
  (∀ i, a ≤ i → i < b → step (mask i) (p (i+1)-p i)) ∧
  ∀ w ∈ ws, a ≤ w.first → w.first < w.last → w.last ≤ b → p w.last-p w.first=target w

private theorem restrict_path {mask : ℕ → Option Name} {ws : List Window} {a b i j : ℕ}
    {p : ℕ → Fin 9} (h : localPath mask ws a b p) (lo : a ≤ i) (hi : j ≤ b) :
    localPath mask ws i j p :=
  ⟨fun t l r => h.1 t (lo.trans l) (r.trans_le hi),
   fun w hw l ne r => h.2 w hw (lo.trans l) ne (r.trans hi)⟩

private theorem paste {mask : ℕ → Option Name} {ws : List Window} {a m b : ℕ}
    (left : a ≤ m) (right : m ≤ b) {p q : ℕ → Fin 9}
    (hp : localPath mask ws a m p) (hq : localPath mask ws m b q)
    (cut : ∀ w ∈ ws, a ≤ w.first → w.last ≤ b → w.last ≤ m ∨ m ≤ w.first ∨ (w.first=a ∧ w.last=b))
    (full : whole ws a b ((p m-p a)+(q b-q m)) = true) :
    ∃ z, localPath mask ws a b z ∧ z b-z a=(p m-p a)+(q b-q m) := by
  let z (i : ℕ) := if i ≤ m then p i else q i+(p m-q m)
  have l (i : ℕ) (h : i ≤ m) : z i=p i := by simp [z,h]
  have r (i : ℕ) (h : m ≤ i) : z i=q i+(p m-q m) := by
    rcases eq_or_lt_of_le h with eq|lt
    · subst i; simp [z]
    · simp [z,Nat.not_le_of_gt lt]
  have offset (i j : ℕ) (hi : m ≤ i) (hj : m ≤ j) : z j-z i=q j-q i := by rw [r i hi,r j hj]; abel
  have total : z b-z a=(p m-p a)+(q b-q m) := by rw [r b right,l a left]; abel
  refine ⟨z,⟨?_,?_⟩,total⟩
  · intro i hi hj
    by_cases lt : i < m
    · rw [l (i+1) (by omega),l i (by omega)]; exact hp.1 _ hi lt
    · rw [offset i (i+1) (by omega) (by omega)]; exact hq.1 _ (by omega) hj
  · intro w hw lo ne hi
    rcases cut w hw lo hi with le|ge|⟨ha,hb⟩
    · rw [l w.last le,l w.first (by omega)]; exact hp.2 w hw lo ne le
    · rw [offset _ _ ge (by omega)]; exact hq.2 w hw ge ne hi
    · rw [ha,hb,total]; exact (whole_iff ..).mp full w hw ha hb

private theorem exact_values (mask : ℕ → Option Name) (ws : List Window) (lam : Laminar ws)
    (a len : ℕ) (r : Fin 9) : r ∈ values mask ws a len ↔
    ∃ p, localPath mask ws a (a+len) p ∧ p (a+len)-p a=r := by
  induction len using Nat.strong_induction_on generalizing a r with
  | h len ih =>
    cases len with
    | zero =>
      rw [values]
      simp only [Nat.add_zero,Finset.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨fun _ => 0,⟨fun _ _ _ => by omega,fun _ _ _ _ _ => by omega⟩,by simp⟩
      · rintro ⟨_,_,eq⟩; simpa using eq.symm
    | succ k =>
      cases k with
      | zero =>
        rw [values,Finset.mem_filter,mem_digits,whole_iff]
        constructor
        · rintro ⟨hs,full⟩
          let p (i : ℕ) : Fin 9 := if i=a then 0 else r
          have dif : p (a+1)-p a=r := by simp [p]
          refine ⟨p,⟨?_,?_⟩,dif⟩
          · intro i lo hi; have eq : i=a := by omega
            simpa only [eq,dif] using hs
          · intro w hw lo ne hi
            have l : w.first=a := by omega
            have h : w.last=a+1 := by omega
            rw [l,h,dif]; exact full w hw l h
        · rintro ⟨p,hp,eq⟩
          refine ⟨eq ▸ hp.1 a le_rfl (by omega),fun w hw l h => ?_⟩
          have full := hp.2 w hw (by omega) (by omega) (by omega)
          simpa only [l,h,eq] using full
      | succ k =>
        let b := a+(k+2)
        let m := divider ws a b
        have hm : a < m ∧ m < b := bounds ws (by dsimp [b]; omega)
        have L := ih (m-a) (by dsimp [b] at hm; omega) a
        have R := ih (b-m) (by dsimp [b] at hm; omega) m
        rw [show a+(m-a)=m by omega] at L
        rw [show m+(b-m)=b by omega] at R
        rw [values,Finset.mem_filter,Finset.mem_image₂]
        change ((∃ x ∈ values mask ws a (m-a), ∃ y ∈ values mask ws m (b-m), x+y=r) ∧
          whole ws a b r=true) ↔ ∃ p, localPath mask ws a b p ∧ p b-p a=r
        constructor
        · rintro ⟨⟨x,hx,y,hy,rfl⟩,full⟩
          obtain ⟨p,hp,rfl⟩ := (L x).mp hx
          obtain ⟨q,hq,rfl⟩ := (R y).mp hy
          exact paste hm.1.le hm.2.le hp hq (fun _ hw lo hi => separates ws lam hw lo hi) full
        · rintro ⟨p,hp,rfl⟩
          refine ⟨⟨_,(L _).mpr ⟨p,restrict_path hp le_rfl hm.2.le,rfl⟩,
            _,(R _).mpr ⟨p,restrict_path hp hm.1.le le_rfl,rfl⟩,by abel⟩,?_⟩
          apply (whole_iff ..).mpr
          intro w hw l h
          have eq := hp.2 w hw (by omega) (by omega) (by omega)
          simpa only [l,h] using eq

instance (u v : Window) : Decidable (compatible u v) := by unfold compatible; infer_instance
instance (ws : List Window) : Decidable (Laminar ws) :=
  inferInstanceAs (Decidable (∀ u ∈ ws, ∀ v ∈ ws, compatible u v))

private def inputs (n : ℕ) (ws : List Window) : Bool :=
  ws.all (fun w => decide (w.first ≤ w.last ∧ w.last ≤ n ∧ (w.first=w.last → target w=0)))

/-- Explicit masks are indexed once per leaf. The input checks also cover zero-length windows. -/
def accepts (mask : Array (Option Name)) (ws : List Window) : Bool :=
  inputs mask.size ws && decide (Laminar ws) &&
    decide (values (fun i => mask.getD i none) ws 0 mask.size).Nonempty

private theorem endpoint_eq {n : ℕ} (p : Path n) (w : Window) (fit : Fits n w) :
    endpoint p w ↔ p (cut n w.last) - p (cut n w.first) = target w := by
  simp only [endpoint,Nat.max_eq_left fit.1,target]
  constructor
  · intro h; rw [← h]; abel
  · intro h
    rw [show 1+p (cut n w.last)-p (cut n w.first) = 1+(p (cut n w.last)-p (cut n w.first)) by abel,h]; abel

private theorem raw (mask : Array (Option Name)) (ws : List Window)
    (fit : ∀ w ∈ ws, Fits mask.size w) (empty : ∀ w ∈ ws, w.first=w.last → target w=0) :
    (∃ p, localPath (fun i => mask.getD i none) ws 0 mask.size p) ↔
    feasible (fun i : Fin mask.size => mask[i]) ws := by
  rw [paths]
  have frame (i : Fin mask.size) : mask.getD i none=mask[i] := (Array.getElem_eq_getD _).symm
  constructor
  · rintro ⟨p,steps,windows⟩
    let z : Path mask.size := fun i => 1+(p i.val-p 0)
    have diff (i j : Fin (mask.size+1)) : z j-z i=p j.val-p i.val := by dsimp [z]; abel
    refine ⟨z,by simp [z],fun w hw => (endpoint_eq z w (fit w hw)).mpr ?_,?_⟩
    · have ok := fit w hw
      simp only [diff,cut,Nat.min_eq_left ok.2,Nat.min_eq_left (ok.1.trans ok.2)]
      rcases eq_or_lt_of_le ok.1 with eq|lt
      · rw [eq,sub_self,empty _ hw eq]
      · exact windows w hw (Nat.zero_le _) lt ok.2
    · intro i
      rw [diff,← frame i]; exact steps i.val (Nat.zero_le _) i.isLt
  · rintro ⟨z,_,windows,steps⟩
    let p (i : ℕ) := z (cut mask.size i)
    refine ⟨p,⟨?_,?_⟩⟩
    · intro i _ hi
      let j : Fin mask.size := ⟨i,hi⟩
      have l : cut mask.size i=j.castSucc := Fin.ext (Nat.min_eq_left hi.le)
      have r : cut mask.size (i+1)=j.succ := Fin.ext (Nat.min_eq_left hi)
      simpa only [p,l,r,frame j] using (show step (mask.getD i none) (z j.succ-z j.castSucc) by
        rw [show mask.getD i none=mask[j] from frame j]; exact steps j)
    · intro w hw _ _ _
      exact (endpoint_eq z w (fit w hw)).mp (windows w hw)

theorem correct (mask : Array (Option Name)) (ws : List Window) :
    accepts mask ws=true ↔ Laminar ws ∧ (∀ w ∈ ws, Fits mask.size w) ∧
      feasible (fun i : Fin mask.size => mask[i]) ws := by
  simp only [accepts,inputs,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h,lam⟩,r,hr⟩
    have fit : ∀ w ∈ ws, Fits mask.size w := fun w hw => ⟨(h w hw).1,(h w hw).2.1⟩
    obtain ⟨p,hp,_⟩ := (exact_values _ ws lam 0 mask.size r).mp hr
    exact ⟨lam,fit,(raw mask ws fit (fun w hw => (h w hw).2.2)).mp ⟨p,by simpa using hp⟩⟩
  · rintro ⟨lam,fit,ok⟩
    have empty (w : Window) (hw : w ∈ ws) (eq : w.first=w.last) : target w=0 := by
      obtain ⟨p,_,hp,_⟩ := (paths ..).mp ok
      have h := (endpoint_eq p w (fit w hw)).mp (hp w hw)
      simpa only [eq,sub_self] using h.symm
    obtain ⟨p,hp⟩ := (raw mask ws fit empty).mpr ok
    refine ⟨⟨fun w hw => ⟨(fit w hw).1,(fit w hw).2,empty w hw⟩,lam⟩,p (0+mask.size)-p 0,(exact_values _ ws lam ..).mpr ?_⟩
    exact ⟨p,by simpa using hp,rfl⟩

end D5.S3.Geometry.AngularReadouts.LaminarSlotWindows
