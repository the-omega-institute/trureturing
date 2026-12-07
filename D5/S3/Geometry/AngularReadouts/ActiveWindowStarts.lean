/- GID: D5/S3/Geometry/AngularReadouts/ActiveWindowStarts
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ActiveWindowStarts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sweeping arbitrary windows tracks exactly the attainable modular increments from their distinct still-open starts, even when windows cross or share endpoints. -/
import D5.S3.Geometry.AngularReadouts.LaminarSlotWindows

namespace D5.S3.Geometry.AngularReadouts.ActiveWindowStarts
open IntervalTape FreeSlotPolynomial PartialSlotFeasibility LaminarSlotWindows
open UnrestrictedSlotWindows
set_option autoImplicit false

def starts (ws : List Window) (t : ℕ) : Finset ℕ :=
  ((ws.filter (fun w => decide (w.first < t ∧ t < w.last))).map Window.first).toFinset

private theorem mem_starts {ws : List Window} {t a : ℕ} :
    a ∈ starts ws t ↔ ∃ w ∈ ws, w.first < t ∧ t < w.last ∧ w.first=a := by
  simp [starts,and_assoc]

abbrev Vector (ws : List Window) (t : ℕ) := ↥(starts ws t) → Fin 9
abbrev State (ws : List Window) (t : ℕ) := Finset (Vector ws t)

def project (ws : List Window) (t : ℕ) (p : ℕ → Fin 9) : Vector ws t := fun a => p t-p a.val

private def prior {ws : List Window} {t : ℕ} (q : Vector ws t) (a : ℕ) :=
  if h : a ∈ starts ws t then q ⟨a,h⟩ else 0

def closes (ws : List Window) (t : ℕ) (q : Vector ws t) (r : Fin 9) := ws.all fun w =>
  decide (w.last=t+1 → w.first<w.last → prior q w.first+r=target w)

def shift {ws : List Window} {t : ℕ} (q : Vector ws t) (r : Fin 9) : Vector ws (t+1) :=
  fun a => prior q a.val+r

def advance (ws : List Window) (t : ℕ) (s : Option Name) (u : State ws t) : State ws (t+1) :=
  u.biUnion fun q => ((digits s).filter (fun r => closes ws t q r)).image (shift q)

def reached (ws : List Window) (mask : ℕ → Option Name) : (t : ℕ) → State ws t
  | 0 => {fun _ => 0}
  | t+1 => advance ws t (mask t) (reached ws mask t)

private theorem prior_project (ws : List Window) (t : ℕ) (p : ℕ → Fin 9) (w : Window)
    (hw : w ∈ ws) (lo : w.first ≤ t) (hi : t < w.last) :
    prior (project ws t p) w.first=p t-p w.first := by
  by_cases h : w.first ∈ starts ws t
  · simp [prior,h,project]
  · have eq : w.first=t := by
      by_contra ne
      exact h (mem_starts.mpr ⟨w,hw,lt_of_le_of_ne lo ne,hi,rfl⟩)
    rw [prior,dite_eq_right h,eq,sub_self]

private theorem shifted (ws : List Window) (t : ℕ) (p : ℕ → Fin 9) :
    shift (project ws t p) (p (t+1)-p t)=project ws (t+1) p := by
  funext a
  obtain ⟨w,hw,lo,hi,eq⟩ := mem_starts.mp a.property
  change prior (project ws t p) a.val + _ = _
  rw [←eq,prior_project ws t p w hw (by omega) (by omega)]
  change _ = p (t+1)-p a.val
  rw [←eq]; abel

private theorem path_step (ws : List Window) (mask : ℕ → Option Name) (t : ℕ) (p : ℕ → Fin 9) :
    localPath mask ws 0 (t+1) p ↔ localPath mask ws 0 t p ∧ step (mask t) (p (t+1)-p t) ∧
      closes ws t (project ws t p) (p (t+1)-p t)=true := by
  simp only [closes,List.all_eq_true,decide_eq_true_eq]
  have closed (w : Window) (hw : w ∈ ws) (eq : w.last=t+1) (lo : w.first<w.last) :
      prior (project ws t p) w.first+(p (t+1)-p t)=p w.last-p w.first := by
    rw [prior_project ws t p w hw (by omega) (by omega),eq]; abel
  constructor
  · intro h
    exact ⟨⟨fun i hi ht => h.1 i hi (by omega),fun w hw hl hn ht => h.2 w hw hl hn (by omega)⟩,
      h.1 t (by omega) (by omega),fun w hw eq lo => (closed w hw eq lo).trans (h.2 w hw (by omega) lo eq.le)⟩
  · rintro ⟨prev,digit,ends⟩
    constructor
    · intro i lo hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
      · exact prev.1 i lo lt
      · exact digit
    · intro w hw lo hn hi
      rcases Nat.lt_or_eq_of_le hi with lt|eq
      · exact prev.2 w hw lo hn (by omega)
      · exact (closed w hw eq hn).symm.trans (ends w hw eq hn)

theorem exact_reached (ws : List Window) (mask : ℕ → Option Name) (t : ℕ) (q : Vector ws t) :
    q ∈ reached ws mask t ↔ ∃ p, localPath mask ws 0 t p ∧ project ws t p=q := by
  induction t with
  | zero =>
    have empty (a : ↥(starts ws 0)) : False := by
      obtain ⟨w,_,h,_,_⟩ := mem_starts.mp a.property
      omega
    constructor
    · intro _
      exact ⟨fun _ => 0,⟨fun _ _ h => by omega,fun w _ _ hn ht => by omega⟩,funext fun a => (empty a).elim⟩
    · intro _
      exact Finset.mem_singleton.mpr (funext fun a => (empty a).elim)
  | succ t ih =>
    simp only [reached,advance,Finset.mem_biUnion,Finset.mem_image,Finset.mem_filter,mem_digits]
    constructor
    · rintro ⟨v,hv,r,⟨digit,ended⟩,rfl⟩
      obtain ⟨p,hp,rfl⟩ := (ih v).mp hv
      let z := Function.update p (t+1) (p t+r)
      have past (a : ℕ) (ha : a≤t) : z a=p a := Function.update_of_ne (by omega) ..
      have inc : z (t+1)-z t=r := by simp [z]
      have same : project ws t z=project ws t p := by
        funext a
        obtain ⟨w,_,hl,_,eq⟩ := mem_starts.mp a.property
        simp only [project,past t le_rfl,past a.val (by omega)]
      have keep : localPath mask ws 0 t z := by
        constructor
        · intro i lo hi
          simpa only [past (i+1) (by omega),past i hi.le] using hp.1 i lo hi
        · intro w hw lo hn hi
          simpa only [past w.last hi,past w.first (by omega)] using hp.2 w hw lo hn hi
      refine ⟨z,(path_step ..).mpr ⟨keep,inc ▸ digit,by rwa [same,inc]⟩,?_⟩
      rw [←shifted,same,inc]
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨prev,digit,ends⟩ := (path_step ..).mp hp
      exact ⟨_,(ih _).mpr ⟨p,prev,rfl⟩,_,⟨digit,ends⟩,shifted ws t p⟩

def accepts (mask : Array (Option Name)) (ws : List Window) := inputs mask.size ws &&
  decide (reached ws (fun i => mask.getD i none) mask.size).Nonempty

theorem correct (mask : Array (Option Name)) (ws : List Window) :
    accepts mask ws=true ↔ (∀ w ∈ ws, Fits mask.size w) ∧ feasible (fun i : Fin mask.size => mask[i]) ws := by
  simp only [accepts,inputs,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨h,q,hq⟩
    have fit : ∀ w ∈ ws, Fits mask.size w := fun w hw => ⟨(h w hw).1,(h w hw).2.1⟩
    obtain ⟨p,hp,_⟩ := (exact_reached ..).mp hq
    exact ⟨fit,(raw mask ws fit (fun w hw => (h w hw).2.2)).mp ⟨p,hp⟩⟩
  · rintro ⟨fit,ok⟩
    have empty (w : Window) (hw : w ∈ ws) (eq : w.first=w.last) : target w=0 := by
      obtain ⟨p,_,hp,_⟩ := (paths ..).mp ok
      have h := hp w hw
      have v : 1=IntervalRayColoring.obs w.color := by simpa [FreeSlotPrefixSum.endpoint,eq] using h
      simp [target,←v]
    obtain ⟨p,hp⟩ := (raw mask ws fit empty).mpr ok
    exact ⟨fun w hw => ⟨(fit w hw).1,(fit w hw).2,empty w hw⟩,_,
      (exact_reached ..).mpr ⟨p,hp,rfl⟩⟩

theorem vector_count (ws : List Window) (t : ℕ) :
    Fintype.card (Vector ws t) = 9^(starts ws t).card := by simp [Vector]

/-- Candidate (vector,increment) pairs examined at a single frame, before the closing tests. -/
theorem candidates (ws : List Window) (t : ℕ) (u : State ws t) (s : Option Name) :
    (u ×ˢ digits s).card ≤ 9^(starts ws t).card * (if s.isSome then 2 else 9) := by
  rw [Finset.card_product]
  apply Nat.mul_le_mul
  · exact (Finset.card_le_univ u).trans_eq (vector_count ws t)
  · cases s with
    | none => simp [digits]
    | some x =>
      change ({delta x,-delta x} : Finset (Fin 9)).card ≤ 2
      exact (Finset.card_insert_le ..).trans (by simp)

theorem state_count (ws : List Window) (t : ℕ) :
    Fintype.card (State ws t) = 2^(9^(starts ws t).card) := by rw [Fintype.card_finset,vector_count]

end D5.S3.Geometry.AngularReadouts.ActiveWindowStarts
