/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantScheduleCell
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantScheduleCell
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Natural row, coordinate, position and digit counters determine each emitted command. Only the two physical copies of each literal occurrence use the row-major source address. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantRouteEmitter
import D5.S3.Geometry.AngularReadouts.KleinOctantBlueIntervals

namespace D5.S3.Geometry.AngularReadouts.KleinOctantScheduleCell
set_option autoImplicit false
open KleinOctantCursorStack KleinOctantCursorRouting KleinOctantRouteEmitter KleinOctantIndexedPins
open KleinOctantPermissionWires KleinOctantMixedClausePairs KleinOctantBlueIntervals KleinOctantClauseLayout
open KleinOctantBinaryCNF TernarySupportTransfer

def active (c n r x h : ℕ) (v : Bool) : Prop :=
  v=true ∧ (x=10 ∨ x=70) ∧ r<c ∧ 2*r≤h ∧ h-2*r<2*n
instance (c n r x h : ℕ) (v : Bool) : Decidable (active c n r x h v) := by
  unfold active; infer_instance

def address (n r h : ℕ) := r*(2*n)+(h-2*r)

def cell (c n r x h : ℕ) (v : Bool) : List OpCode :=
  if active c n r x h v then seek (address n r h) (decide (x=70))
  else [.emit (bit c n (fun _ => false) r x h v)]

private theorem bands (c n r h : ℕ) (hi v neg : Bool) :
    let mask := fun (b : Bool) (j : ℕ) => (selectedAt c n (fun _ => b) r j != neg)
    (window (2*r) (2*n+1) h (mask false) hi v ≠ window (2*r) (2*n+1) h (mask true) hi v) ↔
      v=true ∧ r<c ∧ 2*r≤h ∧ h-2*r<2*n := by
  dsimp only
  by_cases low : h<2*r
  · simp [window,low,show ¬2*r≤h by omega]
  by_cases mid : h<2*r+(2*n+1)
  · by_cases row : r<c <;> by_cases col : h-2*r<2*n <;> cases v <;> cases neg <;>
      simp [window,selectedAt,low,mid,row,col,show 2*r≤h by omega]
  · simp [window,low,mid,show ¬h-2*r<2*n by omega]

theorem varies (c n r x h : ℕ) (v : Bool) :
    bit c n (fun _ => false) r x h v ≠ bit c n (fun _ => true) r x h v ↔ active c n r x h v := by
  by_cases green : x=10
  · subst x
    simpa [bit,active] using bands c n r h (decide (h=height (c+2*n) (2*n+1))) v false
  by_cases slack : x=70
  · subst x
    simpa [bit,active] using bands c n r h (decide (h=2*r+(2*n+1))) v true
  · simp [bit,active,slack,green]

private theorem polarity {c n r x h : ℕ} {v : Bool} (yes : active c n r x h v) :
    bit c n (fun _ => false) r x h v=decide (x=70) := by
  obtain ⟨rfl,hx,row,low,col⟩ := yes
  rcases hx with rfl|rfl <;>
    simp [bit,window,selectedAt,row,col,show ¬h<2*r by omega,show h<2*r+(2*n+1) by omega]

private theorem inputIndex {c n : ℕ} (r : Fin c) (jp : Fin n × Bool) :
    (index ((r,jp.1),jp.2)).val=r.val*(2*n)+(pairs n jp).val := by
  rcases jp with ⟨j,p⟩
  cases p
  · change 0+2*(j.val+n*r.val)=r.val*(2*n)+(0+2*j.val); ring
  · change 1+2*(j.val+n*r.val)=r.val*(2*n)+(1+2*j.val); ring

theorem origin_address {c n : ℕ} (r : Fin (c+n*2+1)) (h : ℕ)
    (row : r.val<c) (low : 2*r.val≤h) (col : h-2*r.val<2*n) :
    (origin (c:=c) (n:=n) r h).map (fun a => (index a).val)=some (address n r.val h) := by
  let src : Fin c := ⟨r.val,row⟩
  have er : (rows c n).symm r=.inl (.inl src) := (rows c n).symm_apply_eq.mpr (Fin.ext rfl)
  let k : Fin (n*2) := ⟨h-2*r.val,by omega⟩
  let jp := (pairs n).symm k
  have ec : (pairs n) jp=k := (pairs n).apply_symm_apply k
  have lim : h-2*r.val<n*2+1 := by omega
  have ev : (vars n).symm ⟨h-2*r.val,lim⟩=.inl jp := by
    apply (vars n).symm_apply_eq.mpr
    apply Fin.ext
    exact (congrArg Fin.val ec).symm
  simp only [origin,er,shift,low,ite_true,lim,dite_true,ev]
  simpa [address,src,k,ec] using inputIndex src jp

def indexedWire {c n : ℕ} (r : Fin (c+n*2+1)) (x : Fin 107) (h : Fin (width (c+n*2) (n*2+1)))
    (v : Digit) : Wire c n :=
  ⟨origin r h.val,bit c n (fun _ => false) r.val x.val h.val (decide (v.val=1)),
    bit c n (fun _ => true) r.val x.val h.val (decide (v.val=1))⟩

theorem cell_route {c n : ℕ} (r x h v) :
    cell c n r.val x.val h.val (decide (v.val=1))=route (indexedWire (c:=c) (n:=n) r x h v) := by
  by_cases yes : active c n r.val x.val h.val (decide (v.val=1))
  · have diff := (varies ..).2 yes
    have eq := origin_address r h.val yes.2.2.1 yes.2.2.2.1 yes.2.2.2.2
    rw [cell,ite_eq_left yes,route,ite_eq_right (show (indexedWire r x h v).low≠(indexedWire r x h v).high from diff)]
    change _=match origin (c:=c) (n:=n) r h.val with
      | none => _ | some a => seek (index a).val (bit c n (fun _ => false) _ _ _ _)
    cases orig : origin (c:=c) (n:=n) r h.val with
    | none => simp [orig] at eq
    | some a =>
      simp only [orig,Option.map_some,Option.some.injEq] at eq
      change _=seek (index a).val (bit c n (fun _ => false) r.val x.val h.val (decide (v.val=1)))
      rw [eq,polarity yes]
  · have same := Classical.not_not.mp (fun diff => yes ((varies ..).1 diff))
    simp [cell,yes,route,indexedWire,same]


end D5.S3.Geometry.AngularReadouts.KleinOctantScheduleCell
