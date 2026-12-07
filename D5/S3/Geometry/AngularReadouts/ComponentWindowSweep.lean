/- GID: D5/S3/Geometry/AngularReadouts/ComponentWindowSweep
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ComponentWindowSweep
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One coordinate per touched closed-window component other than the current one suffices for every sweep transition and the final native decision. -/
import D5.S3.Geometry.AngularReadouts.ClosedWindowComponents

namespace D5.S3.Geometry.AngularReadouts.ComponentWindowSweep
open ClosedWindowComponents ActiveWindowStarts IntervalTape LaminarSlotWindows FreeSlotPolynomial
set_option autoImplicit false

def roots (ws : List Window) (t : ℕ) :=
  ((starts ws t).image (fun a => (labels t ws a).1)).erase (labels t ws t).1

abbrev Code (ws : List Window) (t : ℕ) := ↥(roots ws t) → Fin 9
abbrev Packet (ws : List Window) (t : ℕ) := Finset (Code ws t)

private def members (ws : List Window) (t r : ℕ) :=
  (starts ws t).filter (fun a => (labels t ws a).1=r)

private theorem inhabited {ws : List Window} {t : ℕ} (r : ↥(roots ws t)) :
    (members ws t r.val).Nonempty := by
  obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp (Finset.mem_erase.mp r.property).2
  exact ⟨a,Finset.mem_filter.mpr ⟨ha,eq⟩⟩

private def rep {ws : List Window} {t : ℕ} (r : ↥(roots ws t)) : ↥(starts ws t) :=
  ⟨_,(Finset.mem_filter.mp ((members ws t r.val).min'_mem (inhabited r))).1⟩

private theorem rep_root {ws : List Window} {t : ℕ} (r : ↥(roots ws t)) :
    (labels t ws (rep r).val).1=r.val :=
  (Finset.mem_filter.mp ((members ws t r.val).min'_mem (inhabited r))).2

def encode {ws : List Window} {t : ℕ} (q : ActiveWindowStarts.Vector ws t) : Code ws t := fun r =>
  q (rep r) + (labels t ws (rep r).val).2

def decode {ws : List Window} {t : ℕ} (q : Code ws t) : ActiveWindowStarts.Vector ws t := fun a =>
  let v := labels t ws a.val
  let now := labels t ws t
  if same : v.1=now.1 then now.2-v.2
  else q ⟨v.1,Finset.mem_erase.mpr ⟨same,Finset.mem_image.mpr ⟨a.val,a.property,rfl⟩⟩⟩-v.2

theorem recover {ws : List Window} {t : ℕ} {mask : ℕ → Option Name} {q : ActiveWindowStarts.Vector ws t}
    (hq : q ∈ ActiveWindowStarts.reached ws mask t) : decode (encode q)=q := by
  obtain ⟨p,hp,rfl⟩ := (exact_reached ..).mp hq
  have value := offset t ws p (fun w hw hc =>
    hp.2 w hw (Nat.zero_le _) (of_decide_eq_true hc).1 (of_decide_eq_true hc).2)
  funext a
  simp only [decode,encode,ActiveWindowStarts.project]
  split
  · next eq =>
    have atA := value a.val
    rw [eq] at atA
    conv_rhs => rw [value t,atA]
    abel
  · next ne =>
    let r : ↥(roots ws t) := ⟨(labels t ws a.val).1,Finset.mem_erase.mpr
      ⟨ne,Finset.mem_image.mpr ⟨a.val,a.property,rfl⟩⟩⟩
    change (p t-p (rep r).val+(labels t ws (rep r).val).2)-(labels t ws a.val).2=p t-p a.val
    have atRep := value (rep r).val
    rw [rep_root] at atRep
    rw [atRep,value a.val]
    change _ = p t-(p r.val+(labels t ws a.val).2)
    abel

def advance (ws : List Window) (t : ℕ) (s : Option Name) (u : Packet ws t) : Packet ws (t+1) :=
  (ActiveWindowStarts.advance ws t s (u.image decode)).image encode

def reached (ws : List Window) (mask : ℕ → Option Name) : (t : ℕ) → Packet ws t
  | 0 => (ActiveWindowStarts.reached ws mask 0).image encode
  | t+1 => advance ws t (mask t) (reached ws mask t)

theorem restored (ws : List Window) (mask : ℕ → Option Name) (t : ℕ) :
    ((ActiveWindowStarts.reached ws mask t).image encode).image decode = ActiveWindowStarts.reached ws mask t := by
  rw [Finset.image_image]
  exact (Finset.image_congr fun q h => (recover h : (decode ∘ encode) q=id q)).trans Finset.image_id

theorem exact_state (ws : List Window) (mask : ℕ → Option Name) (t : ℕ) :
    reached ws mask t = (ActiveWindowStarts.reached ws mask t).image encode := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [reached,advance,ih,restored,ActiveWindowStarts.reached]

def accepts (mask : Array (Option Name)) (ws : List Window) := inputs mask.size ws &&
  decide (reached ws (fun i => mask.getD i none) mask.size).Nonempty

theorem correct (mask : Array (Option Name)) (ws : List Window) :
    accepts mask ws=true ↔ (∀ w ∈ ws, Fits mask.size w) ∧ PartialSlotFeasibility.feasible
      (fun i : Fin mask.size => mask[i]) ws := by
  rw [←ActiveWindowStarts.correct]
  simp [accepts,ActiveWindowStarts.accepts,exact_state]

theorem card (ws : List Window) (t : ℕ) :
    Fintype.card (Packet ws t) = 2^(9^(roots ws t).card) := by simp [Packet,Code,Fintype.card_finset]

end D5.S3.Geometry.AngularReadouts.ComponentWindowSweep
