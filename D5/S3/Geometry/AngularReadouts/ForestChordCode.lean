/- GID: D5/S3/Geometry/AngularReadouts/ForestChordCode
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ForestChordCode
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A spanning-forest scan records one chord per redundant edge. Values on those chords determine every integer edge flow with prescribed boundary. -/
import Mathlib.Tactic
import Mathlib.Logic.Relation

namespace D5.S3.Geometry.AngularReadouts.ForestChordCode
open Finset
set_option autoImplicit false
variable {V A : Type*} [DecidableEq V] (src dst : A → V)

/-- Scan the tail first. Joining two components relabels the second by the first. -/
def scan : List A → (V → V) × List A
  | [] => (id,[])
  | e::es =>
    let (tag,chords) := scan es
    let a := tag (src e)
    let b := tag (dst e)
    if a=b then (tag,e::chords)
    else (fun x => let t := tag x; if t=b then a else t,chords)

abbrev tag (es : List A) := (scan src dst es).1
abbrev chords (es : List A) := (scan src dst es).2

def Connected (es : List A) := Relation.EqvGen (fun x y => ∃ e∈es, src e=x ∧ dst e=y)

theorem components (es : List A) (x y : V) :
    tag src dst es x=tag src dst es y ↔ Connected src dst es x y := by
  induction es generalizing x y with
  | nil =>
    constructor
    · rintro rfl; exact .refl _
    · intro h; induction h with
      | rel a b h => simp at h
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih jh => exact ih.trans jh
  | cons e es ih =>
    let t := tag src dst es
    let a := t (src e)
    let b := t (dst e)
    have keep {u v : V} (h : t u=t v) : Connected src dst (e::es) u v :=
      Relation.EqvGen.mono (fun _ _ ⟨d,hd,s,z⟩ => ⟨d,List.mem_cons_of_mem _ hd,s,z⟩) u v ((ih u v).mp h)
    have link : Connected src dst (e::es) (src e) (dst e) := .rel _ _ ⟨e,by simp,rfl,rfl⟩
    have eval (v : V) : tag src dst (e::es) v=(if t v=b then a else t v) := by
      by_cases eq : a=b
      · simp only [tag,scan,show tag src dst es (src e)=tag src dst es (dst e) from eq,ite_true]
        change t v=_
        split <;> grind
      · simp [tag,scan,t,a,b] at eq ⊢
        rw [ite_eq_right eq]
    constructor
    · rw [eval,eval]
      by_cases hx : t x=b <;> by_cases hy : t y=b <;> simp only [hx,hy,ite_true,ite_false]
      · intro _; exact keep (hx.trans hy.symm)
      · intro h; exact .trans _ _ _ (keep hx) (.trans _ _ _ (.symm _ _ link) (keep h))
      · intro h; exact .trans _ _ _ (keep h) (.trans _ _ _ link (keep hy.symm))
      · exact keep
    · intro h
      induction h with
      | rel u v edge =>
        obtain ⟨d,hd,rfl,rfl⟩ := edge
        rcases List.mem_cons.mp hd with rfl|old
        · rw [eval,eval]
          change (if a=b then a else a)=(if b=b then a else b)
          simp
        · have eq := (ih (src d) (dst d)).mpr (.rel _ _ ⟨d,old,rfl,rfl⟩)
          rw [eval,eval,show t (src d)=t (dst d) from eq]
      | refl => rfl
      | symm _ _ _ h => exact h.symm
      | trans _ _ _ _ _ h k => exact h.trans k

def roots [Fintype V] (es : List A) := univ.image (tag src dst es)

theorem length_eq [Fintype V] (es : List A) :
    (chords src dst es).length+Fintype.card V=es.length+(roots src dst es).card := by
  induction es with
  | nil => simp [chords,roots,tag,scan]
  | cons e es ih =>
    let t := tag src dst es
    let r := roots src dst es
    let a := t (src e)
    let b := t (dst e)
    by_cases eq : a=b
    · have step : scan src dst (e::es)=(t,e::chords src dst es) := by
        simp [scan,t,chords,tag,show (scan src dst es).1 (src e)=(scan src dst es).1 (dst e) from eq]
      change (scan src dst (e::es)).2.length+_= (e::es).length+(univ.image (scan src dst (e::es)).1).card
      rw [step]
      change (chords src dst es).length+1+_=es.length+1+r.card
      change _=es.length+r.card at ih
      omega
    · have ra : a∈r := mem_image_of_mem _ (mem_univ (src e))
      have rb : b∈r := mem_image_of_mem _ (mem_univ (dst e))
      have update : roots src dst (e::es)=r.erase b := by
        ext v
        simp only [roots,tag,scan,show (scan src dst es).1 (src e)≠(scan src dst es).1 (dst e) from eq,
          ite_false,mem_image,mem_univ,true_and,mem_erase]
        change (∃ x, (if t x=b then a else t x)=v) ↔ v≠b ∧ v∈r
        constructor
        · rintro ⟨x,h⟩; split at h
          · subst v; exact ⟨eq,ra⟩
          · subst v; exact ⟨by assumption,mem_image_of_mem _ (mem_univ x)⟩
        · rintro ⟨hb,h⟩
          obtain ⟨x,_,rfl⟩ := mem_image.mp h
          exact ⟨x,ite_eq_right hb⟩
      rw [update,card_erase_of_mem rb]
      have same : chords src dst (e::es)=chords src dst es := by
        simp [chords,scan,show (scan src dst es).1 (src e)≠(scan src dst es).1 (dst e) from eq]
      rw [same,List.length_cons]
      have pos : 0<r.card := card_pos.mpr ⟨b,rb⟩
      change _=es.length+1+(r.card-1)
      change _=es.length+r.card at ih
      omega

variable {W : Type*} [CommRing W]

/-- Pair an edge flow with the gradient of any vertex potential. -/
def pairing (es : List A) (w : A → W) (f : V → W) := (es.map fun e => w e*(f (src e)-f (dst e))).sum

/-- Recover every edge value from the boundary functional and the supplied chord values. -/
def recover : List A → ((V → W) → W) → (A → W) → List W
  | [],_,_ => []
  | e::es,load,guess =>
    let t := tag src dst es
    let a := t (src e)
    let z := if a=t (dst e) then guess e else load (fun x => if t x=a then 1 else 0)
    z::recover es (fun f => load f-z*(f (src e)-f (dst e))) guess

theorem recover_exact (es : List A) (w guess : A → W) (load : (V → W) → W)
    (boundary : ∀ f, load f=pairing src dst es w f) (bits : ∀ e∈chords src dst es, guess e=w e) :
    recover src dst es load guess=es.map w := by
  induction es generalizing load with
  | nil => rfl
  | cons e es ih =>
    let t := tag src dst es
    let f (v : V) : W := if t v=t (src e) then 1 else 0
    have head : (if t (src e)=t (dst e) then guess e else load f)=w e ∧
        ∀ d∈chords src dst es, guess d=w d := by
      by_cases eq : t (src e)=t (dst e)
      · have ch : chords src dst (e::es)=e::chords src dst es := by
          simp [chords,scan,show (scan src dst es).1 (src e)=(scan src dst es).1 (dst e) from eq]
        simpa [eq,ch] using bits
      · have ch : chords src dst (e::es)=chords src dst es := by
          simp [chords,scan,show (scan src dst es).1 (src e)≠(scan src dst es).1 (dst e) from eq]
        have old : pairing src dst es w f=0 := by
          apply List.sum_eq_zero
          intro u hu
          obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hu
          have same : t (src d)=t (dst d) := (components src dst es ..).mpr (.rel _ _ ⟨d,hd,rfl,rfl⟩)
          simp [f,same]
        have whole : load f=w e*(f (src e)-f (dst e))+pairing src dst es w f := boundary f
        exact ⟨by simp [eq,whole,old,f,Ne.symm eq],by rwa [ch] at bits⟩
    simp only [recover,List.map_cons]
    change (if t (src e)=t (dst e) then guess e else load f)::_=_
    simp only [head.1]
    congr 1
    apply ih _ _ head.2
    intro v
    change load v-(if t (src e)=t (dst e) then guess e else load f)*(v (src e)-v (dst e))=_
    rw [head.1,boundary v]
    simp [pairing]

theorem determined (es : List A) (w : A → W) (boundary : ∀ f, pairing src dst es w f=0)
    (bits : ∀ e∈chords src dst es, w e=0) : ∀ e∈es, w e=0 := by
  let z (_ : A) : W := 0
  have hz := recover_exact src dst es z z (fun _ => 0) (fun _ => by simp [pairing,z]) (fun _ _ => rfl)
  have hw := recover_exact src dst es w z (fun _ => 0) (fun f => (boundary f).symm)
    (fun e he => (bits e he).symm)
  exact List.map_inj_left.mp (hw.symm.trans hz)

end D5.S3.Geometry.AngularReadouts.ForestChordCode
