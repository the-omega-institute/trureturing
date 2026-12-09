/- GID: D5/S3/Geometry/AngularReadouts/ForestChordExtension
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ForestChordExtension
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On distinct edges any prescribed chord values extend to a flow with the same boundary as a given reference flow, over a commutative ring. -/
import D5.S3.Geometry.AngularReadouts.ForestChordCode

namespace D5.S3.Geometry.AngularReadouts.ForestChordExtension
open ForestChordCode Finset
set_option autoImplicit false
variable {V A W : Type*} [DecidableEq V] [DecidableEq A] [CommRing W] (s t : A → V)

omit [DecidableEq A] in
theorem chord_sublist (es : List A) : (chords s t es).Sublist es := by
  induction es with
  | nil => exact .slnil
  | cons e es ih =>
    by_cases eq : tag s t es (s e)=tag s t es (t e)
    · simpa [chords,scan,show (scan s t es).1 (s e)=(scan s t es).1 (t e) from eq] using ih.cons_cons e
    · simpa [chords,scan,show (scan s t es).1 (s e)≠(scan s t es).1 (t e) from eq] using ih.cons e

omit [DecidableEq V] in
theorem linear (es : List A) (nd : es.Nodup) (u v : A → W) (c : W) (f : V → W) :
    pairing s t es (fun d => u d+c*v d) f=pairing s t es u f+c*pairing s t es v f := by
  simp only [pairing,←List.sum_toFinset _ nd,add_mul,mul_assoc,sum_add_distrib,mul_sum]

omit [DecidableEq V] in
private theorem route (es : List A) (nd : es.Nodup) {x y : V} (h : Connected s t es x y) :
    ∃ v : A → W, ∀ f, pairing s t es v f=f x-f y := by
  induction h with
  | rel x y edge =>
    obtain ⟨e,he,rfl,rfl⟩ := edge
    refine ⟨fun d => if d=e then 1 else 0,fun f => ?_⟩
    simp [pairing,←List.sum_toFinset _ nd,ite_mul,he]
  | refl =>
    exact ⟨fun _ => 0,fun _ => by simp [pairing]⟩
  | symm x y _ ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨fun d => 0+(-1)*v d,fun f => ?_⟩
    rw [linear s t es nd (fun _ => 0) v (-1) f,hv]
    simp [pairing]
  | trans x y z _ _ ih jh =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := jh
    refine ⟨fun d => u d+1*v d,fun f => ?_⟩
    rw [linear s t es nd u v 1 f,hu,hv]
    ring

theorem extend (es : List A) (nd : es.Nodup) (base desired : A → W) :
    ∃ u : A → W, (∀ f, pairing s t es u f=pairing s t es base f) ∧
      ∀ d∈chords s t es, u d=desired d := by
  induction es generalizing base with
  | nil => exact ⟨desired,fun _ => rfl,fun _ _ => rfl⟩
  | cons e es ih =>
    have ⟨fresh,nd'⟩ := List.nodup_cons.mp nd
    let z := if tag s t es (s e)=tag s t es (t e) then desired e else base e
    have shift : ∃ v : A → W, ∀ f, pairing s t es v f=(base e-z)*(f (s e)-f (t e)) := by
      by_cases eq : tag s t es (s e)=tag s t es (t e)
      · obtain ⟨v,hv⟩ := route (W:=W) s t es nd' ((components s t es ..).mp eq)
        refine ⟨fun d => 0+(base e-z)*v d,fun f => ?_⟩
        rw [linear s t es nd' (fun _ => 0) v _ f,hv]
        simp [pairing]
      · exact ⟨fun _ => 0,fun f => by simp [z,eq,pairing]⟩
    obtain ⟨v,hv⟩ := shift
    obtain ⟨u,hu,bits⟩ := ih nd' (fun d => base d+1*v d)
    let out (d : A) := if d=e then z else u d
    have same (d) (hd : d∈es) : out d=u d := by
      have ne : d≠e := fun he => fresh (he ▸ hd)
      simp [out,ne]
    refine ⟨out,?_,?_⟩
    · intro f
      have tail : pairing s t es out f=pairing s t es u f := by
        unfold pairing
        exact congrArg List.sum (List.map_congr_left (fun d hd => by rw [same d hd]))
      change out e*(f (s e)-f (t e))+pairing s t es out f=base e*(f (s e)-f (t e))+pairing s t es base f
      rw [tail,hu,linear s t es nd' base v 1 f,hv]
      simp only [out,ite_true]
      ring
    · have older (d) (hd : d∈chords s t es) : out d=desired d :=
        (same d ((chord_sublist s t es).subset hd)).trans (bits d hd)
      by_cases eq : tag s t es (s e)=tag s t es (t e)
      · simpa [chords,scan,show (scan s t es).1 (s e)=(scan s t es).1 (t e) from eq,out,z,eq]
          using And.intro (show out e=desired e by simp [out,z,eq]) older
      · simpa [chords,scan,show (scan s t es).1 (s e)≠(scan s t es).1 (t e) from eq] using older

end D5.S3.Geometry.AngularReadouts.ForestChordExtension
