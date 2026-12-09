/- GID: D5/S3/Geometry/AngularReadouts/ExactOneChordTrace
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneChordTrace
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Independent zero-boundary translations of the observed edge bits give an equal-size fiber for every observation pattern on the chord cube. -/
import D5.S3.Geometry.AngularReadouts.ExactOneChordParity

namespace D5.S3.Geometry.AngularReadouts.ExactOneChordTrace
open ExactOneChordParity ExactOneMatchingChordCode ExactOneMatchingSupport SignedMatchingIsolation ForestChordCode Finset
set_option autoImplicit false
variable {n : ℕ} {I : Type*}
abbrev Code (E : Edges n) := Fin (ExactOneMatchingChordCode.rank E) → Bool

noncomputable def lift (E : Edges n) (p : Perm n) (ok : Supported E p) (b : Code E) : Flow n :=
  (extension E p ok b).choose

theorem lift_spec (E : Edges n) (p : Perm n) (ok : Supported E p) (b : Code E) :
    Balanced E (lift E p ok b) ∧ read E (lift E p ok b)=b := (extension E p ok b).choose_spec

def Null (E : Edges n) (w : Flow n) := ∀ f, pairing src dst (cells E) w f=0

theorem add_null (E : Edges n) {u w : Flow n} (hu : Balanced E u) (hw : Null E w) :
    Balanced E (fun e => u e+w e) := by
  intro f
  have eq := ForestChordExtension.linear src dst (cells E) (nodup E) u w 1 f
  simpa [hu f,hw f] using eq

theorem null_combination (E : Edges n) {u w : Flow n} (hu : Null E u) (hw : Null E w) (a : FieldBit) :
    Null E (fun e => u e+a*w e) := by
  intro f
  rw [ForestChordExtension.linear src dst _ (nodup E),hu f,hw f]
  simp

/-- Each generator flips just its own observed bit. -/
theorem shifts [Fintype I] [DecidableEq I] (E : Edges n) (cell : I → Cell n) (gen : I → Flow n)
    (zero : ∀ i, Null E (gen i)) (unit : ∀ i j, gen i (cell j)=if j=i then 1 else 0) (a : I → FieldBit) :
    ∃ w : Flow n, Null E w ∧ ∀ j, w (cell j)=a j := by
  have part (s : Finset I) : ∃ w : Flow n, Null E w ∧ ∀ j, w (cell j)=if j∈s then a j else 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0,fun _ => by simp [pairing],fun _ => by simp⟩
    | insert i s hi ih =>
      obtain ⟨u,hu,trace⟩ := ih
      refine ⟨fun e => u e+a i*gen i e,null_combination E hu (zero i) _,?_⟩
      intro j
      by_cases eq : j=i
      · subst j; simp [trace,unit,hi]
      · simp [trace,unit,eq]
  simpa using part univ

noncomputable def trace (E : Edges n) (p : Perm n) (ok : Supported E p) (cell : I → Cell n) (b : Code E) :
    I → FieldBit := fun i => lift E p ok b (cell i)

private theorem read_congr (E : Edges n) {u w : Flow n} (eq : ∀ e∈cells E, u e=w e) :
    read E u=read E w := by
  funext i
  have h := eq _ ((ForestChordExtension.chord_sublist src dst (cells E)).subset (List.getElem_mem (l:=extra E) i.isLt))
  change decide (u (extra E)[i.val]=1)=decide (w (extra E)[i.val]=1)
  exact congrArg (fun z : FieldBit => decide (z=1)) h

/-- Translating by a zero-boundary flow twice restores the original chord string. -/
noncomputable def translate (E : Edges n) (p : Perm n) (ok : Supported E p) (w : Flow n) (b : Code E) :=
  read E (fun e => lift E p ok b e+w e)

theorem lift_translate (E : Edges n) (p : Perm n) (ok : Supported E p) {w : Flow n} (zero : Null E w) (b : Code E) :
    ∀ e∈cells E, lift E p ok (translate E p ok w b) e=lift E p ok b e+w e :=
  unique E (lift_spec E p ok _).1 (add_null E (lift_spec E p ok b).1 zero) (lift_spec E p ok _).2

theorem involution (E : Edges n) (p : Perm n) (ok : Supported E p) {w : Flow n} (zero : Null E w) :
    Function.Involutive (translate E p ok w) := by
  intro b
  calc
    _ = read E (lift E p ok b) := by
      apply read_congr
      intro e he
      rw [lift_translate E p ok zero b e he]
      exact (by decide : ∀ x y : FieldBit, x+y+y=x) _ _
    _ = _ := (lift_spec E p ok b).2

/-- Projection onto the selected edge coordinates splits the entire cube as patterns times one fiber. -/
noncomputable def splitTrace (E : Edges n) (p : Perm n) (ok : Supported E p) (cell : I → Cell n)
    (mem : ∀ i, cell i∈cells E) (supply : ∀ a : I → FieldBit, ∃ w : Flow n, Null E w ∧ ∀ i, w (cell i)=a i) :
    Code E ≃ (I → FieldBit) × {b : Code E // trace E p ok cell b=0} := by
  choose w zero atCell using supply
  let T := trace E p ok cell
  let move (a : I → FieldBit) := translate E p ok (w a)
  have flip (a b) : T (move a b)=T b+a := by
    funext i
    exact (lift_translate E p ok (zero a) b _ (mem i)).trans (congrArg (_ + ·) (atCell a i))
  have clear (b) : T (move (T b) b)=0 := by
    rw [flip]
    funext i
    exact (by decide : ∀ x : FieldBit, x+x=0) _
  refine ⟨fun b => (T b,⟨move (T b) b,clear b⟩),fun t => move t.1 t.2.val,?_,?_⟩
  · intro b
    exact involution E p ok (zero (T b)) b
  · rintro ⟨a,⟨b,hb⟩⟩
    have visible : T (move a b)=a := by rw [flip,show T b=0 from hb,zero_add]
    apply Prod.ext visible
    apply Subtype.ext
    change move (T (move a b)) (move a b)=b
    rw [visible]
    exact involution E p ok (zero a) b

end D5.S3.Geometry.AngularReadouts.ExactOneChordTrace
