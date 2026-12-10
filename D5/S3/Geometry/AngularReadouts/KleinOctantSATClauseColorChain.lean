/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATClauseColorChain
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATClauseColorChain
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A chain of five-edge three-colouring constraints accepts a clause of any length exactly when a literal differs from the false palette vertex. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisColorReduction

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseColorChain
open KleinOctantSATSharedAxisFaces (Axis)
set_option autoImplicit false
abbrev Edges := List (ℕ × ℕ)
abbrev Coloring := ℕ → Axis
def Good (d : Coloring) (es : Edges) := ∀ e∈es, d e.1≠d e.2
def Fits (k : ℕ) (es : Edges) := ∀ e∈es, e.1<k ∧ e.2<k
def Extends (k : ℕ) (d d' : Coloring) := ∀ i, i<k → d' i=d i

@[simp] theorem good_append (d : Coloring) (es fs : Edges) : Good d (es++fs) ↔ Good d es ∧ Good d fs := by
  exact List.forall_mem_append
@[simp] theorem fits_append (k : ℕ) (es fs : Edges) : Fits k (es++fs) ↔ Fits k es ∧ Fits k fs := by
  exact List.forall_mem_append

theorem keep {k : ℕ} {d d' : Coloring} {es : Edges} (h : Extends k d d') (size : Fits k es)
    (good : Good d es) : Good d' es := by
  intro e he
  rw [h _ (size e he).1,h _ (size e he).2]
  exact good e he

/-- The fresh output is k. Its two helpers are k+1 and k+2. -/
def gate (x y k : ℕ) : Edges := [(x,k+1),(y,k+2),(k+1,k+2),(k+1,k),(k+2,k)]

theorem gate_table : ∀ a b c : Axis, (∃ u v : Axis, a≠u ∧ b≠v ∧ u≠v ∧ u≠c ∧ v≠c) ↔ (a=b → c=a) := by decide

theorem gate_sound (x y k : ℕ) (d : Coloring) (h : Good d (gate x y k)) :
    d x=d y → d k=d x := by
  apply (gate_table ..).mp
  exact ⟨d (k+1),d (k+2),by simpa [Good,gate] using h⟩

theorem gate_extend {x y k : ℕ} (hx : x<k) (hy : y<k) (d : Coloring) (c : Axis)
    (h : d x=d y → c=d x) : ∃ d', Extends k d d' ∧ d' k=c ∧ Good d' (gate x y k) := by
  obtain ⟨u,v,ok⟩ := (gate_table ..).mpr h
  let f (i : ℕ) := if i=k then c else if i=k+1 then u else if i=k+2 then v else d i
  have low : Extends k d f := by intro i hi; simp [f,show i≠k by omega,show i≠k+1 by omega,show i≠k+2 by omega]
  refine ⟨f,low,by simp [f],?_⟩
  simpa [Good,gate,low _ hx,low _ hy,f,show x≠k by omega,show x≠k+1 by omega,show x≠k+2 by omega,
    show y≠k by omega,show y≠k+1 by omega,show y≠k+2 by omega] using ok

/-- The final edge requires the last output to differ from the distinguished false vertex 0. -/
def chain (k prev : ℕ) : List ℕ → Edges
  | [] => [(prev,0)]
  | x::xs => gate prev x k++chain (k+3) k xs

theorem chain_length (k prev : ℕ) (xs : List ℕ) : (chain k prev xs).length=5*xs.length+1 := by
  induction xs generalizing k prev with
  | nil => simp [chain]
  | cons x xs ih => simp [chain,gate,ih]; omega

theorem chain_fits (k prev : ℕ) (xs : List ℕ) (h₀ : 0<k) (hp : prev<k) (hs : ∀ i∈xs, i<k) :
    Fits (k+3*xs.length) (chain k prev xs) := by
  induction xs generalizing k prev with
  | nil => simpa [chain,Fits] using And.intro hp h₀
  | cons x xs ih =>
    have hx := hs x (by simp)
    have rest := ih (k+3) k (by omega) (by omega) (fun i hi => by have := hs i (by simp [hi]); omega)
    rw [chain,fits_append]
    constructor
    · simp [Fits,gate]; omega
    · simpa [Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using rest

theorem chain_sound (k prev : ℕ) (xs : List ℕ) (d : Coloring) (h : Good d (chain k prev xs)) :
    d prev≠d 0 ∨ ∃ i∈xs, d i≠d 0 := by
  by_contra! bad
  obtain ⟨hp,hs⟩ := bad
  induction xs generalizing k prev with
  | nil => exact (h (prev,0) (by simp [chain])) hp
  | cons x xs ih =>
    obtain ⟨hg,hr⟩ := (good_append ..).mp h
    have next := gate_sound prev x k d hg (hp.trans (hs x (by simp)).symm)
    exact ih (k+3) k hr (next.trans hp) (fun i hi => hs i (by simp [hi]))

theorem chain_extend (k prev : ℕ) (xs : List ℕ) (d : Coloring) (h₀ : 0<k) (hp : prev<k)
    (hs : ∀ i∈xs, i<k) (ok : d prev≠d 0 ∨ ∃ i∈xs, d i≠d 0) :
    ∃ d', Extends k d d' ∧ Good d' (chain k prev xs) := by
  induction xs generalizing k prev d with
  | nil => exact ⟨d,fun _ _ => rfl,by simpa [chain,Good] using ok⟩
  | cons x xs ih =>
    have hx := hs x (by simp)
    let c := if d prev=d 0 then d x else d prev
    obtain ⟨f,low,fc,hg⟩ := gate_extend hp hx d c (fun eq => by simp [c,eq])
    have live : f k≠f 0 ∨ ∃ i∈xs, f i≠f 0 := by
      rw [fc,low _ h₀]
      by_cases cp : d prev=d 0
      · simp only [c,ite_eq_left cp]
        rcases ok with p | ⟨i,mem,ne⟩
        · exact (p cp).elim
        · rcases List.mem_cons.mp mem with rfl | h
          · exact .inl ne
          · exact .inr ⟨i,h,by rwa [low _ (hs i (by simp [h]))]⟩
      · exact .inl (by simp [c,cp])
    obtain ⟨g,more,tail⟩ := ih (k+3) k f (by omega) (by omega)
      (fun i hi => by have := hs i (by simp [hi]); omega) live
    have fit : Fits (k+3) (gate prev x k) := by simp [Fits,gate]; omega
    exact ⟨g,fun i hi => (more i (by omega)).trans (low i hi),(good_append ..).mpr ⟨keep more fit hg,tail⟩⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseColorChain
