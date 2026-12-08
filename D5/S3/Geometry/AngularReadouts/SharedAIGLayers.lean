/- GID: D5/S3/Geometry/AngularReadouts/SharedAIGLayers
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SharedAIGLayers
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bounded extension of a standard and-inverter graph shares a finite layer of outputs and counts each emitted node once. -/
import Std.Sat.AIG.Lemmas
import Mathlib.Data.Fintype.Card

namespace D5.S3.Geometry.AngularReadouts.SharedAIGLayers
open Std.Sat
set_option autoImplicit false
variable {I J : Type} [DecidableEq I] [Hashable I]

abbrev Signal (I : Type) := (I → Bool) → Bool
def known (a : AIG I) (f : Signal I) := ∃ r : AIG.Ref a, ∀ x, AIG.denote x ⟨a,r⟩ = f x
def keeps (a b : AIG I) := ∀ f, known a f → known b f
def present (a : AIG I) (p : J → Signal I) := ∀ j, known a (p j)

def builds (p : J → Signal I) (f : Signal I) (k : ℕ) := ∀ a : AIG I, present a p →
  ∃ b : AIG I, keeps a b ∧ b.decls.size ≤ a.decls.size+k ∧ known b f

variable {p : J → Signal I} {f g : Signal I} {s t : ℕ}

theorem builds.mono (h : builds p f s) (le : s ≤ t) : builds p f t := by
  intro a ha
  obtain ⟨b,k,sz,hb⟩ := h a ha
  exact ⟨b,k,by omega,hb⟩

private theorem keepOp {β : AIG I → Type} (op : (a : AIG I) → β a → AIG.Entrypoint I)
    [AIG.LawfulOperator I β op] (a : AIG I) (arg : β a) : keeps a (op a arg).aig := by
  rintro _ ⟨r,hr⟩
  refine ⟨r.cast (AIG.LawfulOperator.le_size (f := op) ..),fun x => ?_⟩
  exact (AIG.LawfulOperator.denote_cast_entry (f := op) ⟨a,r⟩).trans (hr x)

theorem use (j : J) : builds p (p j) 0 := fun a h => ⟨a,fun _ hf => hf,by omega,h j⟩

theorem atom (i : I) : builds p (fun x => x i) 1 := by
  intro a _
  exact ⟨(a.mkAtom i).aig,keepOp (fun a i => a.mkAtom i) _ i,by simp [AIG.mkAtom],
    (a.mkAtom i).ref,fun _ => AIG.denote_mkAtom⟩

theorem constant (b : Bool) : builds p (fun _ => b) 0 := by
  intro a _
  exact ⟨a,fun _ hf => hf,by omega,⟨0,b,a.hzero⟩,fun _ => AIG.denote_idx_false a.hconst⟩

theorem builds.neg (h : builds p f s) : builds p (fun x => !f x) s := by
  intro a ha
  obtain ⟨b,keep,sz,r,hr⟩ := h a ha
  exact ⟨b,keep,sz,r.not,fun x => AIG.Ref.denote_not.trans (congrArg Bool.not (hr x))⟩

theorem builds.conj (hf : builds p f s) (hg : builds p g t) :
    builds p (fun x => f x && g x) (s+t+1) := by
  intro a ha
  obtain ⟨b,kb,sb,bf⟩ := hf a ha
  obtain ⟨c,kc,sc,rg,hrg⟩ := hg b (fun j => kb _ (ha j))
  obtain ⟨rf,hrf⟩ := kc _ bf
  let arg : AIG.BinaryInput c := ⟨rf,rg⟩
  let o := c.mkGate arg
  have last := keepOp AIG.mkGate c arg
  refine ⟨o.aig,fun i hi => last _ (kc i (kb i hi)),?_,o.ref,fun x => ?_⟩
  · simp only [o,AIG.mkGate,Array.size_push]
    omega
  · exact AIG.denote_mkGate.trans (congrArg₂ Bool.and (hrf x) (hrg x))

theorem builds.disj (hf : builds p f s) (hg : builds p g t) :
    builds p (fun x => f x || g x) (s+t+1) := by
  simpa using (hf.neg.conj hg.neg).neg

/-- Compile each row in a shared graph, preserving the old boundary as well as all earlier rows. -/
theorem list_layer {K : Type} (js : List K) (fs : K → Signal I) (k : ℕ)
    (localBuild : ∀ j ∈ js, builds p (fs j) k) (a : AIG I) (ha : present a p) :
    ∃ b : AIG I, keeps a b ∧ b.decls.size ≤ a.decls.size+k*js.length ∧ ∀ j ∈ js, known b (fs j) := by
  induction js with
  | nil => exact ⟨a,fun _ h => h,by simp,by simp⟩
  | cons j js ih =>
    obtain ⟨b,kb,sb,hb⟩ := ih (fun u hu => localBuild u (List.mem_cons_of_mem _ hu))
    obtain ⟨c,kc,sc,hc⟩ := localBuild j (List.mem_cons_self ..) b (fun u => kb _ (ha u))
    refine ⟨c,fun u hu => kc u (kb u hu),?_,List.forall_mem_cons.mpr ⟨hc,fun u hu => kc _ (hb u hu)⟩⟩
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem layer {K : Type} [Fintype K] (fs : K → Signal I) (k : ℕ) (h : ∀ j, builds p (fs j) k)
    (a : AIG I) (ha : present a p) :
    ∃ b : AIG I, keeps a b ∧ b.decls.size ≤ a.decls.size+k*Fintype.card K ∧ present b fs := by
  classical
  simpa [present] using list_layer (Finset.univ.toList : List K) fs k (fun j _ => h j) a ha

end D5.S3.Geometry.AngularReadouts.SharedAIGLayers
