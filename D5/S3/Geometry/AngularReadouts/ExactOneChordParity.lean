/- GID: D5/S3/Geometry/AngularReadouts/ExactOneChordParity
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneChordParity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every chord string of a feasible mask extends uniquely on its edges to an odd-incidence subgraph. Degree at most two forces that extension to be a matching. -/
import D5.S3.Geometry.AngularReadouts.ForestChordExtension
import D5.S3.Geometry.AngularReadouts.ExactOneMatchingChordCode
import Mathlib.Data.ZMod.Basic

namespace D5.S3.Geometry.AngularReadouts.ExactOneChordParity
open ExactOneMatchingChordCode ExactOneMatchingSupport SignedMatchingIsolation ForestChordCode Finset
set_option autoImplicit false
variable {n : ℕ}
abbrev FieldBit := ZMod 2
abbrev Flow (n : ℕ) := Cell n → FieldBit

def Balanced (E : Edges n) (u : Flow n) :=
  ∀ f : Vertex n → FieldBit, pairing src dst (cells E) u f=(∑ i, f (.inl i))-(∑ j, f (.inr j))

def read (E : Edges n) (u : Flow n) (i : Fin (ExactOneMatchingChordCode.rank E)) :=
  decide (u (extra E)[i.val]=1)

theorem read_matching (E : Edges n) (q : Perm n) : read E (weight q)=encode E q := by
  funext i
  simp [read,weight,encode]

theorem unique_of_boundary (E : Edges n) {u v : Flow n}
    (old : ∀ f, pairing src dst (cells E) u f=pairing src dst (cells E) v f)
    (eq : read E u=read E v) : ∀ e∈cells E, u e=v e := by
  have chord (e) (he : e∈extra E) : u e=v e := by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem he
    have h := decide_eq_decide.mp (congrFun eq (⟨i,hi⟩ : Fin (ExactOneMatchingChordCode.rank E)))
    exact (by decide : ∀ a b : FieldBit, (a=1 ↔ b=1) → a=b) _ _ h
  have a := recover_exact src dst (cells E) u v _ (fun f => (old f).symm) (fun e he => (chord e he).symm)
  have b := recover_exact src dst (cells E) v v (pairing src dst (cells E) v) (fun _ => rfl) (fun _ _ => rfl)
  exact List.map_inj_left.mp (a.symm.trans b)

theorem unique (E : Edges n) {u v : Flow n} (hu : Balanced E u) (hv : Balanced E v)
    (eq : read E u=read E v) : ∀ e∈cells E, u e=v e :=
  unique_of_boundary E (fun f => (hu f).trans (hv f).symm) eq

theorem extend_read (E : Edges n) (base : Flow n) (b : Fin (ExactOneMatchingChordCode.rank E) → Bool) :
    ∃ u : Flow n, (∀ f, pairing src dst (cells E) u f=pairing src dst (cells E) base f) ∧ read E u=b := by
  let desired (e : Cell n) : FieldBit :=
    if h : (extra E).idxOf e<ExactOneMatchingChordCode.rank E then (if b ⟨_,h⟩ then 1 else 0) else 0
  obtain ⟨u,same,bits⟩ := ForestChordExtension.extend src dst (cells E) (nodup E) base desired
  refine ⟨u,same,?_⟩
  have nd : (extra E).Nodup := (nodup E).sublist (ForestChordExtension.chord_sublist src dst (cells E))
  funext i
  unfold read
  have mark := bits ((extra E)[i.val]) (List.getElem_mem (l:=extra E) i.isLt)
  rw [mark]
  let j := (extra E).idxOf ((extra E)[i.val])
  have pos : j=i.val := nd.idxOf_getElem i.val i.isLt
  have lt : j<ExactOneMatchingChordCode.rank E := pos.trans_lt i.isLt
  change decide ((if h : j<_ then (if b ⟨j,h⟩ then (1:FieldBit) else 0) else 0)=1)=b i
  rw [dite_eq_left lt,show (⟨j,lt⟩ : Fin (ExactOneMatchingChordCode.rank E))=i from Fin.ext pos]
  cases b i <;> decide

theorem extension (E : Edges n) (p : Perm n) (ok : Supported E p) (b : Fin (ExactOneMatchingChordCode.rank E) → Bool) :
    ∃ u : Flow n, Balanced E u ∧ read E u=b := by
  obtain ⟨u,same,bits⟩ := extend_read E (weight p) b
  exact ⟨u,fun f => (same f).trans (weighted_boundary E p ok f),bits⟩

def incident (v : Vertex n) (e : Cell n) : Bool := decide (src e=v ∨ dst e=v)
def star (E : Edges n) (v : Vertex n) := (cells E).toFinset.filter (fun e => incident v e=true)
def chosen (E : Edges n) (u : Flow n) (v : Vertex n) := (star E v).filter (fun e => u e=1)

theorem odd (E : Edges n) {u : Flow n} (h : Balanced E u) (v : Vertex n) :
    ((chosen E u v).card : FieldBit)=1 := by
  let f (x : Vertex n) : FieldBit := if x=v then 1 else 0
  have single (e : Cell n) : u e*(f (src e)-f (dst e))=(if incident v e=true ∧ u e=1 then 1 else 0) := by
    have cases' : u e=0 ∨ u e=1 := (by decide : ∀ a : FieldBit, a=0 ∨ a=1) _
    rcases e with ⟨i,j⟩
    cases v with
    | inl k =>
      by_cases eq : i=k <;> rcases cases' with z|z <;> simp_all [f,incident,src,dst]
    | inr k =>
      by_cases eq : j=k <;> rcases cases' with z|z <;> simp_all [f,incident,src,dst]
  have counted : pairing src dst (cells E) u f=(chosen E u v).card := by
    simp only [pairing,←List.sum_toFinset _ (nodup E),single,sum_boole,chosen,star,filter_filter]
  rw [←counted,h]
  cases v <;> simp [f]

def Thin (E : Edges n) := ∀ v, (star E v).card≤2

/-- Exactly one marked incident edge at every vertex gives a supported permutation. -/
theorem matching (E : Edges n) {u : Flow n} (h : Balanced E u) (thin : Thin E) :
    ∃ p : Perm n, Supported E p ∧ ∀ e∈cells E, u e=weight p e := by
  have singleton (v : Vertex n) : ∃ e, chosen E u v={e} := by
    have le := (card_le_card (filter_subset (fun e => u e=1) (star E v))).trans (thin v)
    have par := odd E h v
    change (chosen E u v).card≤2 at le
    apply card_eq_one.mp
    generalize (chosen E u v).card=k at le par ⊢
    interval_cases k <;> first | rfl | contradiction
  choose edge atVertex using singleton
  have entry (v) (e : Cell n) : (E e.1 e.2=true ∧ (src e=v ∨ dst e=v) ∧ u e=1) ↔ e=edge v := by
    have mem := Finset.ext_iff.mp (atVertex v) e
    simpa [chosen,star,incident,mem_cells,and_assoc] using mem
  have info (v) := (entry v (edge v)).mpr rfl
  let f (j : Fin n) := (edge (.inr j)).1
  have col (j) : edge (.inr j)=(f j,j) := by
    have a := (info (.inr j)).2.1
    have hj : (edge (.inr j)).2=j := by simpa [src,dst] using a
    exact Prod.ext rfl hj
  have marked (j) : E (f j) j=true ∧ u (f j,j)=1 := by simpa [col] using And.intro (info (.inr j)).1 (info (.inr j)).2.2
  have row (j) : (f j,j)=edge (.inl (f j)) := (entry _ _).mp ⟨(marked j).1,Or.inl rfl,(marked j).2⟩
  have inj : Function.Injective f := by
    intro j k eq
    have same := (row j).trans ((congrArg (fun i => edge (.inl i)) eq).trans (row k).symm)
    exact congrArg Prod.snd same
  let p : Perm n := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨p,fun j => (marked j).1,?_⟩
  rintro ⟨i,j⟩ he
  change u (i,j)=(if f j=i then 1 else 0)
  by_cases yes : f j=i
  · subst i; simpa using (marked j).2
  · have notOne : u (i,j)≠1 := by
      intro one
      have eq := (entry (.inr j) (i,j)).mp ⟨(mem_cells E _).mp he,Or.inr rfl,one⟩
      exact yes (congrArg Prod.fst eq).symm
    have zero := (by decide : ∀ a : FieldBit, a≠1 → a=0) _ notOne
    simpa [yes] using zero

end D5.S3.Geometry.AngularReadouts.ExactOneChordParity
