/- GID: D5/S3/Geometry/AngularReadouts/GridSharedSites
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/GridSharedSites
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The shared vertices actually used by the grid are in bijection with its wires, private table endpoints, selectors and control legs. -/
import D5.S3.Geometry.AngularReadouts.GridPortPartition

namespace D5.S3.Geometry.AngularReadouts.GridSharedSites
open D5.S3.Geometry.AngularReadouts
open GridIncidence GridPortPartition AngularTileGrid ReadoutTable
set_option autoImplicit false
variable {n : ℕ}

/-- Wire; free wire-unary endpoint; free boundary endpoint; tile center (false) or
tile-unary endpoint (true); data reader. -/
abbrev Macro (n : ℕ) := Wire n ⊕ Wire n ⊕ Boundary n ⊕ (Cell n × Bool) ⊕ Cell n
abbrev Control := Option ↥others
/-- The selector's center (none), or its free endpoint at an affine control factor. -/
abbrev Local := Option Control
abbrev Index (n : ℕ) := Macro n ⊕ (Selector n × Local)

def macroEnds : TableId n → Macro n × Macro n
  | .inl w => (.inl w,.inr (.inl w))
  | .inr (.inl q) => (.inl (endpoint q),.inr (.inr (.inl q)))
  | .inr (.inr (.inl c)) => (.inr (.inr (.inr (.inl (c,false)))),.inr (.inr (.inr (.inl (c,true)))))
  | .inr (.inr (.inr (.inl (c,k)))) => (.inr (.inr (.inr (.inl (c,false)))),.inl (incident id c.1 c.2 k))
  | .inr (.inr (.inr (.inr c))) => (.inl (.inl c),.inr (.inr (.inr (.inr c))))

def macroName : Macro n → MacroSite n
  | .inl w => .wire w
  | .inr (.inl w) => .free (.inl w)
  | .inr (.inr (.inl q)) => .free (.inr (.inl q))
  | .inr (.inr (.inr (.inl (c,false)))) => .tile c
  | .inr (.inr (.inr (.inl (c,true)))) => .free (.inr (.inr (.inl c)))
  | .inr (.inr (.inr (.inr c))) => .reader c

def name : Index n → Site n
  | .inl k => .inl (macroName k)
  | .inr (s,none) => .inr (.inl s)
  | .inr (s,some c) => .inr (.inr ⟨s,.inr (.inr c)⟩)

def indices : PortId n → Index n × Index n
  | ⟨s,.inl _⟩ => (.inl (macroEnds s.1).1,.inr (s,none))
  | ⟨s,.inr (.inl _)⟩ => (.inl (macroEnds s.1).2,.inr (s,none))
  | ⟨s,.inr (.inr c)⟩ => (.inr (s,none),.inr (s,some c))

def reader (c : Cell n) : Index n := .inl (.inr (.inr (.inr (.inr c))))

theorem terminals (p : PortId n) :
    name (indices p).1 = terminal p false ∧ name (indices p).2 = terminal p true := by
  have ends (t : TableId n) : (macroName (macroEnds t).1,macroName (macroEnds t).2) = tableEnds t := by
    rcases t with w | (q | (c | (⟨c,k⟩ | c))) <;> rfl
  rcases p with ⟨s,k | (k | c)⟩
  · exact ⟨congrArg Sum.inl (congrArg Prod.fst (ends s.1)),rfl⟩
  · exact ⟨congrArg Sum.inl (congrArg Prod.snd (ends s.1)),rfl⟩
  · exact ⟨rfl,rfl⟩

private def decodeMacro : MacroSite n → Option (Macro n)
  | .wire w => some (.inl w)
  | .free (.inl w) => some (.inr (.inl w))
  | .free (.inr (.inl q)) => some (.inr (.inr (.inl q)))
  | .tile c => some (.inr (.inr (.inr (.inl (c,false)))))
  | .free (.inr (.inr (.inl c))) => some (.inr (.inr (.inr (.inl (c,true)))))
  | .reader c => some (.inr (.inr (.inr (.inr c))))
  | .free _ => none

private def decode : Site n → Option (Index n)
  | .inl k => (decodeMacro k).map Sum.inl
  | .inr (.inl s) => some (.inr (s,none))
  | .inr (.inr ⟨s,.inr (.inr c)⟩) => some (.inr (s,some c))
  | .inr (.inr _) => none

theorem name_injective (n : ℕ) : Function.Injective (@name n) := by
  have back (v : Index n) : decode (name v) = some v := by
    rcases v with (w | (w | (q | (⟨c,b⟩ | c)))) | ⟨s,_|r⟩ <;> first | rfl | cases b <;> rfl
  intro v w h
  exact Option.some.inj ((back v).symm.trans ((congrArg decode h).trans (back w)))

private def refValue : ↥values := ⟨c,Finset.mem_image_of_mem _ (Finset.mem_univ 63)⟩
private def gateRoot : ↥(values.erase refValue.val) :=
  ⟨r,Finset.mem_erase.mpr ⟨Ne.symm native_counts.1,Finset.mem_image_of_mem _ (Finset.mem_univ 1)⟩⟩

theorem supported (v : Index n) : name v ∈ shared n := by
  have main (t : TableId n) : name (.inl (macroEnds t).1) ∈ shared n ∧
      name (.inl (macroEnds t).2) ∈ shared n := by
    let s : Selector n := (t,refValue,refValue)
    let l : PortId n := ⟨s,.inl gateRoot⟩
    let r : PortId n := ⟨s,.inr (.inl gateRoot)⟩
    exact ⟨(terminals l).1 ▸ (activeTerminal l false).property,
      (terminals r).1 ▸ (activeTerminal r false).property⟩
  rcases v with (w | (w | (q | (⟨c,b⟩ | c)))) | ⟨s,_|r⟩
  · exact (main (.inl w)).1
  · exact (main (.inl w)).2
  · exact (main (.inr (.inl q))).2
  · cases b
    · exact (main (.inr (.inr (.inl c)))).1
    · exact (main (.inr (.inr (.inl c)))).2
  · exact (activeAttachment c).property
  · exact (activeTerminal ⟨s,.inr (.inr none)⟩ false).property
  · exact (activeTerminal ⟨s,.inr (.inr r)⟩ true).property

/-- The actual endpoint union includes each named logical site exactly once. -/
noncomputable def equiv (n : ℕ) : Index n ≃ ↥(shared n) := by
  classical
  apply Equiv.ofBijective (fun v => ⟨name v,supported v⟩)
  constructor
  · exact fun _ _ h => name_injective n (congrArg Subtype.val h)
  · rintro ⟨s,hs⟩
    rcases Finset.mem_union.mp hs with hp|hc
    · obtain ⟨⟨p,b⟩,_,rfl⟩ := Finset.mem_image.mp hp
      cases b
      · exact ⟨(indices p).1,Subtype.ext (terminals p).1⟩
      · exact ⟨(indices p).2,Subtype.ext (terminals p).2⟩
    · obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hc
      exact ⟨reader c,rfl⟩

theorem equiv_first (p : PortId n) : equiv n (indices p).1 = activeTerminal p false := Subtype.ext (terminals p).1
theorem equiv_second (p : PortId n) : equiv n (indices p).2 = activeTerminal p true := Subtype.ext (terminals p).2
theorem equiv_reader (c : Cell n) : equiv n (reader c) = activeAttachment c := rfl

end D5.S3.Geometry.AngularReadouts.GridSharedSites
