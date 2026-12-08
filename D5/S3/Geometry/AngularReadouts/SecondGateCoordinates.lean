/- GID: D5/S3/Geometry/AngularReadouts/SecondGateCoordinates
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SecondGateCoordinates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Phase costs and weighted suffix coordinates reduce second-frame candidates to bounded one-frame extensions. -/
import D5.S3.Geometry.AngularReadouts.EarlyGateCoordinates

namespace D5.S3.Geometry.AngularReadouts.SecondGateCoordinates
open BlueprintRayAddress ProjectiveRayTerminal PrimitiveGateReduction IntervalSlotReader
open SlotBoxIncidence ReverseRayBox IntervalBlueprintSlots SortedRayRecords AnchoredGateCover
open TernaryWindowWitness ShiftedPrefixWitness EarlyGateCoordinates
set_option autoImplicit false

private def limit : Fin 3 → Fin 3 → Fin 3 → ℕ :=
  ![![![17,82,73], ![77,127,167], ![45,177,173]],
    ![![34,226,116], ![59,145,132], ![106,309,233]],
    ![![32,156,171], ![105,151,176], ![61,110,99]]]

private theorem color_bound (x : Fin 6 → Fin 3) (eq : x 1=x 0) :
    costAtKey (key x)≤limit (x 3-x 2) (x 4-x 3) (x 5-x 4) := by
  have all : ∀ a b c d e : Fin 3, costAtKey (key ![a,a,b,c,d,e])≤limit (c-b) (d-c) (e-d) := by decide +kernel
  have rep : x=![x 0,x 0,x 2,x 3,x 4,x 5] := by funext j; fin_cases j <;> first | exact eq | rfl
  simpa only [←rep] using all (x 0) (x 2) (x 3) (x 4) (x 5)

/-- Nine nine-bit caps per entry, indexed by the last three residues.
    The phase choice below validates the bound for each starting residue. -/
private def rows : Fin 9 → Fin 9 → ℕ :=
  ![![75706735279257023422480, 75706736264419457638416, 75706735281181168801808, 359603822042298463590476, 359048724251435743584272, 76260137601468309985296, 208193053643589293201452, 207932998910669414735888, 75964989700412125749264],
    ![75706735807022609211408, 75706736265450245079568, 156144231788190514845729, 359437171825612708934714, 274202924884408660934160, 146930677526166494795807, 208191721141040566523948, 208071348859071769878544, 76223244117787656855568],
    ![75706735280287815582224, 156144232736313146622497, 155986965489965141357584, 274600594215302460896314, 274185541518651840019999, 146929614745983927736336, 208191720579190110602284, 340159260606941341163536, 75964990226940760956944],
    ![156144538031125319402017, 156144540564389244715553, 156144538036062250103841, 274434573515480394921018, 274203700102855596982817, 156375122332035817198113, 496821117807252679742057, 496154925677338205372961, 156808620819485978542625],
    ![155986965488040995987472, 75863533589045984116240, 146681646482064769053727, 274434574148796688659514, 274184478141503182479376, 76306254461652583878672, 463199510653051444680748, 207932998278381509296656, 156393262834285105398305],
    ![75863532603883554618896, 146681646938568260075039, 146542233122360172508176, 274434573516714929606714, 382660556665783976992784, 76094117432570509809680, 208689782668080756848684, 283648128336743509541409, 156245219907959147733008],
    ![146682349042714762034719, 146681053026362713456159, 146681052008008770176031, 492088501096356841050216, 463079606358282142236191, 147299017932485175310367, 283897158820644068030524, 283629682366588546465311, 146948529799688898756127],
    ![146542233120436027138064, 75845086846140505661456, 75706735283105314152976, 491663431727481663550522, 274046127560812921897488, 156540836783919844325409, 283749586203961015162924, 208089795601977248333328, 146801550319505953799711],
    ![75845085860978076164112, 75706737249581877436432, 75706735808946754581520, 274858848629173298698298, 359205990549729840218657, 156374347113588896585744, 208339294534391127103532, 208072411708454850018847, 146800487540354178883600]]

private def residueCap (a b c : Fin 9) := (rows a b >>> (9*c.val))%512
private def cap (a b c : Gate) := residueCap (modNine a) (modNine b) (modNine c)

private theorem small (g s a b c : Gate) (h : candidate [g,9,s,a,b,c]) :
    cost 0 [g,9,s,a,b,c]≤cap a b c := by
  let gs : List Gate := [g,9,s,a,b,c]
  let v := accumulate (accumulate 1 g) s
  let i := modNine a
  let j := modNine b
  let k := modNine c
  have choose : ∀ (q i j k : Fin 9), ∃ t : Phase,
      limit (shifted t (q+i)-shifted t q) (shifted t (q+i+j)-shifted t (q+i))
        (shifted t (q+i+j+k)-shifted t (q+i+j))≤residueCap i j k+1 := by decide +kernel
  obtain ⟨t,hi⟩ := choose v i j k
  have add (p : Fin 9) (g : Gate) : accumulate p g=p+modNine g := by
    have law : ∀ x : Fin 9, 64*x=x := by decide
    simp only [accumulate,law]
  have nine : ∀ p : Fin 9, accumulate p 9=p := by decide
  have flat : profile t gs 1=profile t gs 0 := by
    change shifted t (accumulate (accumulate 1 g) 9)=_
    rw [nine]; rfl
  have right := color_bound (profile t gs) flat
  rw [←recorded_cost _ 0] at right
  change upper t gs≤_ at right
  have e₂ : profile t gs 2=shifted t v := by
    change shifted t (accumulate (accumulate (accumulate 1 g) 9) s)=_
    rw [nine]
  have e₃ : profile t gs 3=shifted t (v+i) := by
    change shifted t (accumulate (accumulate (accumulate (accumulate 1 g) 9) s) a)=_
    rw [nine,add _ a]
  have e₄ : profile t gs 4=shifted t (v+i+j) := by
    change shifted t (accumulate (accumulate (accumulate (accumulate (accumulate 1 g) 9) s) a) b)=_
    rw [nine,add _ a,add _ b]
  have e₅ : profile t gs 5=shifted t (v+i+j+k) := by
    change shifted t (accumulate (accumulate (accumulate (accumulate (accumulate (accumulate 1 g) 9) s) a) b) c)=_
    rw [nine,add _ a,add _ b,add _ c]
  rw [e₂,e₃,e₄,e₅] at right
  have low : cost 0 gs<upper t gs := h.2.2.2 t
  change cost 0 gs≤residueCap i j k
  omega

private def leaf (w : Word) : Bool :=
  match unpack 0 w with
  | none => true
  | some gs => gs[1]? != some 9 || !(decide (labels gs).Nodup) || dominated (cost 0 gs) gs

private def anchorWord (d : Fin 4) (tail : List Gate) := d::3::3::word (blocksFor 1 tail)
private abbrev Roots (B : ℕ) (tail : List Gate) := ∀ d : Fin 4, d≠0 →
  BoundedRawSearch.checked B leaf 3 (anchorWord d tail) (ray (anchorWord d tail))

private theorem not_roots (g : Gate) (tail : List Gate) (len : tail.length=4) (B : ℕ)
    (h : candidate (g::9::tail)) (fit : cost 0 (g::9::tail)≤B) : ¬Roots B tail := by
  intro roots
  let gs := g::9::tail
  let ps := word (blocksFor 0 [g])
  let raw := word (blocksFor 0 gs)
  let c := advance 0 [g]
  obtain ⟨d,ne,block,next⟩ := anchor_digits c
  have expand : raw=ps++anchorWord d tail := by
    change word (blocksFor 0 ([g]++9::tail))=_
    rw [append_blocks]
    change (blocksFor 0 [g] ++ fromGate c 9 :: blocksFor (frameRead c (fromGate c 9)).2 tail).flatMap digits=_
    rw [next,block,List.flatMap_append]
    rfl
  have sz : ps.length=3 := by simp [ps,size]
  change max (ray raw).1 (max (ray raw).2.1 (ray raw).2.2)≤B at fit
  have boxed : ray raw≤((B,B,B) : Ray) :=
    ⟨(max_le_iff.mp fit).1,(max_le_iff.mp (max_le_iff.mp fit).2).1,(max_le_iff.mp (max_le_iff.mp fit).2).2⟩
  have ok := BoundedRawSearch.reaches B leaf ps (anchorWord d tail) (sz ▸ roots d ne) (expand ▸ boxed)
  rw [←expand] at ok
  have read : unpack 0 raw=some gs := by simp only [raw,unpack,parse_word,Option.map_some,gates_blocksFor]
  have clean : (labels gs).Nodup := h.2.1
  have no := not_dominated gs (by simp [gs,len]) _ le_rfl h
  have idx : gs[1]?=some 9 := rfl
  simp [leaf,read,idx,clean,no] at ok

private def point (x y z : ℕ) : Bool :=
  match decode 4 (x,y,z) with
  | some [s,a,b,c] =>
    let B := cap a b c
    decide (4*x+6*y+7*z>3*B) || !(decide (labels [9,s,a,b,c]).Nodup) ||
      decide (Roots B [s,a,b,c])
  | _ => true

/-- Interleave the y coordinates in four classes so each reflected kernel
    check holds only one quarter of a weighted coordinate slice. -/
def row (x : ℕ) (j : Fin 4) :=
  let room := 822-4*x
  allBelow (fun i => let y := 4*i+j.val
    allBelow (point x y) ((room-6*y)/7+1)) (room/24+1)

theorem excluded_of_rows (rows : ∀ (x : Fin 206) (j : Fin 4), row x j=true)
    (g : Gate) (tail : List Gate) (len : tail.length=4) : ¬candidate (g::9::tail) := by
  intro h
  obtain _|⟨s,tail⟩ := tail <;> simp only [List.length_cons,List.length_nil] at len
  · omega
  obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp (by omega : tail.length=3)
  let p := address 1 [s,a,b,c]
  have lower (B : ℕ) (fit : cost 0 [g,9,s,a,b,c]≤B) : 4*p.1+6*p.2.1+7*p.2.2≤3*B := by
    have z := (suffix_budget [g] [s,a,b,c] B 0 fit).1
    change 4*mass p+2*p.2.1+3*p.2.2≤3*B at z
    unfold mass at z
    omega
  have box := lower 274 h.2.2.1
  have fit := small g s a b c h
  have within := lower (cap a b c) fit
  let j : Fin 4 := ⟨p.2.1%4,by omega⟩
  let room := 822-4*p.1
  have start := rows ⟨p.1,by omega⟩ j
  have sub := visit (fun i => let y := 4*i+j.val
    allBelow (point p.1 y) ((room-6*y)/7+1)) (room/24+1) (p.2.1/4) (by dsimp [room]; omega) start
  dsimp only at sub
  rw [show 4*(p.2.1/4)+j.val=p.2.1 by dsimp [j]; omega] at sub
  have ok := visit (point p.1 p.2.1) _ p.2.2 (by dsimp [room]; omega) sub
  have read : decode 4 p=some [s,a,b,c] := decode_address _
  have clean : (labels [9,s,a,b,c]).Nodup := h.2.1.tail
  have no := not_roots g [s,a,b,c] rfl (cap a b c) h fit
  simp [point,read,not_lt_of_ge within,clean,no] at ok

end D5.S3.Geometry.AngularReadouts.SecondGateCoordinates
