/- GID: D5/S3/Geometry/AngularReadouts/SparseWindowWitness
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SparseWindowWitness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Any feasible unrestricted list of interval tests admits a primitive integral witness of polynomial binary length in the window count and the bit length of depth. -/
import D5.S3.Geometry.AngularReadouts.SparseEndpointRay
import D5.S3.Geometry.AngularReadouts.OptimalWindowPartition
import D5.S3.Geometry.AngularReadouts.UnrestrictedSlotWindows

namespace D5.S3.Geometry.AngularReadouts.SparseWindowWitness
open BlueprintRayAddress ProjectiveRayTerminal IntervalBlueprintSlots IntervalSlotReader
open IntervalTape IntervalRayColoring SlotCompletion SparseEndpointRay
set_option autoImplicit false

def cuts (n : ℕ) (ws : List Window) :=
  ((insert n (OptimalWindowPartition.endpoints ws.get)).erase 0).sort

def witness (n : ℕ) (ws : List Window) (c : Fin 3) (p : ℕ → Fin 9) : Ray :=
  primitive (coords (compile c p 0 (cuts n ws)))

theorem covers (ws : List Window) (n : ℕ) (j : ℕ) :
    j ∈ 0::cuts n ws ↔ j=0 ∨ j=n ∨ ∃ w ∈ ws, j=w.first ∨ j=w.last := by
  have endpoint : j ∈ OptimalWindowPartition.endpoints ws.get ↔ ∃ w ∈ ws, j=w.first ∨ j=w.last := by
    simp only [OptimalWindowPartition.endpoints,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro (⟨k,rfl⟩|⟨k,rfl⟩)
      · exact ⟨_,List.get_mem ..,Or.inl rfl⟩
      · exact ⟨_,List.get_mem ..,Or.inr rfl⟩
    · rintro ⟨w,hw,h⟩
      obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hw
      rcases h with rfl|rfl
      · exact Or.inl ⟨k,rfl⟩
      · exact Or.inr ⟨k,rfl⟩
  simp only [cuts,List.mem_cons,Finset.mem_sort,Finset.mem_erase,Finset.mem_insert,endpoint]
  by_cases h : j=0 <;> simp [h]

theorem ordered (ws : List Window) (n : ℕ) : (0::cuts n ws).Pairwise (·<·) := by
  apply List.pairwise_cons.mpr
  constructor
  · intro j hj
    simp only [cuts,Finset.mem_sort,Finset.mem_erase] at hj
    omega
  · exact (Finset.sortedLT_sort ((insert n (OptimalWindowPartition.endpoints ws.get)).erase 0)).pairwise

theorem cut_count (ws : List Window) (n : ℕ) : (cuts n ws).length≤2*ws.length+1 := by
  simp only [cuts,Finset.length_sort]
  have le := OptimalWindowPartition.endpoint_count ws.get
  exact (Finset.card_erase_le ..).trans ((Finset.card_insert_le ..).trans (Nat.add_le_add_right le 1))

private theorem within (ws : List Window) (n : ℕ) (fit : ∀ w ∈ ws, Fits n w) :
    ∀ j ∈ 0::cuts n ws, j≤n := by
  intro j hj
  rcases (covers ws n j).mp hj with rfl|rfl|⟨w,mem,rfl|rfl⟩
  · omega
  · rfl
  · exact (fit w mem).1.trans (fit w mem).2
  · exact (fit w mem).2

theorem read_cuts (n : ℕ) (ws : List Window) (c : Fin 3) (p : ℕ → Fin 9)
    (pick : Picker) (ok : Valid pick) (fit : ∀ w ∈ ws, Fits n w) (start : p 0=1) :
    let as := compile c p 0 (cuts n ws) pick
    let ks := blocks as
    primitiveRead (3*n) (primitive (coords as))=some (word ks) ∧
      ∀ j ∈ 0::cuts n ws, prefixValue (gates c ks) j=p j := by
  let as := compile c p 0 (cuts n ws) pick
  let ks := blocks as
  let gs := gates c ks
  have r := realize c p 0 n (cuts n ws) (ordered ws n) (within ws n fit) pick ok
  change 0+gs.length≤n ∧ _ at r
  have atCut (j : ℕ) (hj : j ∈ 0::cuts n ws) : j≤gs.length ∧ prefixValue gs j=p j := by
    simpa only [Nat.zero_add,Nat.sub_zero,start,prefixValue,gs,ks,as] using r.2 j hj
  have top := (atCut n ((covers ws n n).mpr (Or.inr (Or.inl rfl)))).1
  have len : gs.length=n := by omega
  have words : (word ks).length=3*n := by
    rw [← len,gates_length]
    exact SortedRayRecords.word_size _
  exact ⟨(primitive_iff ..).mpr ⟨words,congrArg primitive (coords_exact as)⟩,
    fun j hj => (atCut j hj).2⟩

theorem accepted (n : ℕ) (ws : List Window) (c : Fin 3) (p : ℕ → Fin 9)
    (fit : ∀ w ∈ ws, Fits n w) (start : p 0=1)
    (labels : ∀ w ∈ ws, p w.last-p w.first=obs w.color-1) :
    BinaryDepthWindows.verify (3*n) (witness n ws c p) c ws=true := by
  let ks := blocks (compile c p 0 (cuts n ws))
  let gs := gates c ks
  obtain ⟨read,atCut⟩ := read_cuts n ws c p _ (by exact SparseEndpointRay.default_valid) fit start
  apply (BinaryDepthWindows.verify_iff ..).mpr
  refine ⟨word ks,ks,read,SortedRayRecords.parse_word _,?_⟩
  · intro w hw
    have first := atCut _ ((covers ws n _).mpr (Or.inr (Or.inr ⟨w,hw,Or.inl rfl⟩)))
    have last := atCut _ ((covers ws n _).mpr (Or.inr (Or.inr ⟨w,hw,Or.inr rfl⟩)))
    change (slice gs w).foldl accumulate 1=obs w.color
    rw [slice,endpoint_difference _ _ _ (fit w hw).1,first,last]
    have h := labels w hw
    calc
      _ = 1+(p w.last-p w.first) := by abel
      _ = _ := by rw [h]; abel

def bitBound (n m : ℕ) := 2+(2*m+1)*(n.size+5)

theorem picked_bits (n : ℕ) (ws : List Window) (c : Fin 3) (p : ℕ → Fin 9)
    (fit : ∀ w ∈ ws, Fits n w) (pick : Picker) :
    (mass (primitive (coords (compile c p 0 (cuts n ws) pick)))).size≤bitBound n ws.length := by
  let as := compile c p 0 (cuts n ws) pick
  have size : as.length≤2*ws.length+1 := (compile_count c p 0 _ pick).le.trans (cut_count ..)
  have cap := compile_cap c p 0 n (cuts n ws) (fun j h => within ws n fit j (by simp [h])) pick
  have massLe := mass_bound as n cap
  have down : mass (primitive (coords as))≤mass (coords as) := by
    unfold mass primitive
    exact Nat.add_le_add (Nat.add_le_add (Nat.div_le_self ..) (Nat.div_le_self ..)) (Nat.div_le_self ..)
  have base : 24*(n+1)≤2^(n.size+5) := by
    have h := Nat.lt_size_self n
    rw [pow_add]; norm_num; omega
  have powLe := Nat.pow_le_pow_left base as.length
  have monotone := Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_right (n.size+5) size)
  rw [← pow_mul,Nat.mul_comm (n.size+5) as.length] at powLe
  apply Nat.size_le.mpr
  change mass (primitive (coords as))<2^(2+(2*ws.length+1)*(n.size+5))
  rw [pow_add]
  have up := down.trans (massLe.trans (Nat.mul_le_mul_left 3 (powLe.trans monotone)))
  have pos := Nat.two_pow_pos ((2*ws.length+1)*(n.size+5))
  omega

theorem bits (n : ℕ) (ws : List Window) (c : Fin 3) (p : ℕ → Fin 9)
    (fit : ∀ w ∈ ws, Fits n w) :
    (mass (witness n ws c p)).size≤bitBound n ws.length := picked_bits n ws c p fit _

theorem short_witness (n : ℕ) (ws : List Window) (c : Fin 3) (fit : ∀ w ∈ ws, Fits n w)
    (feasible : ∃ gs : List Gate, gs.length=n ∧ tests gs ws) :
    ∃ r : Ray, (mass r).size≤bitBound n ws.length ∧ BinaryDepthWindows.verify (3*n) r c ws=true := by
  obtain ⟨p,start,labels⟩ := (UnrestrictedSlotWindows.feasible_iff n ws fit).mp feasible
  exact ⟨_,bits n ws c p fit,accepted n ws c p fit start labels⟩

end D5.S3.Geometry.AngularReadouts.SparseWindowWitness
