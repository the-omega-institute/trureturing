/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/FixedCarrierSharpAngleMargin
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/FixedCarrierSharpAngleMargin
   mirror-E: none(waiver:fixed-cfmp-carrier)
   anchors: []
   utility: none
   digest: Sharp angular floor and corner margin on the actual 160-tetrahedron carrier. -/
import D5.S3.Geometry.Hyperideal.CFMPConnectedMixedCapObstruction
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring



import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.FixedCarrierSharpAngleMargin

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def mass (x : Nat → K) (l : List Nat) : K := (l.map x).sum

theorem mass_perm (x : Nat→K) {a b : List Nat} (h : a.Perm b) :
    mass x a=mass x b := by
  induction h with
  | nil => rfl
  | cons i h ih => simp [mass] at ih ⊢; rw [ih]
  | swap i j l => simp [mass]; ring
  | trans h k ih ih' => exact ih.trans ih'

theorem mass_joint (x : Nat→K) (l r : List Nat) :
    mass x (l++r)=mass x l+mass x r := by simp [mass]

theorem mass_flat (x : Nat→K) (l : List Nat) (f : Nat→List Nat) :
    mass x (l.flatMap f)=mass (fun z=>mass x (f z)) l := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    change mass x (f k++l.flatMap f)=mass x (f k)+mass (fun z=>mass x (f z)) l
    rw [mass_joint,ih]

theorem mass_floor (x : Nat→K) (q : K) (l : List Nat) (h : ∀ i ∈ l, q≤x i) :
    (l.length:K)*q ≤ mass x l := by
  induction l with
  | nil => simp [mass]
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hh := ih (fun i hi=>h i (List.mem_cons_of_mem a hi))
    simp [mass] at hh ⊢
    linarith

theorem mass_cap (x : Nat→K) (q : K) (l : List Nat) (h : ∀ i ∈ l, x i≤q) :
    mass x l ≤ (l.length:K)*q := by
  induction l with
  | nil => simp [mass]
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hh := ih (fun i hi=>h i (List.mem_cons_of_mem a hi))
    simp [mass] at hh ⊢
    linarith

/-- Exact occurrence-level dual. Multiplicities are preserved in the
permutation; cancellation is by rows, not by sets of distinct labels. -/
theorem exact_occurrence_dual (x : Nat→K) (b ε δ : K)
    (C : List Nat) (corner : Nat→List Nat) (B₀ B₁ B₂ R : List Nat)
    (hB : (C.flatMap corner).Perm ((B₀++B₁++B₂)++R))
    (hc : C.length=15) (hr : R.length=27)
    (hfloor : ∀ i ∈ R, ε≤x i)
    (hb₀ : mass x B₀=b) (hb₁ : mass x B₁=b) (hb₂ : mass x B₂=b)
    (hcap : ∀ c ∈ C, mass x (corner c)≤1-δ) :
    δ≤1-b/5-9*ε/5 := by
  have htotal := mass_perm x hB
  rw [mass_joint,mass_joint,mass_joint,hb₀,hb₁,hb₂] at htotal
  have hrest := mass_floor x ε R hfloor
  rw [hr] at hrest
  have hA := mass_cap (fun c=>mass x (corner c)) (1-δ) C hcap
  rw [← mass_flat,hc] at hA
  norm_num at hrest hA
  linarith

private theorem mass_floor_rigid (x : Nat→K) (q : K) (l : List Nat)
    (hf : ∀ i ∈ l, q≤x i) (h : mass x l = (l.length:K)*q) :
    ∀ i ∈ l, x i=q := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hf a List.mem_cons_self
    have hf' : ∀ i ∈ l, q≤x i := fun i hi=>hf i (List.mem_cons_of_mem a hi)
    have hl := mass_floor x q l hf'
    have hh : x a+mass x l=((l.length:K)+1)*q := by simpa [mass] using h
    have ha' : x a=q := by linarith
    have hl' : mass x l=(l.length:K)*q := by linarith
    intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · exact ha'
    · exact ih hf' hl' i hi

/-- Equality forces every surplus occurrence to its floor, including
ones counted twice, even when the incidence allocation is nonunique. -/
theorem exact_occurrence_equality (x : Nat→K) (b ε δ : K)
    (C : List Nat) (corner : Nat→List Nat) (B₀ B₁ B₂ R : List Nat)
    (hB : (C.flatMap corner).Perm ((B₀++B₁++B₂)++R))
    (hc : C.length=15) (hr : R.length=27)
    (hfloor : ∀ i ∈ R, ε≤x i)
    (hb₀ : mass x B₀=b) (hb₁ : mass x B₁=b) (hb₂ : mass x B₂=b)
    (hcap : ∀ c ∈ C, mass x (corner c)≤1-δ)
    (he : δ=1-b/5-9*ε/5) : ∀ i ∈ R, x i=ε := by
  have htotal := mass_perm x hB
  rw [mass_joint,mass_joint,mass_joint,hb₀,hb₁,hb₂] at htotal
  have hrest := mass_floor x ε R hfloor
  rw [hr] at hrest
  have hA := mass_cap (fun c=>mass x (corner c)) (1-δ) C hcap
  rw [← mass_flat,hc] at hA
  norm_num at hrest hA
  apply mass_floor_rigid x ε R hfloor
  rw [hr]
  norm_num
  linarith

theorem floor_budget (x : Nat→K) (b ε : K) (R : List Nat) (hr : R.length=154)
    (hfloor : ∀ i ∈ R, ε≤x i) (hb : mass x R=b) : ε≤b/154 := by
  have h := mass_floor x ε R hfloor
  rw [hr,hb] at h
  norm_num at h
  linarith

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.FixedCarrierSharpAngleMargin
#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.FixedCarrierSharpAngleMargin.exact_occurrence_dual
#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.FixedCarrierSharpAngleMargin.floor_budget


namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.FixedCarrierSharpAngleMargin
def selected : List Nat := [1,2,6,10,13,17,20,24,322,326,330,333,338,424,440]

def abstractFaces : Array (Nat × Nat) := #[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def offsets : Array (List Nat) := #[[3,4,5],[1,2,5],[0,2,4],[0,1,3]]
def benchmarkCorner (c : Nat) : List Nat := offsets[c%4]!.map (fun k => 6*(c/4)+k)
-- Use the actual orbit rows, not a copied 960-entry quotient table.
def ownerRows (n : Nat) : List Nat :=
  let (a,b,row) := CFMPMixedSplice.orbitRows[n]!
  let k := abstractFaces.toList.idxOf (a,b)
  row.flatMap (fun t => [6*t+k,6*(80+CFMPMixedSplice.perm a t)+k])
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000


def literalCover : List Nat := selected.flatMap benchmarkCorner
def literalBase : List Nat := [0,6,20].flatMap ownerRows
def restCover : List Nat := literalBase.foldl (fun l i => l.erase i) literalCover

theorem fifteen_selected : selected.length = 15 := by decide +kernel
theorem three_budgets_cover :
    literalCover.Perm (literalBase++restCover) ∧ restCover.length = 27 := by
  refine ⟨List.isPerm_iff.mp ?_,?_⟩
  · decide +kernel
  · decide +kernel
theorem literal_degree154 : (ownerRows 1).length=154 := by decide +kernel
theorem rest_bounded : restCover.all (fun i => decide (i < 960)) = true := by decide +kernel
theorem selected_bounded : selected.all (fun i => decide (i < 640)) = true := by decide +kernel
theorem degree154_bounded : (ownerRows 1).all (fun i => decide (i < 960)) = true := by decide +kernel
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
/-- The sparse literal nonnegative weights give an upper bound for every
allocation, not just the affine witness. -/
theorem literal_upper (x : Nat→K) (b ε δ : K)
    (hfloor : ∀ i < 960, ε≤x i)
    (hb : ∀ e < 25, mass x (ownerRows e)=b)
    (hcap : ∀ c < 640, mass x (benchmarkCorner c)≤1-δ) :
    δ≤1-b/5-9*ε/5 := by
  have hP : literalCover.Perm ((ownerRows 0++ownerRows 6++ownerRows 20)++restCover) := by
    change literalCover.Perm (literalBase++restCover)
    exact three_budgets_cover.1
  exact exact_occurrence_dual x b ε δ selected benchmarkCorner
    (ownerRows 0) (ownerRows 6) (ownerRows 20) restCover hP
    fifteen_selected three_budgets_cover.2
    (fun i hi=>hfloor i (of_decide_eq_true (List.all_eq_true.mp rest_bounded i hi)))
    (hb 0 (by decide)) (hb 6 (by decide)) (hb 20 (by decide))
    (fun c hc=>hcap c (of_decide_eq_true (List.all_eq_true.mp selected_bounded c hc)))

theorem floor_upper (x : Nat→K) (b ε : K)
    (hfloor : ∀ i < 960, ε≤x i)
    (hb : ∀ e < 25, mass x (ownerRows e)=b) : ε≤b/154 :=
  floor_budget x b ε (ownerRows 1) literal_degree154
    (fun i hi=>hfloor i (of_decide_eq_true (List.all_eq_true.mp degree154_bounded i hi))) (hb 1 (by decide))


def w₀Bits : Nat := 11394299206302141701466279924400682039789402468627663601093856950766041678866301860244040419265543806188765754456687539199659306200042792901908485160309420145730252616370080966052986391480409962360263421306892311002514417159480466938323539145918886464185389901741822185494703628744115029118254615518015979220314086420780620177467470767132881058183760133964268643964373735635682592852468599901649715313483259382921144582345630057910331139326903031974787061443681868259154227068541874167111293965620592769848845567030385951098033360658783273629868017881124043931850417110400078272321035966932987508810045864798783745758385065830100844733905165317665768737905106488123431229124519063166885018917212362901795539729803871762643993290993177874586114139671369565290176833121527165943592663041293760585346510765157325895377068654146476118641865528954943319277017659346163597109544201953731767588967671157655149823577053270193749761503898496932774011493577145803704042716547913332871191175464639575413301267406653538334217251416326540113774851937438090587243591867702783536380340295428473971252013524985011354377183464023063443450677699258429521275597384270598157013890217189701827107047333690329521328101174478138316197806523817547527287118825054197576147873834566060070927919713473574781854289235914233627635013892128723754158259700917373763614277373366192724129999674416864318750485192347240205870729314339075297602218561679633785768148045315459037561398280654689655185268082171771477608586918243426459808812545598733236201728728184591201003645306095237058398157558661260391045107182216045533457811368810272258173517225918498007960947569226295541250545573577775465400890504445445973116574253472269361704487799586051131769467066961754661135644178362463875364607925157709599265705070027689468506422157833278209186639474321142090604560241064122405140800822871352568601636362070175614766230149142418307623569200379998356050323591767896158659997734870790503987866954969519113139029950052905906793251551579553986197869514224614176151220711603556971892558460585816995841692290626179875073558163679170672933744321608267978859896274342005892937378905295541298759833667631717782383334194732960238793000324256835672264906888940855730112952281713747440619352032383416677942259420832395002672747498516395575015237375492250
def w₀ (i : Nat) : Nat := (w₀Bits >>> (i*8)) &&& 255

def w₁Bits : Nat := 1595131617131564092770010544214173160431068365688572408284211342465073820556118733089541714889330315708503695300756443858797317040691747062948656787091572205242891333493432239246178839004736807377834708621743292020134640566331071747147040739456424388256366018374954105769154968740267800665666813201505794029473590162195505608862227492685728296266333296187088248320011911421022989628884659301915123660619825395047860379051503908711745960366587323787871012234603501618915731941223436381608559678592037154809946420652573089037316511776129254075192531726712711358321435716559553527608087190111965194300492012684411139485872117110408824111190257875728998047254437576710393240408477916794836714458164106763602267941892660670161414592747983182085702823108919123764628017979584140051483851031237080021634403918685238609392619126726716759267285833056877755178928948880933197770256243513906785334404759998068410359349054561287855164713633483161955523869501776781227932222016866033768502159848534855059037122724909860717062090472974927919645213703169609493783390453261762184869642186639392123906228172497469843946708009452213661538600137247493155287730187675376010371711865918836669235051884466442986111969350331770908318046029104593610155104039385393372095765041220552693369094481670654603893533172136040280455047352908648964102027593291624586722234647401843804568015941049459724316832854748307013883555682961227327966185967447721851829148202064654435754686371247421290139036867566104065288328549327242278377090997974947349532271603481996034071271117926662505410033573392153070807564224017517945733470522042318439804384871805121003007782423799939643327874360151807703586996500843413258315184620722357227331275129928103735320969177161692294279049776655154984768866109272219038266441914346509433175532897370692836530599703557496826979278789970847792617373467895818052902586940631639858766806703231464743927903311350729460666983588305724200102853502156570797234370998915328527749634220353023623367615361683589928055785778112257107706962265582113999115086541228491205570821185532220096950350985839565975669557132615413093455099822698390089616967075404357418507549722647783789563182798468870564396442730601829521203438844700798999766506752338103739377874665758700814584252128172287822203993183595071525364388182306735220131225
def w₁ (i : Nat) : Nat := (w₁Bits >>> (i*8)) &&& 255


def ownerSum (w : Nat → Nat) (n : Nat) : Nat := ((ownerRows n).map (fun i => w i)).sum
def cornerSum (w : Nat → Nat) (c : Nat) : Nat := ((benchmarkCorner c).map (fun i => w i)).sum
def goodBlock (t : Nat) : Bool :=
    ((List.range 6).all fun i =>
      decide (w₁ (6*t+i) ≥ 5)) &&
    ((List.range 4).all fun j => decide (cornerSum w₀ (4*t+j)≤154 ∧ cornerSum w₁ (4*t+j)≤163))


theorem verifiedBlock0 : ((List.range 10).all fun t => goodBlock (0+t)) = true := by decide +kernel
theorem verifiedBlock1 : ((List.range 10).all fun t => goodBlock (10+t)) = true := by decide +kernel
theorem verifiedBlock2 : ((List.range 10).all fun t => goodBlock (20+t)) = true := by decide +kernel
theorem verifiedBlock3 : ((List.range 10).all fun t => goodBlock (30+t)) = true := by decide +kernel
theorem verifiedBlock4 : ((List.range 10).all fun t => goodBlock (40+t)) = true := by decide +kernel
theorem verifiedBlock5 : ((List.range 10).all fun t => goodBlock (50+t)) = true := by decide +kernel
theorem verifiedBlock6 : ((List.range 10).all fun t => goodBlock (60+t)) = true := by decide +kernel
theorem verifiedBlock7 : ((List.range 10).all fun t => goodBlock (70+t)) = true := by decide +kernel
theorem verifiedBlock8 : ((List.range 10).all fun t => goodBlock (80+t)) = true := by decide +kernel
theorem verifiedBlock9 : ((List.range 10).all fun t => goodBlock (90+t)) = true := by decide +kernel
theorem verifiedBlock10 : ((List.range 10).all fun t => goodBlock (100+t)) = true := by decide +kernel
theorem verifiedBlock11 : ((List.range 10).all fun t => goodBlock (110+t)) = true := by decide +kernel
theorem verifiedBlock12 : ((List.range 10).all fun t => goodBlock (120+t)) = true := by decide +kernel
theorem verifiedBlock13 : ((List.range 10).all fun t => goodBlock (130+t)) = true := by decide +kernel
theorem verifiedBlock14 : ((List.range 10).all fun t => goodBlock (140+t)) = true := by decide +kernel
theorem verifiedBlock15 : ((List.range 10).all fun t => goodBlock (150+t)) = true := by decide +kernel
theorem verifiedOwners0 : ((List.range 5).all fun n => decide (ownerSum w₀ (0+n)=770 ∧ ownerSum w₁ (0+n)=770))=true := by decide +kernel
theorem verifiedOwners1 : ((List.range 5).all fun n => decide (ownerSum w₀ (5+n)=770 ∧ ownerSum w₁ (5+n)=770))=true := by decide +kernel
theorem verifiedOwners2 : ((List.range 5).all fun n => decide (ownerSum w₀ (10+n)=770 ∧ ownerSum w₁ (10+n)=770))=true := by decide +kernel
theorem verifiedOwners3 : ((List.range 5).all fun n => decide (ownerSum w₀ (15+n)=770 ∧ ownerSum w₁ (15+n)=770))=true := by decide +kernel
theorem verifiedOwners4 : ((List.range 5).all fun n => decide (ownerSum w₀ (20+n)=770 ∧ ownerSum w₁ (20+n)=770))=true := by decide +kernel

private theorem goodBlock_all (t : Nat) (ht : t<160) : goodBlock t = true := by
  have hd : t/10 < 16 := by omega
  have he : t%10 ∈ List.range 10 := List.mem_range.mpr (by omega)
  have hz : t=10*(t/10)+t%10 := by omega
  have hd' : t/10=0 ∨ t/10=1 ∨ t/10=2 ∨ t/10=3 ∨ t/10=4 ∨ t/10=5 ∨ t/10=6 ∨
      t/10=7 ∨ t/10=8 ∨ t/10=9 ∨ t/10=10 ∨ t/10=11 ∨ t/10=12 ∨ t/10=13 ∨
      t/10=14 ∨ t/10=15 := by omega
  have hh : goodBlock (10*(t/10)+t%10) = true := by
    rcases hd' with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · rw [h]; exact List.all_eq_true.mp verifiedBlock0 _ he
    · rw [h]; exact List.all_eq_true.mp verifiedBlock1 _ he
    · rw [h]; exact List.all_eq_true.mp verifiedBlock2 _ he
    · rw [h]; exact List.all_eq_true.mp verifiedBlock3 _ he
    · rw [h]; exact List.all_eq_true.mp verifiedBlock4 _ he
    · rw [h]; exact List.all_eq_true.mp verifiedBlock5 _ he
    · rw [h]; exact List.all_eq_true.mp verifiedBlock6 _ he
    · rw [h]; exact List.all_eq_true.mp verifiedBlock7 _ he
    · rw [h]; exact List.all_eq_true.mp verifiedBlock8 _ he
    · rw [h]; exact List.all_eq_true.mp verifiedBlock9 _ he
    · rw [h]; exact List.all_eq_true.mp verifiedBlock10 _ he
    · rw [h]; exact List.all_eq_true.mp verifiedBlock11 _ he
    · rw [h]; exact List.all_eq_true.mp verifiedBlock12 _ he
    · rw [h]; exact List.all_eq_true.mp verifiedBlock13 _ he
    · rw [h]; exact List.all_eq_true.mp verifiedBlock14 _ he
    · rw [h]; exact List.all_eq_true.mp verifiedBlock15 _ he
  rw [← hz] at hh
  exact hh

private theorem floor_five (i : Nat) (hi:i<960) : 5≤w₁ i := by
  have hG := goodBlock_all (i/6) (by omega)
  rw [goodBlock,Bool.and_eq_true] at hG
  have h := List.all_eq_true.mp hG.1 (i%6) (List.mem_range.mpr (by omega))
  have hh : 6*(i/6)+i%6=i := by omega
  simpa [hh] using h

private theorem endpoint_corners (c : Nat) (hc:c<640) :
    cornerSum w₀ c≤154 ∧ cornerSum w₁ c≤163 := by
  have hG := goodBlock_all (c/4) (by omega)
  rw [goodBlock,Bool.and_eq_true] at hG
  have h := List.all_eq_true.mp hG.2 (c%4) (List.mem_range.mpr (by omega))
  have hh : 4*(c/4)+c%4=c := by omega
  simpa [hh] using h

private theorem endpoint_owners (e : Nat) (he:e<25) :
    ownerSum w₀ e=770 ∧ ownerSum w₁ e=770 := by
  have hr : e%5 ∈ List.range 5 := List.mem_range.mpr (by omega)
  have hh : 5*(e/5)+e%5=e := by omega
  have hd : e/5=0 ∨ e/5=1 ∨ e/5=2 ∨ e/5=3 ∨ e/5=4 := by omega
  have hs : ownerSum w₀ (5*(e/5)+e%5)=770 ∧ ownerSum w₁ (5*(e/5)+e%5)=770 := by
    rcases hd with h|h|h|h|h
    · rw [h]; exact of_decide_eq_true (List.all_eq_true.mp verifiedOwners0 _ hr)
    · rw [h]; exact of_decide_eq_true (List.all_eq_true.mp verifiedOwners1 _ hr)
    · rw [h]; exact of_decide_eq_true (List.all_eq_true.mp verifiedOwners2 _ hr)
    · rw [h]; exact of_decide_eq_true (List.all_eq_true.mp verifiedOwners3 _ hr)
    · rw [h]; exact of_decide_eq_true (List.all_eq_true.mp verifiedOwners4 _ hr)
  rw [hh] at hs
  exact hs

private theorem linear_mix (a b : K) (l : List Nat) :
    mass (fun i => a*((w₀ i : Nat) : K)+b*((w₁ i : Nat) : K)) l =
    a*(((l.map fun i => w₀ i).sum : Nat) : K)+b*(((l.map fun i => w₁ i).sum : Nat) : K) := by
  induction l with
  | nil => simp [mass]
  | cons i l ih =>
    simp only [mass,List.map_cons,List.sum_cons,Nat.cast_add] at ih ⊢
    rw [ih]
    ring

def intrinsicAngle (b ε : K) (i : Nat) : K :=
    (b/770-ε/5)* ((w₀ i : Nat) : K)+(ε/5)*((w₁ i : Nat) : K)

theorem affine_primal_witness (b ε : K) (hε : 0≤ε) (hf : ε≤b/154) :
    (∀ i < 960, ε ≤ intrinsicAngle b ε i) ∧
    (∀ e < 25, mass (intrinsicAngle b ε) (ownerRows e) = b) ∧
    (∀ c < 640, mass (intrinsicAngle b ε) (benchmarkCorner c) ≤ b/5+9*ε/5) := by
  have h₀ : 0≤b/770-ε/5 := by linarith
  have h₁ : 0≤ε/5 := by linarith
  constructor
  · intro i hi
    have hq : (5 : K) ≤ ((w₁ i : Nat) : K) := by exact_mod_cast floor_five i hi
    have hP := mul_le_mul_of_nonneg_left hq h₁
    have hQ : 0≤(b/770-ε/5)*((w₀ i : Nat) : K) := mul_nonneg h₀ (Nat.cast_nonneg _)
    unfold intrinsicAngle
    linarith
  constructor
  · intro e he
    have ⟨h₀',h₁'⟩ := endpoint_owners e he
    change ((ownerRows e).map (fun i=>w₀ i)).sum=770 at h₀'
    change ((ownerRows e).map (fun i=>w₁ i)).sum=770 at h₁'
    unfold intrinsicAngle
    rw [linear_mix,h₀',h₁']
    push_cast
    ring
  · intro c hc
    have ⟨h₀',h₁'⟩ := endpoint_corners c hc
    change ((benchmarkCorner c).map (fun i=>w₀ i)).sum≤154 at h₀'
    change ((benchmarkCorner c).map (fun i=>w₁ i)).sum≤163 at h₁'
    have hp : ((((benchmarkCorner c).map (fun i=>w₀ i)).sum : Nat) : K)≤154 := by exact_mod_cast h₀'
    have hq : ((((benchmarkCorner c).map (fun i=>w₁ i)).sum : Nat) : K)≤163 := by exact_mod_cast h₁'
    have hpp := mul_le_mul_of_nonneg_left hp h₀
    have hqq := mul_le_mul_of_nonneg_left hq h₁
    unfold intrinsicAngle
    rw [linear_mix]
    linarith


def feasible (b ε δ : K) : Prop :=
  ∃ x : Nat→K,
    (∀ i < 960, ε≤x i) ∧
    (∀ e < 25, mass x (ownerRows e)=b) ∧
    (∀ c < 640, mass x (benchmarkCorner c)≤1-δ)

/-- Full-turn budgets are b=2 in units of pi. The general common budget
b obeys the same exact margin. No length or stationarity is asserted. -/
theorem full_turn_optimum_margin (b ε δ : K) (hε : 0≤ε) :
    feasible b ε δ ↔ ε≤b/154 ∧ δ≤1-b/5-9*ε/5 := by
  constructor
  · rintro ⟨x,hfloor,hb,hcap⟩
    exact ⟨floor_upper x b ε hfloor hb,literal_upper x b ε δ hfloor hb hcap⟩
  · rintro ⟨hf,hd⟩
    obtain ⟨hfloor,hb,hcap⟩ := affine_primal_witness b ε hε hf
    exact ⟨intrinsicAngle b ε,hfloor,hb,
      fun c hc=>(hcap c hc).trans (by linarith)⟩

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.FixedCarrierSharpAngleMargin

#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.FixedCarrierSharpAngleMargin.literal_upper
#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.FixedCarrierSharpAngleMargin.floor_upper

#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.FixedCarrierSharpAngleMargin.affine_primal_witness
#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.FixedCarrierSharpAngleMargin.full_turn_optimum_margin
