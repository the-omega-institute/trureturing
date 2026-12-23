/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaSeven/Catalog
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-seven-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaSeven/Catalog.ero_forces; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaSeven/Catalog.catalogWitness_checked
   digest: Check a literal chain for every seven-vertex catalog coloring. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaSeven.ChainWitness
import D5.S3.Combinatorics.Graph.Coloring.YoshidaSeven.WitnessData
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.PrefixCover

/-! Chain witnesses for the complete seven-vertex color catalog and target `E?ro`. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaSeven

open SimpleGraph YoshidaCycleProbe YoshidaEdgeColoring YoshidaTargetRamsey ChainWitness

/-- The edges of the graph6 word `E?ro`, in graph6 order. -/
def eroEdges : Edges 6 := ![(0, 4), (1, 4), (0, 5), (1, 5), (2, 5), (3, 5)]

private theorem ero_ne :
    ∀ i, (eroEdges i).1 ≠ (eroEdges i).2 := by decide
private theorem ero_distinct : Function.Injective (ChainWitness.edge eroEdges) := by decide

abbrev ero := graph eroEdges ero_ne

def checkCatalogWitness (i word : Nat) : Bool :=
  checkWitness eroEdges (catalog7 i) (decodeChain (n := 7) 3 word)

set_option exponentiation.threshold 600

private theorem replay0To6 :
    ∀ i, 0 ≤ i → i < 6 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 0) (count := 6) rfl

private theorem replay6To12 :
    ∀ i, 6 ≤ i → i < 12 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 6) (count := 6) rfl

private theorem replay0To12 :
    ∀ i, 0 ≤ i → i < 12 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay0To6 replay6To12

private theorem replay12To18 :
    ∀ i, 12 ≤ i → i < 18 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 12) (count := 6) rfl

private theorem replay0To18 :
    ∀ i, 0 ≤ i → i < 18 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay0To12 replay12To18

private theorem replay18To24 :
    ∀ i, 18 ≤ i → i < 24 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 18) (count := 6) rfl

private theorem replay24To30 :
    ∀ i, 24 ≤ i → i < 30 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 24) (count := 6) rfl

private theorem replay18To30 :
    ∀ i, 18 ≤ i → i < 30 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay18To24 replay24To30

private theorem replay30To36 :
    ∀ i, 30 ≤ i → i < 36 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 30) (count := 6) rfl

private theorem replay18To36 :
    ∀ i, 18 ≤ i → i < 36 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay18To30 replay30To36

private theorem replay0To36 :
    ∀ i, 0 ≤ i → i < 36 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay0To18 replay18To36

private theorem replay36To42 :
    ∀ i, 36 ≤ i → i < 42 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 36) (count := 6) rfl

private theorem replay42To48 :
    ∀ i, 42 ≤ i → i < 48 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 42) (count := 6) rfl

private theorem replay36To48 :
    ∀ i, 36 ≤ i → i < 48 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay36To42 replay42To48

private theorem replay48To54 :
    ∀ i, 48 ≤ i → i < 54 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 48) (count := 6) rfl

private theorem replay36To54 :
    ∀ i, 36 ≤ i → i < 54 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay36To48 replay48To54

private theorem replay54To60 :
    ∀ i, 54 ≤ i → i < 60 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 54) (count := 6) rfl

private theorem replay60To66 :
    ∀ i, 60 ≤ i → i < 66 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 60) (count := 6) rfl

private theorem replay54To66 :
    ∀ i, 54 ≤ i → i < 66 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay54To60 replay60To66

private theorem replay36To66 :
    ∀ i, 36 ≤ i → i < 66 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay36To54 replay54To66

private theorem replay0To66 :
    ∀ i, 0 ≤ i → i < 66 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay0To36 replay36To66

private theorem replay66To72 :
    ∀ i, 66 ≤ i → i < 72 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 66) (count := 6) rfl

private theorem replay72To78 :
    ∀ i, 72 ≤ i → i < 78 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 72) (count := 6) rfl

private theorem replay66To78 :
    ∀ i, 66 ≤ i → i < 78 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay66To72 replay72To78

private theorem replay78To84 :
    ∀ i, 78 ≤ i → i < 84 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 78) (count := 6) rfl

private theorem replay66To84 :
    ∀ i, 66 ≤ i → i < 84 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay66To78 replay78To84

private theorem replay84To90 :
    ∀ i, 84 ≤ i → i < 90 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 84) (count := 6) rfl

private theorem replay90To96 :
    ∀ i, 90 ≤ i → i < 96 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 90) (count := 6) rfl

private theorem replay84To96 :
    ∀ i, 84 ≤ i → i < 96 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay84To90 replay90To96

private theorem replay96To102 :
    ∀ i, 96 ≤ i → i < 102 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 96) (count := 6) rfl

private theorem replay84To102 :
    ∀ i, 84 ≤ i → i < 102 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay84To96 replay96To102

private theorem replay66To102 :
    ∀ i, 66 ≤ i → i < 102 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay66To84 replay84To102

private theorem replay102To108 :
    ∀ i, 102 ≤ i → i < 108 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 102) (count := 6) rfl

private theorem replay108To114 :
    ∀ i, 108 ≤ i → i < 114 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 108) (count := 6) rfl

private theorem replay102To114 :
    ∀ i, 102 ≤ i → i < 114 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay102To108 replay108To114

private theorem replay114To120 :
    ∀ i, 114 ≤ i → i < 120 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 114) (count := 6) rfl

private theorem replay102To120 :
    ∀ i, 102 ≤ i → i < 120 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay102To114 replay114To120

private theorem replay120To126 :
    ∀ i, 120 ≤ i → i < 126 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 120) (count := 6) rfl

private theorem replay126To132 :
    ∀ i, 126 ≤ i → i < 132 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 126) (count := 6) rfl

private theorem replay120To132 :
    ∀ i, 120 ≤ i → i < 132 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay120To126 replay126To132

private theorem replay102To132 :
    ∀ i, 102 ≤ i → i < 132 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay102To120 replay120To132

private theorem replay66To132 :
    ∀ i, 66 ≤ i → i < 132 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay66To102 replay102To132

private theorem replay0To132 :
    ∀ i, 0 ≤ i → i < 132 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay0To66 replay66To132

private theorem replay132To138 :
    ∀ i, 132 ≤ i → i < 138 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 132) (count := 6) rfl

private theorem replay138To144 :
    ∀ i, 138 ≤ i → i < 144 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 138) (count := 6) rfl

private theorem replay132To144 :
    ∀ i, 132 ≤ i → i < 144 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay132To138 replay138To144

private theorem replay144To150 :
    ∀ i, 144 ≤ i → i < 150 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 144) (count := 6) rfl

private theorem replay132To150 :
    ∀ i, 132 ≤ i → i < 150 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay132To144 replay144To150

private theorem replay150To156 :
    ∀ i, 150 ≤ i → i < 156 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 150) (count := 6) rfl

private theorem replay156To162 :
    ∀ i, 156 ≤ i → i < 162 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 156) (count := 6) rfl

private theorem replay150To162 :
    ∀ i, 150 ≤ i → i < 162 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay150To156 replay156To162

private theorem replay162To168 :
    ∀ i, 162 ≤ i → i < 168 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 162) (count := 6) rfl

private theorem replay150To168 :
    ∀ i, 150 ≤ i → i < 168 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay150To162 replay162To168

private theorem replay132To168 :
    ∀ i, 132 ≤ i → i < 168 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay132To150 replay150To168

private theorem replay168To174 :
    ∀ i, 168 ≤ i → i < 174 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 168) (count := 6) rfl

private theorem replay174To180 :
    ∀ i, 174 ≤ i → i < 180 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 174) (count := 6) rfl

private theorem replay168To180 :
    ∀ i, 168 ≤ i → i < 180 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay168To174 replay174To180

private theorem replay180To186 :
    ∀ i, 180 ≤ i → i < 186 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 180) (count := 6) rfl

private theorem replay168To186 :
    ∀ i, 168 ≤ i → i < 186 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay168To180 replay180To186

private theorem replay186To192 :
    ∀ i, 186 ≤ i → i < 192 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 186) (count := 6) rfl

private theorem replay192To198 :
    ∀ i, 192 ≤ i → i < 198 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 192) (count := 6) rfl

private theorem replay186To198 :
    ∀ i, 186 ≤ i → i < 198 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay186To192 replay192To198

private theorem replay168To198 :
    ∀ i, 168 ≤ i → i < 198 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay168To186 replay186To198

private theorem replay132To198 :
    ∀ i, 132 ≤ i → i < 198 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay132To168 replay168To198

private theorem replay198To204 :
    ∀ i, 198 ≤ i → i < 204 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 198) (count := 6) rfl

private theorem replay204To210 :
    ∀ i, 204 ≤ i → i < 210 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 204) (count := 6) rfl

private theorem replay198To210 :
    ∀ i, 198 ≤ i → i < 210 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay198To204 replay204To210

private theorem replay210To216 :
    ∀ i, 210 ≤ i → i < 216 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 210) (count := 6) rfl

private theorem replay198To216 :
    ∀ i, 198 ≤ i → i < 216 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay198To210 replay210To216

private theorem replay216To222 :
    ∀ i, 216 ≤ i → i < 222 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 216) (count := 6) rfl

private theorem replay222To228 :
    ∀ i, 222 ≤ i → i < 228 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 222) (count := 6) rfl

private theorem replay216To228 :
    ∀ i, 216 ≤ i → i < 228 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay216To222 replay222To228

private theorem replay228To234 :
    ∀ i, 228 ≤ i → i < 234 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 228) (count := 6) rfl

private theorem replay216To234 :
    ∀ i, 216 ≤ i → i < 234 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay216To228 replay228To234

private theorem replay198To234 :
    ∀ i, 198 ≤ i → i < 234 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay198To216 replay216To234

private theorem replay234To240 :
    ∀ i, 234 ≤ i → i < 240 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 234) (count := 6) rfl

private theorem replay240To246 :
    ∀ i, 240 ≤ i → i < 246 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 240) (count := 6) rfl

private theorem replay234To246 :
    ∀ i, 234 ≤ i → i < 246 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay234To240 replay240To246

private theorem replay246To252 :
    ∀ i, 246 ≤ i → i < 252 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 246) (count := 6) rfl

private theorem replay234To252 :
    ∀ i, 234 ≤ i → i < 252 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay234To246 replay246To252

private theorem replay252To258 :
    ∀ i, 252 ≤ i → i < 258 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 252) (count := 6) rfl

private theorem replay258To264 :
    ∀ i, 258 ≤ i → i < 264 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 258) (count := 6) rfl

private theorem replay252To264 :
    ∀ i, 252 ≤ i → i < 264 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay252To258 replay258To264

private theorem replay234To264 :
    ∀ i, 234 ≤ i → i < 264 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay234To252 replay252To264

private theorem replay198To264 :
    ∀ i, 198 ≤ i → i < 264 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay198To234 replay234To264

private theorem replay132To264 :
    ∀ i, 132 ≤ i → i < 264 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay132To198 replay198To264

private theorem replay0To264 :
    ∀ i, 0 ≤ i → i < 264 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay0To132 replay132To264

private theorem replay264To270 :
    ∀ i, 264 ≤ i → i < 270 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 264) (count := 6) rfl

private theorem replay270To276 :
    ∀ i, 270 ≤ i → i < 276 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 270) (count := 6) rfl

private theorem replay264To276 :
    ∀ i, 264 ≤ i → i < 276 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay264To270 replay270To276

private theorem replay276To282 :
    ∀ i, 276 ≤ i → i < 282 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 276) (count := 6) rfl

private theorem replay264To282 :
    ∀ i, 264 ≤ i → i < 282 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay264To276 replay276To282

private theorem replay282To288 :
    ∀ i, 282 ≤ i → i < 288 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 282) (count := 6) rfl

private theorem replay288To294 :
    ∀ i, 288 ≤ i → i < 294 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 288) (count := 6) rfl

private theorem replay282To294 :
    ∀ i, 282 ≤ i → i < 294 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay282To288 replay288To294

private theorem replay294To300 :
    ∀ i, 294 ≤ i → i < 300 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 294) (count := 6) rfl

private theorem replay282To300 :
    ∀ i, 282 ≤ i → i < 300 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay282To294 replay294To300

private theorem replay264To300 :
    ∀ i, 264 ≤ i → i < 300 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay264To282 replay282To300

private theorem replay300To306 :
    ∀ i, 300 ≤ i → i < 306 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 300) (count := 6) rfl

private theorem replay306To312 :
    ∀ i, 306 ≤ i → i < 312 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 306) (count := 6) rfl

private theorem replay300To312 :
    ∀ i, 300 ≤ i → i < 312 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay300To306 replay306To312

private theorem replay312To318 :
    ∀ i, 312 ≤ i → i < 318 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 312) (count := 6) rfl

private theorem replay300To318 :
    ∀ i, 300 ≤ i → i < 318 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay300To312 replay312To318

private theorem replay318To324 :
    ∀ i, 318 ≤ i → i < 324 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 318) (count := 6) rfl

private theorem replay324To330 :
    ∀ i, 324 ≤ i → i < 330 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 324) (count := 6) rfl

private theorem replay318To330 :
    ∀ i, 318 ≤ i → i < 330 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay318To324 replay324To330

private theorem replay300To330 :
    ∀ i, 300 ≤ i → i < 330 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay300To318 replay318To330

private theorem replay264To330 :
    ∀ i, 264 ≤ i → i < 330 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay264To300 replay300To330

private theorem replay330To336 :
    ∀ i, 330 ≤ i → i < 336 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 330) (count := 6) rfl

private theorem replay336To342 :
    ∀ i, 336 ≤ i → i < 342 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 336) (count := 6) rfl

private theorem replay330To342 :
    ∀ i, 330 ≤ i → i < 342 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay330To336 replay336To342

private theorem replay342To348 :
    ∀ i, 342 ≤ i → i < 348 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 342) (count := 6) rfl

private theorem replay330To348 :
    ∀ i, 330 ≤ i → i < 348 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay330To342 replay342To348

private theorem replay348To354 :
    ∀ i, 348 ≤ i → i < 354 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 348) (count := 6) rfl

private theorem replay354To360 :
    ∀ i, 354 ≤ i → i < 360 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 354) (count := 6) rfl

private theorem replay348To360 :
    ∀ i, 348 ≤ i → i < 360 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay348To354 replay354To360

private theorem replay360To366 :
    ∀ i, 360 ≤ i → i < 366 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 360) (count := 6) rfl

private theorem replay348To366 :
    ∀ i, 348 ≤ i → i < 366 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay348To360 replay360To366

private theorem replay330To366 :
    ∀ i, 330 ≤ i → i < 366 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay330To348 replay348To366

private theorem replay366To372 :
    ∀ i, 366 ≤ i → i < 372 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 366) (count := 6) rfl

private theorem replay372To378 :
    ∀ i, 372 ≤ i → i < 378 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 372) (count := 6) rfl

private theorem replay366To378 :
    ∀ i, 366 ≤ i → i < 378 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay366To372 replay372To378

private theorem replay378To384 :
    ∀ i, 378 ≤ i → i < 384 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 378) (count := 6) rfl

private theorem replay366To384 :
    ∀ i, 366 ≤ i → i < 384 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay366To378 replay378To384

private theorem replay384To390 :
    ∀ i, 384 ≤ i → i < 390 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 384) (count := 6) rfl

private theorem replay390To396 :
    ∀ i, 390 ≤ i → i < 396 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 390) (count := 6) rfl

private theorem replay384To396 :
    ∀ i, 384 ≤ i → i < 396 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay384To390 replay390To396

private theorem replay366To396 :
    ∀ i, 366 ≤ i → i < 396 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay366To384 replay384To396

private theorem replay330To396 :
    ∀ i, 330 ≤ i → i < 396 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay330To366 replay366To396

private theorem replay264To396 :
    ∀ i, 264 ≤ i → i < 396 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay264To330 replay330To396

private theorem replay396To402 :
    ∀ i, 396 ≤ i → i < 402 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 396) (count := 6) rfl

private theorem replay402To408 :
    ∀ i, 402 ≤ i → i < 408 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 402) (count := 6) rfl

private theorem replay396To408 :
    ∀ i, 396 ≤ i → i < 408 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay396To402 replay402To408

private theorem replay408To414 :
    ∀ i, 408 ≤ i → i < 414 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 408) (count := 6) rfl

private theorem replay396To414 :
    ∀ i, 396 ≤ i → i < 414 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay396To408 replay408To414

private theorem replay414To420 :
    ∀ i, 414 ≤ i → i < 420 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 414) (count := 6) rfl

private theorem replay420To426 :
    ∀ i, 420 ≤ i → i < 426 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 420) (count := 6) rfl

private theorem replay414To426 :
    ∀ i, 414 ≤ i → i < 426 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay414To420 replay420To426

private theorem replay426To432 :
    ∀ i, 426 ≤ i → i < 432 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 426) (count := 6) rfl

private theorem replay414To432 :
    ∀ i, 414 ≤ i → i < 432 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay414To426 replay426To432

private theorem replay396To432 :
    ∀ i, 396 ≤ i → i < 432 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay396To414 replay414To432

private theorem replay432To438 :
    ∀ i, 432 ≤ i → i < 438 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 432) (count := 6) rfl

private theorem replay438To444 :
    ∀ i, 438 ≤ i → i < 444 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 438) (count := 6) rfl

private theorem replay432To444 :
    ∀ i, 432 ≤ i → i < 444 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay432To438 replay438To444

private theorem replay444To450 :
    ∀ i, 444 ≤ i → i < 450 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 444) (count := 6) rfl

private theorem replay432To450 :
    ∀ i, 432 ≤ i → i < 450 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay432To444 replay444To450

private theorem replay450To456 :
    ∀ i, 450 ≤ i → i < 456 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 450) (count := 6) rfl

private theorem replay456To462 :
    ∀ i, 456 ≤ i → i < 462 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 456) (count := 6) rfl

private theorem replay450To462 :
    ∀ i, 450 ≤ i → i < 462 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay450To456 replay456To462

private theorem replay432To462 :
    ∀ i, 432 ≤ i → i < 462 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay432To450 replay450To462

private theorem replay396To462 :
    ∀ i, 396 ≤ i → i < 462 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay396To432 replay432To462

private theorem replay462To468 :
    ∀ i, 462 ≤ i → i < 468 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 462) (count := 6) rfl

private theorem replay468To474 :
    ∀ i, 468 ≤ i → i < 474 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 468) (count := 6) rfl

private theorem replay462To474 :
    ∀ i, 462 ≤ i → i < 474 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay462To468 replay468To474

private theorem replay474To480 :
    ∀ i, 474 ≤ i → i < 480 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 474) (count := 6) rfl

private theorem replay462To480 :
    ∀ i, 462 ≤ i → i < 480 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay462To474 replay474To480

private theorem replay480To486 :
    ∀ i, 480 ≤ i → i < 486 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 480) (count := 6) rfl

private theorem replay486To492 :
    ∀ i, 486 ≤ i → i < 492 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 486) (count := 6) rfl

private theorem replay480To492 :
    ∀ i, 480 ≤ i → i < 492 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay480To486 replay486To492

private theorem replay462To492 :
    ∀ i, 462 ≤ i → i < 492 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay462To480 replay480To492

private theorem replay492To498 :
    ∀ i, 492 ≤ i → i < 498 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 492) (count := 6) rfl

private theorem replay498To504 :
    ∀ i, 498 ≤ i → i < 504 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 498) (count := 6) rfl

private theorem replay492To504 :
    ∀ i, 492 ≤ i → i < 504 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay492To498 replay498To504

private theorem replay504To510 :
    ∀ i, 504 ≤ i → i < 510 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 504) (count := 6) rfl

private theorem replay492To510 :
    ∀ i, 492 ≤ i → i < 510 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay492To504 replay504To510

private theorem replay510To516 :
    ∀ i, 510 ≤ i → i < 516 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 510) (count := 6) rfl

private theorem replay516To522 :
    ∀ i, 516 ≤ i → i < 522 → checkCatalogWitness i (catalogWitness i) = true :=
  checkBlock_sound (start := 516) (count := 6) rfl

private theorem replay510To522 :
    ∀ i, 510 ≤ i → i < 522 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay510To516 replay516To522

private theorem replay492To522 :
    ∀ i, 492 ≤ i → i < 522 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay492To510 replay510To522

private theorem replay462To522 :
    ∀ i, 462 ≤ i → i < 522 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay462To492 replay492To522

private theorem replay396To522 :
    ∀ i, 396 ≤ i → i < 522 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay396To462 replay462To522

private theorem replay264To522 :
    ∀ i, 264 ≤ i → i < 522 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay264To396 replay396To522

theorem catalogWitness_checked :
    ∀ i, 0 ≤ i → i < 522 → checkCatalogWitness i (catalogWitness i) = true :=
  replay_split replay0To264 replay264To522

/-- Every red–blue coloring on seven vertices has a target chain for `E?ro`. -/
theorem ero_forces : TargetForces ero 7 := by
  intro R
  classical
  obtain ⟨i, hi, hr⟩ := cover7 (edgeColoring R)
  exact checkWitness_sound eroEdges ero_ne ero_distinct R
    (catalogWitness_checked i (Nat.zero_le _) hi) hr

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 196

end D5.S3.Combinatorics.Graph.Coloring.YoshidaSeven
