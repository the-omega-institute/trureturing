/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block2/Roots4352
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block2/Roots4352.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots4352

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 8203), (1, leaf 8204)],
  branch [(0, leaf 8205), (1, leaf 8206)],
  branch [(0, leaf 8207), (1, leaf 8206)],
  branch [(0, leaf 8208), (1, leaf 8209), (3, leaf 8210), (7, leaf 8211)],
  branch [(0, leaf 8212), (1, leaf 8206)],
  branch [(0, leaf 8205), (1, leaf 8206)],
  branch [(0, leaf 8213), (1, leaf 8214), (3, leaf 8215), (7, leaf 8216)],
  branch [(0, leaf 8205), (1, leaf 8206)],
  branch [(0, leaf 8217), (1, leaf 8218)],
  branch [(0, leaf 8203), (1, leaf 8204)],
  branch [(0, leaf 8219), (1, leaf 8206)],
  branch [(0, leaf 8220), (1, leaf 8221)],
  branch [(0, leaf 8222), (1, leaf 8223)],
  branch [(0, leaf 8203), (1, leaf 8204)],
  branch [(0, leaf 8224), (1, leaf 8206)],
  branch [(0, leaf 8203), (1, leaf 8204)],
  branch [(0, leaf 8205), (1, leaf 8206)],
  branch [(0, leaf 8217), (1, leaf 8218)],
  branch [(0, leaf 8203), (1, leaf 8204)],
  branch [(0, leaf 8225), (1, leaf 8226)],
  branch [(0, leaf 8227), (1, leaf 8228)],
  branch [(0, leaf 8229), (1, leaf 8230)],
  branch [(0, leaf 8225), (1, leaf 8226)],
  branch [(0, leaf 8227), (1, leaf 8228)],
  branch [(0, leaf 8231), (1, leaf 8232)],
  branch [(0, leaf 8233), (1, leaf 8234), (2, leaf 8235), (3, leaf 8236), (7, leaf 8237), (15, leaf
    8238)],
  branch [(0, leaf 8239), (1, leaf 8240)],
  branch [(0, leaf 8231), (1, leaf 8232)],
  branch [(0, leaf 8241), (1, leaf 8242)],
  branch [(0, leaf 8241), (1, leaf 8242)],
  branch [(0, leaf 8243), (1, leaf 8244), (3, leaf 8245), (7, leaf 8246), (15, leaf 8247)],
  branch [(0, leaf 7297), (1, leaf 8248), (3, leaf 7299), (7, leaf 8249), (15, leaf 8250)],
  branch [(0, leaf 8251), (1, leaf 8252)],
  branch [(0, leaf 8253), (1, leaf 8254), (3, leaf 8255), (7, leaf 8256), (15, leaf 8257)],
  branch [(0, leaf 8243), (1, leaf 8258), (3, leaf 8259), (7, leaf 8246), (15, leaf 8247)],
  branch [(0, leaf 8260), (1, leaf 8252)],
  branch [(0, leaf 8261), (1, leaf 8252)],
  branch [(0, leaf 8260), (1, leaf 8262), (3, leaf 8263), (7, leaf 8264), (15, leaf 8247)],
  branch [(0, leaf 8265), (1, leaf 8252)],
  branch [(0, leaf 8266), (1, leaf 8267)],
  branch [(0, leaf 8268), (1, leaf 8269), (3, leaf 8270), (7, leaf 8271), (15, leaf 8250)],
  branch [(0, leaf 8272), (1, leaf 8252)],
  branch [(0, leaf 8273), (1, leaf 8274)],
  branch [(0, leaf 8275), (1, leaf 8276), (3, leaf 8270), (7, leaf 8277), (15, leaf 8250)],
  branch [(0, leaf 8278), (1, leaf 8279)],
  branch [(0, leaf 8280), (1, leaf 8281)],
  branch [(0, leaf 8282), (1, leaf 8252)],
  branch [(0, leaf 8243), (1, leaf 8244), (3, leaf 8245), (7, leaf 8246), (15, leaf 8247)],
  branch [(0, leaf 8260), (1, leaf 8252)],
  branch [(0, leaf 8283), (1, leaf 8284)],
  branch [(0, leaf 8266), (1, leaf 8267)],
  branch [(0, leaf 8285), (2, leaf 8286)],
  branch [(0, leaf 8287), (1, leaf 8288)],
  branch [(0, leaf 8289), (1, leaf 8290)],
  branch [(0, leaf 8291), (1, leaf 8292)],
  branch [(0, leaf 8293), (1, leaf 8294)],
  branch [(0, leaf 8287), (1, leaf 8295)],
  branch [(0, leaf 8296), (1, leaf 8290)],
  branch [(0, leaf 8297), (1, leaf 8290)],
  branch [(0, leaf 8289), (1, leaf 8290)],
  branch [(0, leaf 8298), (1, leaf 8299)],
  branch [(0, leaf 8293), (1, leaf 8294)],
  branch [(0, leaf 8297), (1, leaf 8290)],
  branch [(0, leaf 8289), (1, leaf 8290)],
  branch [(0, leaf 8298), (1, leaf 8299)],
  branch [(0, leaf 8289), (1, leaf 8290)],
  branch [(0, leaf 8298), (1, leaf 8299)],
  branch [(0, leaf 8298), (1, leaf 8300)],
  branch [(0, leaf 8301), (1, leaf 8302)],
  branch [(0, leaf 8303), (1, leaf 8304)],
  branch [(0, leaf 8291), (1, leaf 8292)],
  branch [(0, leaf 8287), (1, leaf 8295)],
  branch [(0, leaf 8305), (1, leaf 8290)],
  branch [(0, leaf 8303), (1, leaf 8304)],
  branch [(0, leaf 8291), (1, leaf 8292)],
  branch [(0, leaf 8293), (1, leaf 8294)],
  branch [(0, leaf 8287), (1, leaf 8295)],
  branch [(0, leaf 8306), (1, leaf 8290)],
  branch [(0, leaf 8291), (1, leaf 8292)],
  branch [(0, leaf 8293), (1, leaf 8294)],
  branch [(0, leaf 8287), (1, leaf 8295)],
  branch [(0, leaf 8296), (1, leaf 8290)],
  branch [(0, leaf 8287), (1, leaf 8295)],
  branch [(0, leaf 8297), (1, leaf 8290)],
  branch [(0, leaf 8289), (1, leaf 8290)],
  branch [(0, leaf 8298), (1, leaf 8299)],
  branch [(0, leaf 8307), (1, leaf 8308)],
  branch [(0, leaf 8301), (1, leaf 8302)],
  branch [(0, leaf 8303), (1, leaf 8304)],
  branch [(0, leaf 8287), (1, leaf 8295)],
  branch [(0, leaf 8309), (2, leaf 8310)],
  branch [(0, leaf 8311), (1, leaf 8312)],
  branch [(0, leaf 7354), (1, leaf 8313)],
  branch [(0, leaf 8314), (1, leaf 8315)],
  branch [(0, leaf 8316), (1, leaf 8317)],
  branch [(0, leaf 8318), (1, leaf 8315)],
  branch [(0, leaf 8319), (1, leaf 8320)],
  branch [(0, leaf 8289), (1, leaf 8315)],
  branch [(0, leaf 7359), (1, leaf 8315)],
  branch [(0, leaf 8316), (1, leaf 8317)],
  branch [(0, leaf 8319), (1, leaf 8321)],
  branch [(0, leaf 8318), (1, leaf 8315)],
  branch [(0, leaf 8319), (1, leaf 8320)],
  branch [(0, leaf 8289), (1, leaf 8315)],
  branch [(0, leaf 8322), (1, leaf 8323)],
  branch [(0, leaf 8319), (1, leaf 8324)],
  branch [(0, leaf 8289), (1, leaf 8315)],
  branch [(0, leaf 8322), (1, leaf 8325)],
  branch [(0, leaf 8326), (1, leaf 8327)],
  branch [(0, leaf 8311), (1, leaf 8312)],
  branch [(0, leaf 8316), (1, leaf 8317)],
  branch [(0, leaf 8328), (1, leaf 8315)],
  branch [(0, leaf 7354), (1, leaf 8313)],
  branch [(0, leaf 8311), (1, leaf 8312)],
  branch [(0, leaf 8316), (1, leaf 8317)],
  branch [(0, leaf 8319), (1, leaf 8321)],
  branch [(0, leaf 8314), (1, leaf 8315)],
  branch [(0, leaf 8318), (1, leaf 8315)],
  branch [(0, leaf 8319), (1, leaf 8320)],
  branch [(0, leaf 8289), (1, leaf 8315)],
  branch [(0, leaf 8329), (1, leaf 8330)],
  branch [(0, leaf 8326), (1, leaf 8327)],
  branch [(0, leaf 8331), (2, leaf 8332)],
  branch [(0, leaf 8333), (1, leaf 8334)],
  branch [(0, leaf 8335), (1, leaf 8334)],
  branch [(0, leaf 8336), (1, leaf 8337)],
  branch [(0, leaf 8305), (1, leaf 8334)],
  branch [(0, leaf 8338), (1, leaf 8339)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 4352) (leaf 0))

private theorem checked4352_4356 (i : Nat) (hl : 4352 ≤ i) (hh : i < 4356) :
    checkRoot i = true :=
  checkBlock_sound (start := 4352) (count := 4) rfl i hl hh
private theorem checked4356_4360 (i : Nat) (hl : 4356 ≤ i) (hh : i < 4360) :
    checkRoot i = true :=
  checkBlock_sound (start := 4356) (count := 4) rfl i hl hh
private theorem checked4352_4360 (i : Nat) (hl : 4352 ≤ i) (hh : i < 4360) :
    checkRoot i = true :=
  replay_split checked4352_4356 checked4356_4360 i hl hh
private theorem checked4360_4364 (i : Nat) (hl : 4360 ≤ i) (hh : i < 4364) :
    checkRoot i = true :=
  checkBlock_sound (start := 4360) (count := 4) rfl i hl hh
private theorem checked4364_4368 (i : Nat) (hl : 4364 ≤ i) (hh : i < 4368) :
    checkRoot i = true :=
  checkBlock_sound (start := 4364) (count := 4) rfl i hl hh
private theorem checked4360_4368 (i : Nat) (hl : 4360 ≤ i) (hh : i < 4368) :
    checkRoot i = true :=
  replay_split checked4360_4364 checked4364_4368 i hl hh
private theorem checked4352_4368 (i : Nat) (hl : 4352 ≤ i) (hh : i < 4368) :
    checkRoot i = true :=
  replay_split checked4352_4360 checked4360_4368 i hl hh
private theorem checked4368_4372 (i : Nat) (hl : 4368 ≤ i) (hh : i < 4372) :
    checkRoot i = true :=
  checkBlock_sound (start := 4368) (count := 4) rfl i hl hh
private theorem checked4372_4376 (i : Nat) (hl : 4372 ≤ i) (hh : i < 4376) :
    checkRoot i = true :=
  checkBlock_sound (start := 4372) (count := 4) rfl i hl hh
private theorem checked4368_4376 (i : Nat) (hl : 4368 ≤ i) (hh : i < 4376) :
    checkRoot i = true :=
  replay_split checked4368_4372 checked4372_4376 i hl hh
private theorem checked4376_4380 (i : Nat) (hl : 4376 ≤ i) (hh : i < 4380) :
    checkRoot i = true :=
  checkBlock_sound (start := 4376) (count := 4) rfl i hl hh
private theorem checked4380_4384 (i : Nat) (hl : 4380 ≤ i) (hh : i < 4384) :
    checkRoot i = true :=
  checkBlock_sound (start := 4380) (count := 4) rfl i hl hh
private theorem checked4376_4384 (i : Nat) (hl : 4376 ≤ i) (hh : i < 4384) :
    checkRoot i = true :=
  replay_split checked4376_4380 checked4380_4384 i hl hh
private theorem checked4368_4384 (i : Nat) (hl : 4368 ≤ i) (hh : i < 4384) :
    checkRoot i = true :=
  replay_split checked4368_4376 checked4376_4384 i hl hh
private theorem checked4352_4384 (i : Nat) (hl : 4352 ≤ i) (hh : i < 4384) :
    checkRoot i = true :=
  replay_split checked4352_4368 checked4368_4384 i hl hh
private theorem checked4384_4388 (i : Nat) (hl : 4384 ≤ i) (hh : i < 4388) :
    checkRoot i = true :=
  checkBlock_sound (start := 4384) (count := 4) rfl i hl hh
private theorem checked4388_4392 (i : Nat) (hl : 4388 ≤ i) (hh : i < 4392) :
    checkRoot i = true :=
  checkBlock_sound (start := 4388) (count := 4) rfl i hl hh
private theorem checked4384_4392 (i : Nat) (hl : 4384 ≤ i) (hh : i < 4392) :
    checkRoot i = true :=
  replay_split checked4384_4388 checked4388_4392 i hl hh
private theorem checked4392_4396 (i : Nat) (hl : 4392 ≤ i) (hh : i < 4396) :
    checkRoot i = true :=
  checkBlock_sound (start := 4392) (count := 4) rfl i hl hh
private theorem checked4396_4400 (i : Nat) (hl : 4396 ≤ i) (hh : i < 4400) :
    checkRoot i = true :=
  checkBlock_sound (start := 4396) (count := 4) rfl i hl hh
private theorem checked4392_4400 (i : Nat) (hl : 4392 ≤ i) (hh : i < 4400) :
    checkRoot i = true :=
  replay_split checked4392_4396 checked4396_4400 i hl hh
private theorem checked4384_4400 (i : Nat) (hl : 4384 ≤ i) (hh : i < 4400) :
    checkRoot i = true :=
  replay_split checked4384_4392 checked4392_4400 i hl hh
private theorem checked4400_4404 (i : Nat) (hl : 4400 ≤ i) (hh : i < 4404) :
    checkRoot i = true :=
  checkBlock_sound (start := 4400) (count := 4) rfl i hl hh
private theorem checked4404_4408 (i : Nat) (hl : 4404 ≤ i) (hh : i < 4408) :
    checkRoot i = true :=
  checkBlock_sound (start := 4404) (count := 4) rfl i hl hh
private theorem checked4400_4408 (i : Nat) (hl : 4400 ≤ i) (hh : i < 4408) :
    checkRoot i = true :=
  replay_split checked4400_4404 checked4404_4408 i hl hh
private theorem checked4408_4412 (i : Nat) (hl : 4408 ≤ i) (hh : i < 4412) :
    checkRoot i = true :=
  checkBlock_sound (start := 4408) (count := 4) rfl i hl hh
private theorem checked4412_4416 (i : Nat) (hl : 4412 ≤ i) (hh : i < 4416) :
    checkRoot i = true :=
  checkBlock_sound (start := 4412) (count := 4) rfl i hl hh
private theorem checked4408_4416 (i : Nat) (hl : 4408 ≤ i) (hh : i < 4416) :
    checkRoot i = true :=
  replay_split checked4408_4412 checked4412_4416 i hl hh
private theorem checked4400_4416 (i : Nat) (hl : 4400 ≤ i) (hh : i < 4416) :
    checkRoot i = true :=
  replay_split checked4400_4408 checked4408_4416 i hl hh
private theorem checked4384_4416 (i : Nat) (hl : 4384 ≤ i) (hh : i < 4416) :
    checkRoot i = true :=
  replay_split checked4384_4400 checked4400_4416 i hl hh
private theorem checked4352_4416 (i : Nat) (hl : 4352 ≤ i) (hh : i < 4416) :
    checkRoot i = true :=
  replay_split checked4352_4384 checked4384_4416 i hl hh
private theorem checked4416_4420 (i : Nat) (hl : 4416 ≤ i) (hh : i < 4420) :
    checkRoot i = true :=
  checkBlock_sound (start := 4416) (count := 4) rfl i hl hh
private theorem checked4420_4424 (i : Nat) (hl : 4420 ≤ i) (hh : i < 4424) :
    checkRoot i = true :=
  checkBlock_sound (start := 4420) (count := 4) rfl i hl hh
private theorem checked4416_4424 (i : Nat) (hl : 4416 ≤ i) (hh : i < 4424) :
    checkRoot i = true :=
  replay_split checked4416_4420 checked4420_4424 i hl hh
private theorem checked4424_4428 (i : Nat) (hl : 4424 ≤ i) (hh : i < 4428) :
    checkRoot i = true :=
  checkBlock_sound (start := 4424) (count := 4) rfl i hl hh
private theorem checked4428_4432 (i : Nat) (hl : 4428 ≤ i) (hh : i < 4432) :
    checkRoot i = true :=
  checkBlock_sound (start := 4428) (count := 4) rfl i hl hh
private theorem checked4424_4432 (i : Nat) (hl : 4424 ≤ i) (hh : i < 4432) :
    checkRoot i = true :=
  replay_split checked4424_4428 checked4428_4432 i hl hh
private theorem checked4416_4432 (i : Nat) (hl : 4416 ≤ i) (hh : i < 4432) :
    checkRoot i = true :=
  replay_split checked4416_4424 checked4424_4432 i hl hh
private theorem checked4432_4436 (i : Nat) (hl : 4432 ≤ i) (hh : i < 4436) :
    checkRoot i = true :=
  checkBlock_sound (start := 4432) (count := 4) rfl i hl hh
private theorem checked4436_4440 (i : Nat) (hl : 4436 ≤ i) (hh : i < 4440) :
    checkRoot i = true :=
  checkBlock_sound (start := 4436) (count := 4) rfl i hl hh
private theorem checked4432_4440 (i : Nat) (hl : 4432 ≤ i) (hh : i < 4440) :
    checkRoot i = true :=
  replay_split checked4432_4436 checked4436_4440 i hl hh
private theorem checked4440_4444 (i : Nat) (hl : 4440 ≤ i) (hh : i < 4444) :
    checkRoot i = true :=
  checkBlock_sound (start := 4440) (count := 4) rfl i hl hh
private theorem checked4444_4448 (i : Nat) (hl : 4444 ≤ i) (hh : i < 4448) :
    checkRoot i = true :=
  checkBlock_sound (start := 4444) (count := 4) rfl i hl hh
private theorem checked4440_4448 (i : Nat) (hl : 4440 ≤ i) (hh : i < 4448) :
    checkRoot i = true :=
  replay_split checked4440_4444 checked4444_4448 i hl hh
private theorem checked4432_4448 (i : Nat) (hl : 4432 ≤ i) (hh : i < 4448) :
    checkRoot i = true :=
  replay_split checked4432_4440 checked4440_4448 i hl hh
private theorem checked4416_4448 (i : Nat) (hl : 4416 ≤ i) (hh : i < 4448) :
    checkRoot i = true :=
  replay_split checked4416_4432 checked4432_4448 i hl hh
private theorem checked4448_4452 (i : Nat) (hl : 4448 ≤ i) (hh : i < 4452) :
    checkRoot i = true :=
  checkBlock_sound (start := 4448) (count := 4) rfl i hl hh
private theorem checked4452_4456 (i : Nat) (hl : 4452 ≤ i) (hh : i < 4456) :
    checkRoot i = true :=
  checkBlock_sound (start := 4452) (count := 4) rfl i hl hh
private theorem checked4448_4456 (i : Nat) (hl : 4448 ≤ i) (hh : i < 4456) :
    checkRoot i = true :=
  replay_split checked4448_4452 checked4452_4456 i hl hh
private theorem checked4456_4460 (i : Nat) (hl : 4456 ≤ i) (hh : i < 4460) :
    checkRoot i = true :=
  checkBlock_sound (start := 4456) (count := 4) rfl i hl hh
private theorem checked4460_4464 (i : Nat) (hl : 4460 ≤ i) (hh : i < 4464) :
    checkRoot i = true :=
  checkBlock_sound (start := 4460) (count := 4) rfl i hl hh
private theorem checked4456_4464 (i : Nat) (hl : 4456 ≤ i) (hh : i < 4464) :
    checkRoot i = true :=
  replay_split checked4456_4460 checked4460_4464 i hl hh
private theorem checked4448_4464 (i : Nat) (hl : 4448 ≤ i) (hh : i < 4464) :
    checkRoot i = true :=
  replay_split checked4448_4456 checked4456_4464 i hl hh
private theorem checked4464_4468 (i : Nat) (hl : 4464 ≤ i) (hh : i < 4468) :
    checkRoot i = true :=
  checkBlock_sound (start := 4464) (count := 4) rfl i hl hh
private theorem checked4468_4472 (i : Nat) (hl : 4468 ≤ i) (hh : i < 4472) :
    checkRoot i = true :=
  checkBlock_sound (start := 4468) (count := 4) rfl i hl hh
private theorem checked4464_4472 (i : Nat) (hl : 4464 ≤ i) (hh : i < 4472) :
    checkRoot i = true :=
  replay_split checked4464_4468 checked4468_4472 i hl hh
private theorem checked4472_4476 (i : Nat) (hl : 4472 ≤ i) (hh : i < 4476) :
    checkRoot i = true :=
  checkBlock_sound (start := 4472) (count := 4) rfl i hl hh
private theorem checked4476_4480 (i : Nat) (hl : 4476 ≤ i) (hh : i < 4480) :
    checkRoot i = true :=
  checkBlock_sound (start := 4476) (count := 4) rfl i hl hh
private theorem checked4472_4480 (i : Nat) (hl : 4472 ≤ i) (hh : i < 4480) :
    checkRoot i = true :=
  replay_split checked4472_4476 checked4476_4480 i hl hh
private theorem checked4464_4480 (i : Nat) (hl : 4464 ≤ i) (hh : i < 4480) :
    checkRoot i = true :=
  replay_split checked4464_4472 checked4472_4480 i hl hh
private theorem checked4448_4480 (i : Nat) (hl : 4448 ≤ i) (hh : i < 4480) :
    checkRoot i = true :=
  replay_split checked4448_4464 checked4464_4480 i hl hh
private theorem checked4416_4480 (i : Nat) (hl : 4416 ≤ i) (hh : i < 4480) :
    checkRoot i = true :=
  replay_split checked4416_4448 checked4448_4480 i hl hh
private theorem checked4352_4480 (i : Nat) (hl : 4352 ≤ i) (hh : i < 4480) :
    checkRoot i = true :=
  replay_split checked4352_4416 checked4416_4480 i hl hh

theorem covered (i : Nat) (hl : 4352 ≤ i)
    (hh : i < 4480) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked4352_4480 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots4352
