# Five-dimensional fibres of the triangle-complement contact graph

## Abstract

Forbidden parity corrections constrain how the two components can occupy adjacent fibres.

In the seven-axis triangle-complement case of Hong, Wu and Xia's Problem 2, freeze the four clique axes. The three independent active axes and the two inactive axes remain free. The sixteen fibres are indexed by the four-cube. https://arxiv.org/html/2610.09483v1#Thmproblem2

**Theorem 1.1 (Forbidden translations pack into the adjacent fibre).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9InactiveContactFibre.adjacent_fibre_capacity`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9InactiveContactFibre.adjacent_fibre_capacity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A flip of the frozen axis moves to the adjacent fibre. Each forbidden free-axis correction restores the chosen parity and sends occupied points into positions excluded from the opposite component. Two different corrections differ by the involution that flips both free axes.

**Theorem 1.2 (The two translations of a mixed bank overlap in at most two points).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9PureFibreEdgeCapacity.adjacent_fibre_majority_hole_capacity`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9PureFibreEdgeCapacity.adjacent_fibre_majority_hole_capacity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Inside a mixed fibre the two banks have cross-distance four on the chosen parity. A point in the second bank certifies that the first bank lies among the five neighbours of its free-coordinate antipode.

The forbidden corrections translate the first bank into neighbourhoods of distinct centres. Two cube vertices share at most two neighbours. A bank of size m therefore excludes at least twice m minus two positions from the opposite bank in the adjacent fibre. A bank of size five excludes at least eight positions.

**Theorem 1.3 (At most eleven mixed fibres and at least five occupied pure fibres).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9InactiveContactFibre.five_axis_fibre_counts`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9InactiveContactFibre.five_axis_fibre_counts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A mixed fibre holds at most six points on the chosen parity. An occupied pure fibre adjacent to a mixed fibre has at least two holes because a point of the opposite component forbids two distinct positions.

With twelve mixed fibres, each of the four remaining patterns has a mixed neighbour. The capacity is at most 12 times 6 plus 4 times 14, which is 128. With eleven mixed fibres, at most one of the other five patterns has all four neighbours among those five. Four occupied pure fibres can then contribute at most 16 plus 3 times 14, which again falls short of 129 after adding the mixed capacity.

**Theorem 1.4 (A mixed fibre contributes at most fifteen edges in the free directions).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9InactiveContactFibre.mixed_five_axis_fibre_edge_capacity`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9InactiveContactFibre.mixed_five_axis_fibre_edge_capacity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A fibre with at most five occupied points on the chosen parity contributes at most fifteen edges by the degree bound. At occupancy six, the two components contribute one and five points. The five points are the free-coordinate neighbours of the singleton's antipode.

The antipode has five selected neighbours and is excluded by the degree bound. Each remaining edge from those five points comes from a selected double flip of the antipode. Signed flip anticommutation puts the two corresponding directions in opposite sign classes. Among five directions there are at most twelve ordered pairs across those classes, and the singleton contributes at most three more edges.

**Theorem 1.5 (Five occupied pure fibres force eleven mixed fibres).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9PureFibreEdgeCapacity.five_pure_forces_eleven_mixed`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9PureFibreEdgeCapacity.five_pure_forces_eleven_mixed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Cubic regularity puts 129 selected vertices on each parity. The equal direction counts give 43 edges per axis and 215 edges in the five free directions.

If exactly five fibres are occupied and pure and at most ten are mixed, the pure fibres have at most eleven holes in total. At least four of them adjoin a mixed fibre and therefore have at least two holes. With up to three holes in a pure fibre, any selected vertex of the opposite parity must neighbour at least two holes. Two holes have at most two common neighbours. Three holes have at most four distinct vertices adjacent to two of them, because any three intersecting pairs of their neighbourhoods have a common vertex.

The resulting capacity of the pure fibres is at most sixty free edges. The mixed fibres contribute at most 150, so the total falls short of 215.

**Theorem 1.6 (A missing centre sharpens the two- and three-hole edge bounds).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9PureFibreEdgeCapacity.adjacent_fibre_small_hole_edge_capacity`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9PureFibreEdgeCapacity.adjacent_fibre_small_hole_edge_capacity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Flipping a frozen coordinate sends a selected point of the other component into the fibre. Separation forbids the resulting centre. The two forbidden parity corrections also remove two distinct free neighbours of that centre.

Every selected centre across the parity cut needs at least two holes among its five neighbours. The forced missing centre already occupies one position in the count of possible centres. The remaining centres contribute at most three free edges each, giving three edges at two holes and nine at three holes.

**Theorem 1.7 (The signed energy bounds free edges by the parity holes).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9PureFibreEdgeCapacity.five_axis_hole_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9PureFibreEdgeCapacity.five_axis_hole_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a balanced component in a five-axis fibre, write n for the selected size on the chosen parity, q for the opposite selected size, and e for the number of free edges. Balancing the two constant weights in the signed cut inequality gives a bound of n times q for the sum of squared directional crossing counts. Cauchy–Schwarz then gives e squared at most five times n times q.

If there are h holes on the chosen parity, the five free neighbours of each selected opposite vertex contribute either an edge or a hole incidence. There are at most five times h hole incidences. Hence q is at most h plus the integer quotient of e by five.

**Theorem 1.8 (A linear free-edge bound in the number of holes).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9PureFibreEdgeCapacity.five_axis_hole_linear_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9PureFibreEdgeCapacity.five_axis_hole_linear_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Small hole counts use the common-neighbour bound. At four to six holes the energy inequality controls the finite range left by subcubic degree. The degree bound suffices for larger hole counts. In particular the total is at most five times the number of holes plus one, and at six holes it is at most twenty-two.

**Theorem 1.9 (Negative cycles rule out the local four- and five-hole excesses).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9FiveAxisExcessCycles.no_mapped_excess`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9FiveAxisExcessCycles.no_mapped_excess` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the five-bit representation, place the forbidden odd vertex at word eight and its two forced even holes at words zero and twenty-four. Enumerate the remaining holes and the opposite vertices with positive free degree at most three. After removing squares and hexagons, every support exceeding fourteen edges at four holes or sixteen edges at five holes contains a negative eight- or ten-cycle. In the ten-cycle the two five-step paths reduce to the forward and reverse orders of three signed flips, giving opposite products at the same endpoint.

A representation respecting coordinate flips carries those two paths into the selected support. Their flip words have the same endpoint. Anticommuting the signed flip operators puts their products in opposite signs, contradicting balance.

**Theorem 1.10 (A neighbouring component reduces the free-edge capacity by six).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9PureFibreEdgeCapacity.adjacent_fibre_hole_edge_capacity`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9PureFibreEdgeCapacity.adjacent_fibre_hole_edge_capacity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Translation sends one forced hole to zero, and a coordinate permutation sends the two forbidden corrections to the last two axes. The resulting five-bit representation preserves parity, adjacency and the number of free edges. A square or hexagon in the encoded support would give the same cycle in the balanced component.

At four and five holes, the excess configurations contain an eight- or ten-cycle whose signed product is negative. The common-neighbour count handles smaller hole counts. The spectral bound at six holes and the degree bound at larger hole counts complete the bound of five times the number of holes minus six.

**Theorem 1.11 (Neighbours of a cubic fibre supply holes outside the centre support).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9FibreStarIncidence.fibre_star_outside_incidence`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9FibreStarIncidence.fibre_star_outside_incidence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Translate the holes from each of the four neighbouring fibres back to the opposite parity bank of the centre. The transferred holes over occupied centre points count exactly one plus the free degree at each such point.

A selected transverse neighbour leaves at least three free holes because it already uses one edge to return to the centre. Removing the holes over occupied centre points leaves at least as many hole incidences as the original centre point has transverse neighbours.

Two distinct holes share at most two neighbours in the free cube. This bounds the column count by five and by one less than the number of holes in that fibre. The two counts yield a weighted hole inequality and a pointwise constraint on the possible transverse degree.

**Theorem 1.12 (Six pure fibres cannot contain a pure centre with four pure neighbours).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9StarDeficitArithmetic.no_pure_star`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9StarDeficitArithmetic.no_pure_star` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The centre and its four neighbours leave one other pure fibre. The total pure holes are at most twenty-seven, and the pure fibres must contribute at least sixty-five free edges.

The incidence inequality and exposed edge caps bound the integer search. Five unordered hole profiles satisfy the two aggregate tests. For each profile the pointwise transverse-degree bound forces a centre edge count above the available upper bound.

**Theorem 1.13 (Seven pure fibres restrict the component colours and orders).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9MixedFibreDeficits.triangle_complement_mixed_fibre_deficits`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9MixedFibreDeficits.triangle_complement_mixed_fibre_deficits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The 258 vertices contribute 129 points on the chosen parity and 215 edges in the five free directions. Count each pure fibre against sixteen possible points. Count each mixed fibre against six points and fifteen free edges.

With five pure fibres, a pure centre would use all five patterns, including its four neighbours. Their at least eight holes and the star incidence bound contradict the total of at most seventeen holes. Every pure fibre therefore has a mixed neighbour. Five times the mixed occupancy deficit plus the mixed edge deficit is at most five, leaving total occupancy deficit zero or one.

Counting all incidences into the chosen parity of the five pure fibres gives a demand of at least 189. Exposed pure holes cap supply from pure fibres at 72. An opposite point of the majority component in a full mixed fibre uses two free edges, leaving at most one transverse edge. This bounds supply from each full mixed fibre by seven. At the possible single deficient fibre, the opposite parity has at most sixteen points and fifteen free edges use part of its cubic degree, leaving at most thirty-three transverse edges. The combined supply cannot meet the demand.

A pure fibre facing an opposite mixed bank of size five has at least eight holes and lacks five opposite-parity neighbours. This improves the exposed edge budget by twenty-one. The five-pure budget excludes such an exposure. In the six-pure case, each missing mixed vertex beyond the first in its fibre costs at least three edges.

For six pure fibres the pure-centre obstruction leaves every pure fibre adjacent to a mixed one. Its weighted bound of thirty-four gives total mixed occupancy deficit at most six.

Count both components in the opposite parity of each pure fibre. Free flips land on an occupied point or a hole, so the free-edge bound limits how many opposite points can supply edges. A mixed fibre of occupancy n supplies at most six plus twelve times its occupancy deficit, with an extra contribution from the minority points of a full mixed fibre charged to a large exposure. The extra supply is absorbed by the corresponding pure-fibre penalty. With total deficit d, supply is at most 186 plus 6d and cubic degree demands 207 plus 3d. This forces d to be at least seven.

With seven pure fibres and one empty fibre, eight mixed fibres remain. The seventeen-point bound limits the opposite occupancy of a pure fibre with h holes to h plus one. Comparing the cubic demand with the weighted edge budget forces deficit six, no large exposure, and two pure centres.

The closed stars of the two pure centres exhaust the eight nonmixed patterns. Translate one centre to zero in the transverse cube. Every noncentral point in the union then has at least two mixed neighbours. An opposite-parity vertex of the empty fibre can send at most two edges to pure fibres, so the empty fibre supplies at most thirty-two incidences. The cubic demand exceeds the resulting combined supply.

With nine mixed fibres, a full mixed bank has total occupancy at most fifteen. Its majority opposite bank has at most six vertices, since each uses two of the at most twelve signed-compatible free edges. The minority opposite bank has at most three vertices by cubicity at the singleton. The remaining fibres have at most seventeen vertices. Hence the total mixed deficit is at least two.

The two missing contact corrections generate a two-point action on the chosen parity bank. For an opposite-colour pure edge, transporting one endpoint bank by a transverse flip and one special flip packs both orbit closures into sixteen slots. An exposed pure bank uses at most fourteen slots, since its mixed neighbour excludes one whole orbit. Two disjoint opposite pure edges and at most one pure interior would leave at most seventy-six slots for all seven pure banks, even before counting any split orbits. Their chosen occupancy is seventy-five plus the deficit, so such a matching is impossible.

A mixed fibre with five chosen vertices has at most sixteen occupied vertices in total. Summing the local caps gives at least four units of mixed deficit. If there were two large exposures, the weighted free-edge bound would leave deficit four or five. The seven pure fibres then have at most one unit of unused capacity below seventeen.

A seventeen-point pure fibre with thirteen chosen vertices has three chosen holes and four opposite vertices. Two distinct opposite vertices have at most two common neighbours, so at most one can meet all three holes. The four opposite vertices therefore use at least eleven free edges. An exposed pure bank with three holes has at most nine. Together with the eight-point chosen cap of a large exposure, these counts force the only remaining equality case to have a sixteen-point pure interior.

That interior needs at least forty-seven transverse incidences. Each coordinate flip injects its incidences into one neighbouring opposite bank. Each of the four pure neighbours has at least eight chosen vertices among at most seventeen total, so the four banks supply at most thirty-six. This leaves at most one large exposure in the seven-pure case.

Add the chosen occupancy to the total occupancy of each fibre. The nine mixed fibres contribute at most twenty-one each, leaving at least one hundred ninety-eight for the seven pure fibres. Each exposed pure fibre contributes at most twenty-nine. Indeed, a fourteen-point chosen bank leaves two holes, so each opposite point has at least three free neighbours. The exposed edge bound allows only four free edges, hence at most one opposite point.

A pure interior with sixteen chosen points would have total occupancy at most sixteen. The six other pure fibres would then contribute at least one hundred sixty-six to the joint count, and their total occupancy is at most one hundred two. They would therefore have at most thirty-eight opposite points among them. Injections along the four transverse coordinates put a bound of thirty-eight on transverse incidences, below the required forty-seven. Thus the interior contributes at most thirty-one to the joint count.

For an opposite-colour pure edge, the transported double-flip closures pack into sixteen chosen slots. Its two endpoints therefore contribute at most fifty to the joint count. The other five pure fibres contribute at most one hundred forty-seven, giving at most one hundred ninety-seven in all. This rules out every opposite-colour pure edge in the seven-pure branch.

Suppose the seven pure fibres all have the same colour in the chosen parity. A mixed fibre with at least four points of the other colour puts those points in a distance-four shell about a point of the first colour. At most two shell points have their double-flip partners in the shell. The orbit closure therefore takes at least six slots and leaves at most ten for the adjacent pure bank.

For mixed banks of the other colour, count the patterns with at least four points and count those with five a second time. The corresponding pure neighbours lose two units of joint occupancy at each threshold. The neighbourhood of any four transverse patterns has at least eleven points, and that of any six has at least thirteen. These bounds cap the chosen occupancy of the other colour at thirty-five. Its order is a multiple of six, so it has at most sixty-six vertices.

If every pure fibre meets a mixed one, an order of at least sixty-six forces an extremal neighbourhood of three or four patterns. Its complement contains a full closed star of pure patterns, which contradicts that exposure assumption. The resulting order cap is sixty in the fully exposed case. The support lower bound and the existing fifty-four- and sixty-point exclusions thus leave only order sixty-six with a pure interior.

At a pure pattern the absent chosen colour can enter an opposite-parity vertex only along transverse axes. One such neighbour is incompatible with the parity equation for a balanced cubic support. When there are two mixed neighbours, their banks coincide after the coordinate flips that transport them into the pure fibre.

Translate the pure interior to zero and permute the four transverse coordinates. The two extra pure patterns have seven orbit representatives outside the closed star of zero. Combining the coupled bank counts with the two exposure thresholds and thirty-three chosen points leaves four shapes and ten labelled count profiles. These profiles describe the surviving cardinality constraints before the free-coordinate cubic equations are imposed.

For the extra pair 12 and 134, the odd-neighbour equations reduce two opposite banks to a full star centre toggled by a transverse correction. A selected centre would have five free neighbours. Once it is removed, any other corrected point in the repeated neighbouring bank would have two free neighbours and three transverse neighbours. The two resulting intersection bounds contradict each of the four count profiles for this pair.

For the disjoint pair 12 and 34, completing the top star on the opposite parity contradicts cubicity in the paired rows. For 123 and 1234, three equal full stars at the top force at least thirty-eight opposite points across seven rows, above the budget of thirty-three. For 12 and 1234, the cubic equations at two full stars saturate the opposite budget and force equality of two completed banks. Odd-neighbour completion is an involution on the free five-cube because each pair of distinct flips occurs twice in its square. The forced equality then contradicts the size of the completed four-leaf bank. Applying these obstructions after the transverse translation and coordinate permutation excludes monochromatic purity, with the colours interchangeable.

If two opposite-colour pure fibres have a common transverse neighbour, transport their chosen banks there by their respective coordinate flips. The intersection is unavailable to either component at the opposite parity. Counting the two transported banks against sixteen slots shows that the two pure fibres and their mixed midpoint together lose at least three units of joint occupancy. With no pure interior, the entire configuration can lose at most five. If both colours have at least two pure fibres, the antipodal closed stars in the transverse four-cube force two vertex-disjoint paths of this form, a contradiction.

At a pure interior, the two pure patterns outside its closed star contribute at most fifty-eight to the joint count. The joint count of the four pure neighbours is therefore at least one hundred forty minus the interior's own contribution. Their total occupancy is at most sixty-eight, so their opposite parity can receive at most the interior contribution minus four transverse incidences. The free-edge bound then caps the chosen occupancy at thirteen and the joint occupancy at thirty. Reversing each transverse edge matches the outgoing incidence at the chosen bank to the incoming incidence at its opposite bank. Summing this profile over the transverse patterns recovers the original edge count in that direction.

A pure interior fixes the colour of its entire closed star. Translation and coordinate permutations reduce the remaining two pure patterns to five bichromatic shapes. Four shapes admit three opposite-colour paths that avoid the centre and use each leaf at most once. In the fifth shape, one path entirely outside the closed star already spends at least three of the six available deficit units. Both counts bound three times the centre deficit plus twice the sum at the leaves by nine.

For a leaf of joint occupancy twenty-nine and total occupancy at most seventeen, at most two edges enter its opposite-parity bank from the neighbouring chosen-parity bank along a fixed transverse direction. In the four-hole case, three opposite vertices meeting triples of holes force a fourth triple centre. Every pair of holes then already has two common neighbours, so a fifth opposite vertex meeting two holes is impossible. The cubic incidence demand at the centre forces the same weighted deficit to be at least ten. Thus every pure fibre in the bichromatic seven-pure case has a mixed neighbour.

**Theorem 1.14 (A transverse cut excludes the two flip-invariant majority layouts).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9PureInvariantCut.no_invariant_majority`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9PureInvariantCut.no_invariant_majority` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When all seven pure fibres have a mixed neighbour, one pure colour has a single fibre and the other has six. Translate the singleton to zero and permute the four transverse axes. These symmetries preserve the count and edge constraints while relabeling the axes.

Sum the cubic equations over the six majority fibres. If a coordinate flip preserves these fibres, the incoming and outgoing counts in that direction cancel. Each of the other three directions contributes at most its global edge count. Consequently the difference between chosen and opposite majority occupancy is at most the edge count per direction, which is at most 32.

At a pure fibre the difference is at least seven minus twice the local joint deficit, by the total occupancy bound of seventeen. Summing over the six majority fibres spends all five deficit units there. Two length-two paths through a mixed midpoint then require three units each at distinct majority endpoints. This rules out both flip-invariant layouts with majority masks 3, 5, 6, 11, 13, 14 and with majority masks 3, 5, 7, 11, 13, 15.

**Theorem 1.15 (Parity-bank overlap and the five-point free-edge bound).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9GeometricNumericalBridge.of_seven_pure`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9GeometricNumericalBridge.of_seven_pure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A transverse flip takes the opposite parity bank of a neighbouring fibre back into the chosen parity bank of the source. Both banks then lie in the same sixteen slots. Their intersection counts exactly the matching edges, giving a lower bound of the sum of the bank sizes minus sixteen.

If one colour of a mixed fibre has five chosen vertices, each is at free-coordinate distance four from a fixed chosen vertex of the other colour. The five vertices are the neighbours of its antipode in the free five-cube. The signed incidence bound allows at most twelve free edges incident to them. Coordinate permutations, transverse translations and colour exchange preserve both inequalities.

**Theorem 1.16 (The five-axis contact branch excludes seven pure fibres).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9FullyExposedSevenPureExclusion.no_seven_pure`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9FullyExposedSevenPureExclusion.no_seven_pure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The geometric incidence profile derives seven exposed pure fibres, nine mixed fibres and a split of one pure fibre against six of the other colour. Translation sends the singleton to zero. Permuting the four transverse coordinates preserves the admissible counts and the additional edge bounds.

There are 462 candidate six-element subsets outside the closed star of zero. The 432 fully exposed candidates are covered by 32 representatives. A directional cut excludes two representatives fixed by a coordinate flip. For each of the other 30, an exact weighted sum of the incidence constraints cancels the count variables and gives a contradiction.

This excludes seven pure fibres under the five-free-axis contact and inactive-axis hypotheses. Hong, Wu and Xia's original Problem 2 asks for the value of the sensitivity threshold over the entire nine-cube.

**Theorem 1.17 (A balanced subcubic five-axis fibre has at most seventeen vertices).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/FiveCubeBalancedFibreCapacity.parity_banks_card_add_le_seventeen`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/FiveCubeBalancedFibreCapacity.parity_banks_card_add_le_seventeen` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The retained and missing rows of the free-axis signed incidence matrix have Gram matrices summing to five times the identity. The nullity of the missing block therefore is a lower bound on the multiplicity of eigenvalue five in the retained Gram matrix.

Switching produces the ordinary incidence block. Entrywise absolute values preserve the sharp Gram eigenvector equation, and a zero entry would propagate through its connected component. Thus each contributing component adds at most one dimension. A bipartite graph of maximum degree three without four- or six-cycles needs at least ten vertices to contribute. The resulting dimension bound gives the stated occupancy.

**Theorem 1.18 (The linear edge bounds restrict the six-pure case).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9PureFibreEdgeCapacity.six_pure_fibre_capacity`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9PureFibreEdgeCapacity.six_pure_fibre_capacity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The conclusion uses two local hypotheses. In every pure fibre with h holes there are at most five times h plus one free edges. If that fibre adjoins a mixed fibre, the assumed upper bound is five times h minus six.

Nine or more mixed patterns leave room for at most one pure pattern whose entire neighbourhood lies outside the mixed set. Summing the local edge bounds therefore forces ten mixed fibres when there are six pure fibres. Five times the total missing occupancy in the mixed fibres, plus the total shortfall from fifteen free edges each, is at most forty-one.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/FiveCubeBalancedFibreCapacity.parity_banks_card_add_le_seventeen`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9FullyExposedSevenPureExclusion.no_seven_pure`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9GeometricNumericalBridge.of_seven_pure`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9PureInvariantCut.no_invariant_majority`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9FibreStarIncidence.fibre_star_outside_incidence`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9FiveAxisExcessCycles.no_mapped_excess`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9InactiveContactFibre.adjacent_fibre_capacity`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9InactiveContactFibre.five_axis_fibre_counts`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9InactiveContactFibre.mixed_five_axis_fibre_edge_capacity`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9MixedFibreDeficits.triangle_complement_mixed_fibre_deficits`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9PureFibreEdgeCapacity.adjacent_fibre_hole_edge_capacity`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9PureFibreEdgeCapacity.adjacent_fibre_majority_hole_capacity`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9PureFibreEdgeCapacity.adjacent_fibre_small_hole_edge_capacity`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9PureFibreEdgeCapacity.five_axis_hole_energy`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9PureFibreEdgeCapacity.five_axis_hole_linear_bound`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9PureFibreEdgeCapacity.five_pure_forces_eleven_mixed`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9PureFibreEdgeCapacity.six_pure_fibre_capacity`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9StarDeficitArithmetic.no_pure_star`
- Dependency: [D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9MinimumDistanceOperator](Q9MinimumDistanceOperator.md)
- Dependency: [D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9TightDistanceTwoCenter](Q9TightDistanceTwoCenter.md)
- Dependency: [D5/S3/Combinatorics/Graph/HypercubeCritical/HuangUnitSupportGap](../../HuangUnitSupportGap.md)
