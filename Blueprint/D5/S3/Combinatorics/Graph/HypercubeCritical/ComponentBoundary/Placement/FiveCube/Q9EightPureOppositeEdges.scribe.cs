using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube;

internal sealed class Q9EightPureOppositeEdgesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Transverse cube actions and cubic incidence restrict pure fibres in the five-axis contact branch.",
        H("Pure fibres in the five-axis contact branch"),
        Blocks(
            Paragraph(Text("In Hong, Wu and Xia's Problem 2, consider the 258-vertex candidate in the five-axis contact geometry. Cubic regularity puts 129 vertices in each parity. Weighting the chosen parity twice and the other parity once gives a total of 387. https://arxiv.org/html/2610.09483v1#Thmproblem2")),
            Describe.Lean(
                DescribeId.Create("q9-eight-pure-opposite-edges"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9EightPureOppositeEdges.no_disjoint_edges_of_geometry"),
                H("Opposite-colour edges in eight pure fibres must meet"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A subcubic five-axis fibre with fifteen or more chosen vertices has no opposite-parity vertices. Any opposite vertex would have at least four neighbours in the chosen bank. If a pure interior has all sixteen chosen vertices, cubicity sends forty-eight transverse edges into the opposite banks of its four pure neighbours. The receiving capacity bounds the global joint sum by 384, so each pure interior contributes at most thirty.")),
                    Paragraph(Text("The two inactive coordinates act by a double flip. The chosen banks across an opposite-colour edge occupy disjoint collections of its two-point orbits and use at most sixteen slots in total. Each such edge contributes at most fifty to the joint sum. Two disjoint edges, the other four pure fibres, and eight mixed fibres together contribute at most 386."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q9-eight-pure-opposite-edge-strict-capacity"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9EightPureOppositeEdges.opposite_edge_chosen_le_fifteen"),
                H("An opposite-colour pure edge uses at most fifteen chosen slots"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Filling sixteen chosen slots would assign each inactive double-flip orbit to exactly one endpoint. The resulting two-colouring of the residual three-cube uses both colours. At a residual point of same-colour degree d, the owning endpoint contributes at most one opposite point when d is at most one. The degree bound excludes larger d, and the absence of four-cycles excludes simultaneous occupation of both opposite corners. At the other endpoint, separation allows opposite points only when all three residual neighbours have the same owner.")),
                    Paragraph(Text("The sum of these capacities over the three-cube is at most ten, as verified in Lean over all nonconstant colourings. The saturated edge would contribute at most forty-two to the joint sum. The six remaining pure fibres and eight mixed fibres contribute at most 344, giving 386 against 387."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q9-eight-pure-no-singleton-fourteen-edge"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9EightPureOppositeEdges.no_singleton_fourteen_opposite_edge"),
                H("The singleton and fourteen split is impossible"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The singleton and its inactive double flip force the two holes in the fourteen-point chosen bank. Every opposite point at the large endpoint must neighbour both holes to respect subcubicity. The holes have two common neighbours, one of which is adjacent to the singleton and is excluded by separation. At the singleton endpoint the two opposite colour banks have caps of two and eleven.")),
                    Paragraph(Text("The pair therefore has joint weight at most forty-four. The global weight of 387 then forces every remaining pure fibre to have joint weight at least twenty-eight. Its total occupancy is at most seventeen, so it contains at most six opposite points. In a mixed fibre the free neighbours of chosen points of different colours are disjoint, which bounds each opposite colour bank by nine.")),
                    Paragraph(Text("Cubic incidence balance requires at least thirty-nine transverse edges out of the fourteen-point chosen bank. The singleton endpoint and the other three neighbours can receive at most eleven plus three times nine, or thirty-eight."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q9-eight-pure-opposite-edge-fourteen"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9EightPureOppositeEdges.opposite_edge_chosen_le_fourteen"),
                H("An opposite-colour pure edge uses at most fourteen chosen slots"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fifteen chosen slots leave one deficient orbit of the inactive double flip. Translating by its occupied corner puts the deficiency at the origin of the residual three-cube. The three active coordinates can then be permuted. The capacity of each slice depends on its same-colour degree, its distance from the deficient orbit, and the forbidden inactive square.")),
                    Paragraph(Text("The edge must have joint weight at least forty-three. At fifteen chosen slots this requires at least thirteen opposite points. With both chosen banks nonempty, the residual capacity inequality leaves only the colouring in which the deficient orbit is alone on its side. This yields the excluded one and fourteen split.")),
                    Paragraph(Text("The empty-bank case also fails. A fifteen-point chosen bank has no opposite points and must be interior to the pure set. Its four neighbours can supply at most seventeen plus three times nine transverse edges, while the chosen bank requires forty-five."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q9-eight-pure-opposite-edge-thirteen"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9EightPureOppositeEdges.opposite_edge_chosen_le_thirteen"),
                H("An opposite-colour pure edge uses at most thirteen chosen slots"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("With fourteen chosen slots, there are two missing positions in the inactive double-flip orbits. Even translations move a deficient slice to the origin. In each slice the inactive square caps the eligible opposite points. An exceptional configuration needs the cubic degree bounds at one or two chosen vertices. Their neighbourhoods are removed before applying the remaining slice capacities.")),
                    Paragraph(Text("If both chosen banks are nonempty, the larger uses at least twelve points and the joint weight of the pair is at most forty-four. The budget forces an outside interior of weight thirty adjacent to the smaller endpoint. Two such interiors would occupy at least nine pure transverse patterns through their closed stars. The unique interior needs twenty-seven transverse edges and can receive at most twenty-six.")),
                    Paragraph(Text("If one chosen bank is empty, the two holes bound the other endpoint to at most two opposite points. An interior then exceeds its neighbours' total receiving capacity. For an exposed endpoint, the empty bank forces two adjacent pure fibres. Their transverse squares exclude enough common free positions to leave capacity twenty-three against demand twenty-five."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q9-eight-pure-at-most-one-opposite-neighbour"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9EightPureOppositeEdges.opposite_neighbour_card_le_one"),
                H("An occupied pure centre has at most one opposite-colour pure neighbour"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("If three transverse flips lead to pure fibres of the other colour, every opposite-parity vertex of the centre's own colour has at least two free neighbours at the centre. Two distinct opposite vertices cannot share that pair, because the four vertices would form a square.")),
                    Paragraph(Text("Two closed stars of outside pure interior fibres cannot fit alongside the centre and its three leaves in the eight pure fibres. The remaining capacity therefore requires the centre and the three leaves to carry joint weight at least 102. The bound of thirteen chosen slots on each edge and the distinct-pair bound at the centre give a strictly smaller total.")),
                    Paragraph(Text("If exactly two flips lead to pure fibres of the other colour, the budget forces at most four chosen vertices and at least thirteen opposite vertices at the centre. Separation excludes foreign opposite vertices from the free stars of the chosen vertices. One, two, and three distinct stars cover at least five, eight, and nine slots respectively.")),
                    Paragraph(Text("Every foreign opposite vertex needs three transverse incidences, with at most two going to the pure leaves. The other colour must use the remaining directions. When there are mixed neighbours, the resulting demand exceeds their combined capacity of six chosen vertices each. Without a mixed neighbour the foreign opposite bank is empty, and twelve free incidences cannot serve thirteen vertices."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q9-eight-pure-no-opposite-edge"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9UniqueEdgeOfGeometry.no_opposite_pure_edges"),
                H("Adjacent occupied pure fibres have the same colour"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("If all eight pure chosen banks are occupied, any opposite-colour pure edge must be unique. The thirteen-slot bound leaves at most three units of joint weight deficit outside that edge. A pure interior outside the edge would have a closed star outside both endpoints. The four coordinate matchings and cubic degree balance force that star to use at least four units.")),
                    Paragraph(Text("Outside the edge there are therefore at most two units of deficit. If both colours occur there, two opposite-colour pure fibres have a mixed common neighbour. The neighbouring banks cannot receive a five-point bank of the other colour, by the two forbidden free-axis displacements. The mixed common neighbour and its two pure neighbours would together require three units of deficit.")),
                    Paragraph(Text("The singleton endpoint and any two mixed fibres avoiding the six exterior pure fibres would have closed stars disjoint from those six. Counting the union of the three stars puts their centres within distance two of each other. The antipode of their coordinatewise majority then has its entire closed star among the six exterior pure fibres, contradicting their exposure. The majority colour then needs at least five five-point mixed banks after accounting for occupancy slack. Each such bank loses three free edges from the cubic bound, which forces the minority component below its minimum order."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q9-eight-occupied-pure-disconnected"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9EightMonochromaticPure.eight_pure_transverse_disconnected"),
                H("The eight occupied pure fibres are disconnected"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A connected pure support would have one colour along every transverse walk. The absent colour would then place its entire chosen parity in the eight mixed fibres, with at least thirty-three chosen points.")),
                    Paragraph(Text("In a mixed fibre with n chosen points of the absent colour, the other colour has at most 13 minus twice n opposite points. Free stars give the bound for n up to three, and the four-point and five-point mixed bank bounds give it for larger n. The pure fibres can hold at most fifty-three opposite points in total. Summing over the eight mixed fibres and applying parity balance would limit the absent colour to twenty-eight chosen points."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q9-eight-pure-opposite-diagonal-squares"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9OppositeDiagonalSquare.no_opposite_diagonal_square_partition"),
                H("Four transverse squares cannot all have opposite pure diagonals"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Consider a partition of the transverse four-cube into four squares. Each square has two pure corners of opposite colours on a diagonal, and both other corners are mixed. In the parallel case these squares are the orbits of the two coordinate flips.")),
                    Paragraph(Text("At either mixed corner, the two pure banks are transported into the same sixteen opposite-parity slots. Separation rules out both colours in their intersection. If a mixed corner has six chosen points, the five-point colour restricts the opposite pure corner to eight chosen points.")),
                    Paragraph(Text("For a mixed corner with five chosen points, the two colours split as four plus one. The four-point bank leaves at most three foreign opposite points. If each pure corner has at least nine chosen points, the other opposite bank has at most seven points by its transverse matching.")),
                    Paragraph(Text("Write J for twice the number of chosen points plus the number of opposite points. The two midpoint bounds cap J at 96 per square. The four squares have capacity 384, while the balanced 258-point candidate requires J = 387."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q9-eight-pure-occupied-exclusion"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9EightPureExclusion.no_eight_occupied_pure"),
                H("Eight pure fibres are impossible when every transverse pattern occurs"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix one ambient parity. In the 258-point five-free-axis contact branch, assume each transverse pattern contains a vertex of that parity. Also assume no distance-two contact of this parity stays wholly inside the free axes, and no such contact pairs any transverse axis with either of two fixed free axes.")),
                    Paragraph(Text("Eight pure fibres leave eight mixed fibres. The monochromatic exclusion forces both pure colours, and no transverse edge joins opposite pure colours. Transverse translations and coordinate permutations, together with colour exchange, carry the incidence counts to 66 representatives.")),
                    Paragraph(Text("Lean checks each certificate row against the geometric inequalities. Each integer split covers both possible ranges. At each leaf a nonnegative integer combination cancels every variable and leaves a negative right side. The 463 leaves exclude all 66 representatives. Empty chosen-parity fibres require a separate argument."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q9-eight-pure-complete-exclusion"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/Q9EightPureComplete.no_eight_pure"),
                H("Eight pure fibres are impossible with arbitrary chosen-parity occupancy"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The 258-point candidate requires at least six mixed fibres. Weight the chosen occupation and subtract a multiple of the free edge incidence in each fibre. Cubicity and the common directional edge count fix the sum, while local bounds on pure and mixed fibres exclude five or fewer mixed fibres. With eight pure fibres this leaves at most two empty chosen-parity banks.")),
                    Paragraph(Text("For one empty bank, translate the empty transverse mask to the origin and use coordinate permutations to classify the remaining layouts. The one-colour and two-colour incidence inequalities account for edges received at the empty bank and for transport between pure neighbours. With two empty banks, their transverse distance organizes the remaining layouts, and the joint cubic incidence bounds suffice. Lean checks the finite covers and their integer contradictions. Together with the occupied case, these arguments exclude every eight-pure layout under the same five-axis contact assumptions."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q9-sixteen-pure-exclusion"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9SixteenPureComplete.no_sixteen_pure"),
                H("Sixteen pure fibres are impossible with one inactive free axis"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("When all sixteen chosen-parity fibres are pure, the two colour supports partition the transverse four-cube. A free coordinate flip identifies the two parities within each fibre. If that free coordinate forms no chosen-parity distance-two contact with a transverse axis, opposite colours across the corresponding edge cannot use the same identified slot.")),
                    Paragraph(Text("Cubic regularity forbids an exterior bank with just one incoming chosen bank of that colour. Transverse translations, coordinate permutations and colour exchange reduce the surviving supports to twenty-three representatives. The signed transport equations give exact linear obstructions over the field of three elements for seventeen of them.")),
                    Paragraph(Text("Orbit capacity excludes four further representatives. One remaining star is excluded by synchronizing its leaves and double-counting receivers. In the last case both directional edge counts are multiples of three, although their sum must be forty-three. A permutation of the ambient coordinates carries the argument to any complementary choice of free and transverse axes."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q9-fifteen-pure-exclusion"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FifteenPureComplete.no_fifteen_pure"),
                H("Fifteen pure fibres are impossible with one inactive free axis"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Translate the exceptional transverse bank to zero and exchange colours so that the first chosen support is the smaller one. The two supports are complementary at the other fifteen masks and agree at zero, which can be empty or mixed.")),
                    Paragraph(Text("Each colour occupies at least six transverse banks. The stabilizer of zero and the exterior single-neighbour obstruction leave eighty representatives. Exact rows modulo three exclude seventy-eight. The two remaining layouts have an empty exceptional bank and can occupy at most 128 chosen-parity vertices by signed transport and orbit capacity. The balanced cubic pair requires 129."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q9-free-bank-mod-three-compression"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ModThreeTransverseCompression.bank_annihilation_iff"),
                H("A free-bank involution reduces the signed equations modulo three"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let F be signed adjacency on the five free coordinates and let s multiply by the free parity sign. Modulo three, F squared is negative identity, s squared is identity, and F anticommutes with s. Thus J = F s is an involution. Apply J on odd transverse banks and identity on even ones. Each transverse flip changes bank parity, so the split Huang equation becomes the eigenvalue-one equation for the signed transverse four-cube.")),
                    Paragraph(Text("For a balanced cubic support, the chosen parity of the switching vector satisfies the split equation. The involution preserves the nonzero banks and places all transformed banks in a common free parity. Evaluating at a free vertex that detects an occupied bank gives a scalar eigenvector whose equations hold on all sixteen transverse masks."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q9-antipodal-bank-confinement"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9AntipodalConfinement.weighted_bank_card_le"),
                H("Three incoming directions give an antipodal capacity bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("An opposite-parity red vertex in a bank with no chosen red vertices has three transverse red neighbours. The union of the three neighbour masks' neighbourhoods covers seven locations of the same transverse parity, leaving only the antipode. Identifying free slots using the inactive axis flip therefore forces any blue chosen point at the matching slot and transverse parity into that antipodal bank.")),
                    Paragraph(Text("In one free slot, opposite-red and chosen-blue banks can coexist only as a single antipodal pair. For two families of banks of the same transverse parity, each of size at least two, sum the per-slot inequality after weighting each count by the size of the other family. This bounds the weighted sum over all sixteen slots."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q9-fourteen-pure-residual-layouts"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FourteenPureReduction.exists_residual_geometry"),
                H("Fourteen pure fibres reduce to six chosen-support layouts"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The two exceptional transverse masks determine a distance from one through four. Translate the first to zero and permute the differing axes to the first positions. When one mask is empty and one mixed, send the empty mask to zero. Every transverse relabeling lifts to the ambient cube, with a flip of an inactive free axis compensating for an odd translation.")),
                    Paragraph(Text("Cubic regularity rules out an exterior bank with exactly one incoming direction. The twelve sectors give 4,766 layouts after this condition and colour orientation. Transverse symmetry reduces them to 508 representatives. Signed exterior rows over the field of three elements leave 39.")),
                    Paragraph(Text("At an exterior bank with two incoming directions, neither direction alone can supply an opposite-parity vertex of degree three. The two chosen source counts then agree. The corresponding incidence equalities and inequalities refute 32 layouts by exact linear combinations and one further layout by an integer split. Six layouts remain for vertex-level arguments."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q9-fourteen-pure-prism-exclusion"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FourteenPurePrismGeometry.excludes"),
                H("A three-leaf prism support gives incompatible integer bounds"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The red transverse support is a prism over a three-leaf star. The exterior incidence equations synchronize the chosen counts on each triple of leaves. Subtract the two parity degree sums across the centre banks and use the odd coordinate cut to bound the red directional edge count.")),
                    Paragraph(Text("In the only mixed-bank occupancy that survives the first blue budget, the red chosen points form the full distance-four shell around a blue point. Two inactive free axes constrain a neighbouring blue fibre to the radius-two ball and three further positions. A degree-three subset of the ball has at most twelve points, so each of three blue receiving fibres has at most fifteen. The resulting blue budget contradicts the integer bound from the red prism."))),
                DescribeRole.Theorem)),
        []));
}
