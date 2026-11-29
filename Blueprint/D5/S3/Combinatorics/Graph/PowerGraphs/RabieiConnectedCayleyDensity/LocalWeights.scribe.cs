using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity;

internal sealed class RabieiLocalWeightsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGroups/rabieiiranmanesh2026connectedcayley");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The local ordinary power-graph counts by order and height determine the parameter formula.",
        H("Local power-graph counts and the parameter formula"),
        Blocks(
            Node("Primary", "Primary factor", "The rank-two additive group of residues in the two p-power coordinates.", DescribeRole.Definition),
            Node("Group", "The group of the problem", "The rank-two primary factor times the cyclic group of order qᵃ.", DescribeRole.Definition),
            Node("weight", "Local ordinary power-graph count", "At a nonzero displacement the endpoints are distinct. Their cyclic subgroups must be comparable by inclusion.", DescribeRole.Definition, true),
            Node("admissible", "Admissible connection sets", "A connection set omits zero, is closed under negation and generates the group.", DescribeRole.Definition, true),
            Node("density", "Density of a connection set", "Divide the total weight by the group order times the cardinality of the set. Each shared undirected edge is counted twice in the weight sum, including at involutions.", DescribeRole.Definition, true),
            Node("connectedDensity", "Connected intersection density", "Definition 1.4 takes the maximum density over all admissible connection sets.", DescribeRole.Definition, true),
            Node("killedAtHeight", "Height and order cutoffs", "E counts the elements of pʰP killed by pʳ. The exponents in the two coordinates are min(r, u − h) and min(r, v − h) with natural subtraction.", DescribeRole.Definition),
            Node("multiplicity", "Exact primary layer size", "The two differences of E impose exact order pʳ. Subtracting the result at height h + 1 imposes exact height h.", DescribeRole.Definition),
            Node("primaryWeight", "Primary weight", "Add the pʳ vertices in the cyclic subgroup to the proper cyclic overgroups counted through multiplication by pʲ for 1 ≤ j ≤ h.", DescribeRole.Definition),
            Node("cyclicMultiplicity", "Cyclic layer size", "The identity has order one. At positive exponent b the count is (q − 1) times q raised to b − 1.", DescribeRole.Definition),
            Node("cyclicStrict", "Strict cyclic inclusion count", "For an identity displacement the count is zero. Otherwise each strict direction contributes q raised to b − 1.", DescribeRole.Definition),
            Node("layerWeight", "Product weight", "The product of the two local counts loses two opposite-direction products, each p raised to r − 1 times the strict cyclic count.", DescribeRole.Definition),
            Node("groupSize", "Group size", "N is the product of the orders of the three cyclic factors.", DescribeRole.Definition),
            Node("primitiveBound", "Maximum primitive weight", "W is the product of pᵛ and qᵃ.", DescribeRole.Definition),
            Node("Layer", "Parameter type", "A triple consists of a primary order exponent, a primary height and a cyclic order exponent.", DescribeRole.Definition),

            Node("layers", "Parameter layers", "The primary exponents run from 1 through v, positive heights from 1 through v − 1, and cyclic exponents from 0 through a. Each included primary layer has positive multiplicity.", DescribeRole.Definition),
            Node("thresholds", "Parameter thresholds", "Take N together with attained layer weights strictly above W.", DescribeRole.Definition),
            Node("generatorPatterns", "Primitive generator patterns", "The pair (4, 4W) is always available. The pair (3, 2W + 2qᵃ) is also available when p = 2 and u = 1.", DescribeRole.Definition),
            Node("thresholdTotals", "Counts and weights at a threshold", "M counts the nonzero pure cyclic factor and every retained layer of weight at least t. Z adds their weights, using N on the pure cyclic factor.", DescribeRole.Definition),
            Node("candidateIndices", "Finite parameter index set", "Take the product of the threshold set and the primitive generator patterns.", DescribeRole.Definition),
            Node("candidate", "Density of a candidate", "For pattern (k, β) and threshold t the numerator is Z(t) + β and the denominator is N(M(t) + k).", DescribeRole.Definition),
            Node("closedDensity", "Parameter density", "Take the maximum candidate over the finite parameter index set.", DescribeRole.Definition),
            Node("divisible", "Multiples of a prime power", "The image of multiplication by pʰ is the subgroup of elements of height at least h.", DescribeRole.Definition),
            Node("divisible_antitone", "Nested prime power images", "Increasing the exponent gives a smaller subgroup.", DescribeRole.Theorem),
            Node("primary_killed", "Primary exponent", "The second coordinate exponent dominates the first, so pᵛ kills the product.", DescribeRole.Theorem),
            Node("cyclic_killed", "Cyclic exponent", "The order of the finite cyclic group kills every element.", DescribeRole.Theorem),
            Node("card_order_height", "Exact order and height cardinality", "Count the kernel of multiplication by pʳ inside the divisible subgroup in each cyclic coordinate. The product and two nested differences give the exact layer size.", DescribeRole.Theorem),
            Node("card_cyclic_order", "Exact cyclic order cardinality", "The number of elements of given order in a cyclic group is the totient of that order.", DescribeRole.Theorem),
            Node("weight_pure_cyclic", "Weight of a pure cyclic displacement", "The primary cyclic subgroup stays fixed and the cyclic factor has comparable subgroups at every vertex.", DescribeRole.Theorem),
            Node("weight_layer", "Exact ordinary power-graph count", "Coprime cyclic subgroups split in the product. From the product of the coordinate-local sets remove the disjoint cases in which one coordinate is strictly increasing and the other strictly decreasing.", DescribeRole.Theorem))));

    private static DocumentBlock Node(string selector, string title, string prose, DescribeRole role, bool literature = false) =>
        Describe.Lean(DescribeId.Create("rabiei-local-" + selector.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + selector), H(title), StatementSource.WithoutFormula(),
            literature ? AssessedProvenance.FromLiterature(Source) : AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role);
}
