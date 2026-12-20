using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class KnorCoefficientDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/KnorCoefficient.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Coordinatewise interpolation recovers the graph polynomial coefficient from proper assignments alone.",
        H("Finite-grid verification of graph polynomial coefficients"),
        Blocks(
            Describe.Lean(DescribeId.Create("graph-coefficient-grid"),
                DeclarationHandle.Create(Prefix + "graphCoefficient_eq_sum"),
                H("The graph coefficient on a grid"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Over a field, choose a grid at each vertex of cardinality one more than the target exponent. If the sum of these exponents is at least the edge count, the graph polynomial coefficient is the sum over the proper grid assignments of the product of edge differences divided by the product of the Lagrange denominators. Each undirected edge is oriented from its smaller to its larger vertex."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("coefficient-verifier-correct"),
                DeclarationHandle.Create(Prefix + "verifyCoefficient_eq_coeff"),
                H("Correctness of the verifier"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a graph on a finite ordinal, the verifier evaluates the same coefficient under the grid-size and total-degree conditions. Its recursion extends a proper assignment on the remaining vertices by a color distinct from the colors of its neighbors."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("modular-list-coloring"),
                DeclarationHandle.Create(Prefix + "listColoring_of_zmod_coefficient"),
                H("Modular certificates for lists"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any natural number p, a nonzero graph polynomial coefficient over ZMod p gives a nonzero rational coefficient via the integer graph polynomial. The lists can use any color type because their finite union can be injected into the rationals. The rational Combinatorial Nullstellensatz gives a proper coloring of the encoded lists when each list is larger than its target exponent, and the injection transfers the coloring back to the original lists."))),
                DescribeRole.Theorem))));
}
