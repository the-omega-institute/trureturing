using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Walks.Q61Clock;

internal sealed class Q61ClockedProductDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61ClockedProduct";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact endpoint scores and physical payoffs on a complete product Bob graph.",
        H("Scores on the complete product of two Bob graphs"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("additive-product-matrix"),
                DeclarationHandle.Create(Module + ".productMatrix"),
                H("Additive weights on pairs of states"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For state types I and U, real matrices A and K, and a real "
                    + "scale ε, the product matrix entry from (i, u) to (j, v) is "
                    + "A(i, j) + ε K(u, v)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("product-endpoint-scores"),
                DeclarationHandle.Create(Module + ".endpointScores_product"),
                H("Separable scores along an arbitrary word"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let I and U be finite nonempty state types. For any real "
                    + "matrix families M and K on a common letter type, any finite word a, and "
                    + "ε ≥ 0, initialize the product scores at x(i) + ε y(u) for arbitrary "
                    + "real functions x and y. The final score at (j, v) is the final score at j "
                    + "from x using M plus ε times the final score at v from y using K. The "
                    + "formula includes the empty word and ε = 0. At each update the minimizing "
                    + "predecessor in each factor can be chosen independently."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("product-physical-payoff"),
                DeclarationHandle.Create(Module + ".matrixMinimum_product"),
                H("The offline minimum splits into the two factor minima"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For the same finite nonempty state types, matrix families, "
                    + "word a, and ε ≥ 0, the product payoff with both Bob endpoints free is "
                    + "the free-endpoint payoff for M plus ε times the free-endpoint payoff for K. "
                    + "Each payoff is the minimum sum of edge weights along a Bob walk of the "
                    + "word's length."))),
                DescribeRole.Theorem))));
}
