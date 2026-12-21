using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances.SixAdjacency;

internal sealed class TransversalDesignDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Distances/SixAdjacency/TransversalDesign.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Four-group transversal blocks.",
        H("Four-group transversal blocks"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("six-adjacency-transversal-pair"),
                DeclarationHandle.Create(Owner + "cross_pair_unique"),
                H("A unique block through each cross-group pair"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Over a commutative ring in which two has a multiplicative inverse, the four coordinates of "
                    + "the block indexed by (a,b) are a, b, a+b and a+2b. Any two points in distinct groups lie in "
                    + "exactly one such block. Solving for a and b from the given coordinates uses ring operations "
                    + "and, when needed, division by two."))),
                DescribeRole.Theorem)),
        []));
}
