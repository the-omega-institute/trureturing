using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ZeroForcing;

internal sealed class SubcubicMinimumDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Thirty-five is the least order of an ordinary zero-forcing log-concavity failure when the complement has maximum degree at most three.",
        H("The minimum order for a subcubic complement"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("order35-minimum"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicMinimum.order35_minimum"),
                H("The least order is thirty-five"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/GraphInvariants/kishore2026zeroforcing")),
                Blocks(Paragraph(Text(
                    "Below order 35, any violation occurs at white rank three and requires a complement component of order at most ten. For a representative of order m, the finite check counts the successful internal triples and quadruples and the successful pairs and triples having a common complement neighbor. At ambient order n, each such residue contributes n−m outside extensions. The checker verifies all 65,602 rank-three inequalities, using every ambient order from max(5,m) through 34 for each representative. The transport theorem applies these inequalities to the remaining components, and the explicit order-35 witness attains the minimum."))),
                DescribeRole.Theorem))));
}
