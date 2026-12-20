using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class CompletionRigidityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CompletionRigidity.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniqueness of completion for linear packings on k(k-1)+2 points.",
        H("Recovering missing blocks"),
        Blocks(
            Describe.Lean(DescribeId.Create("completion-rigidity"),
                DeclarationHandle.Create(Prefix + "completion_rigidity"),
                H("Two points determine a block"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Each of two distinguished points belongs to a unique candidate block. "
                    + "Each candidate contains all but at most one point of the original block. "
                    + "Their overlap forces equality by linearity. Any omitted point would "
                    + "miss both distinguished points."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("unique-completion"),
                DeclarationHandle.Create(Prefix + "unique_completion"),
                H("Uniqueness for fewer than k missing blocks"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "In a full packing every point has replication k and misses one other point. "
                    + "If fewer than k blocks differ, each missing block has two points "
                    + "on no other missing block. Equal replications give each of these points "
                    + "a unique replacement block. The two-point argument recovers the original."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliquePacking"))]));
}
