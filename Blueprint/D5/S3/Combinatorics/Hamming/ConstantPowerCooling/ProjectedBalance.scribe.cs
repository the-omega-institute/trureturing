using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class ProjectedBalanceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ProjectedBalance.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Projected slope masses on the Fano plane.",
        H("Centering the rows"),
        Blocks(
            Describe.Lean(DescribeId.Create("projected-balance"),
                DeclarationHandle.Create(Prefix + "projected_balance"),
                H("Additive separability"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Suppose every ternary difference class of two distinct rows has total pair weight divisible by seven. Each nonempty class needs at least three positions. After subtracting row sums, a nonzero difference is constant on three positions of total weight seven and zero elsewhere. Ternary rigidity makes all centered rows equal. Each original entry is therefore its row sum plus a common column value."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TernaryRigidity"))]));
}
