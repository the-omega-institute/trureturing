using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class UnusedRecoveryDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/UnusedRecovery.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Recovering a subfamily from unused points.",
        H("Odd point multiplicities and orthogonal rows"),
        Blocks(
            Describe.Lean(DescribeId.Create("unused-parity"),
                DeclarationHandle.Create(Prefix + "unused_parity"),
                H("Outside rows meet unused points oddly"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Assume odd row sizes and even intersections of distinct rows. If every used point occurs oddly in the selected rows, summing intersections modulo two shows that each outside row contains an odd number of unused points."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("unused-recovery"),
                DeclarationHandle.Create(Prefix + "unused_recovery"),
                H("Exact recovery"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The selected rows are exactly the ambient rows contained in their union. Equivalently they are the rows avoiding all unused points."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OddMultiplicity"))]));
}
