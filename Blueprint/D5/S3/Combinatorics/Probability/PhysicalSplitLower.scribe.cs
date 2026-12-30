using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;
internal sealed class PhysicalSplitLowerDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "PhysicalSplitLower", H("Actual split-channel incidence preserves the fixed-alphabet two-point lower fibre."), Blocks(
            Describe.Lean(DescribeId.Create("split-exact-two-fibre"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/PhysicalSplitLower.split_exact_two_fibre"),
                H("split exact two fibre"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Consumes the protected FixedAlphabetMarkov exact fibre and arbitrary sparse channel-owner labels. The connected bridge transfer is written."))), DescribeRole.Theorem))));
}
