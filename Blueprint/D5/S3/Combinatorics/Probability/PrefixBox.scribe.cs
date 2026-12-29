using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;
internal sealed class PrefixBoxDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "PrefixBox", H("Distinct integral prefix vectors in a finite coordinate box bound the number of prefixes."), Blocks(
            Describe.Lean(DescribeId.Create("prefix-box-bound"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/PrefixBox.prefix_box_bound"),
                H("prefix box bound"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("The finite injection/counting endpoint of the written rank-sensitive Steinitz upper bound; no native Steinitz or rank theorem is claimed."))), DescribeRole.Theorem))));
}
