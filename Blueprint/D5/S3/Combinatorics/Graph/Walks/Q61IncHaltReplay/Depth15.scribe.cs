using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay;

internal sealed class Depth15Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Depth15";
    private const string Digest =
        "Packed increment-halt certificate inputs at depth 15.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Digest,
        H("Increment–halt certificate data at depth 15"),
        Blocks(
            Paragraph(Text("The certificate decoder addresses each bucket by compiler phase.")),
            Describe.Lean(
                DescribeId.Create("pairwords15"),
                DeclarationHandle.Create(Module + ".pairWords15"),
                H("Packed quadratic frontier pairs by phase"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The replay decoder reads the words in bucket and index order. Each use of these "
                    + "words in a check recomputes the relevant transition."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("hintwords15"),
                DeclarationHandle.Create(Module + ".hintWords15"),
                H("Packed dominator hints by phase"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The replay decoder reads the words in bucket and index order. Each use of these "
                    + "words in a check recomputes the relevant transition."))),
                DescribeRole.Definition))));
}
