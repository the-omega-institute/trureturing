using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay;

internal sealed class Depth10Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Depth10";
    private const string Digest =
        "Packed increment-halt certificate inputs at depth 10.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Digest,
        H("Increment–halt certificate data at depth 10"),
        Blocks(
            Paragraph(Text("The certificate decoder addresses each bucket by compiler phase.")),
            Describe.Lean(
                DescribeId.Create("pairwords10"),
                DeclarationHandle.Create(Module + ".pairWords10"),
                H("Packed quadratic frontier pairs by phase"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The replay decoder reads the words in bucket and index order. Each use of these "
                    + "words in a check recomputes the relevant transition."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("hintwords10"),
                DeclarationHandle.Create(Module + ".hintWords10"),
                H("Packed dominator hints by phase"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The replay decoder reads the words in bucket and index order. Each use of these "
                    + "words in a check recomputes the relevant transition."))),
                DescribeRole.Definition))));
}
