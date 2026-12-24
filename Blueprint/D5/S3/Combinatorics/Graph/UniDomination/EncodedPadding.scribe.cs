using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.UniDomination;

internal sealed class EncodedPaddingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The adjacency-word padding reduction.",
        H("The adjacency-word padding reduction"),
        Blocks(Describe.Lean(
            DescribeId.Create("pad-word-correct"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Graph/UniDomination/EncodedPadding.padWord_correct"),
            H("padWord_correct"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/GraphMetrics/goddardetal2000redundance")),
            Blocks(Paragraph(Text("Adjoining a polarity graph and isolated vertices increases the packing weight by exactly the increase in the integer cutoff. Malformed source words become the empty word, which the graph decoder rejects."))),
            DescribeRole.Theorem))));
}
