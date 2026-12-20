using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.LinFu.Callan;

internal sealed class LinFuCallanStreamsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Legal root and slot words encode increasing ordered trees.",
        H("Legal expansion words"),
        Blocks(
            Describe.Lean(DescribeId.Create("lin-fu-callan-streams"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Permutation/LinFu/Callan/Streams.Legal"),
                H("Legal expansion words"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An operation replaces one active slot by its ordered children. The chosen slot lies between one and the current width, and a leaf operation uses the first slot. A legal word starts with the root degree and ends with width zero. At an internal operation the slack is the current width minus the chosen slot."))),
                DescribeRole.Definition)),
        []));
}
