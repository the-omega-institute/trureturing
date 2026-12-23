using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.VincularStack;

internal sealed class ZhaoAscentBlocksDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The first entry divides a sortable input into a low core and two blocks of larger entries.",
        H("The Shape of a Sortable Input"),
        Blocks(Describe.Lean(
            DescribeId.Create("zhao-ascent-stack-two-block-characterization"),
            DeclarationHandle.Create("D5/S3/Combinatorics/VincularStack/ZhaoAscentBlocks.block_shape_iff"),
            H("The two increasing blocks"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Words/zhao2024vincular")),
            Blocks(Paragraph(Text("For a distinct input beginning with b, the smaller entries form a "
                + "213-avoiding word in their original order. The larger entries are in two increasing "
                + "blocks, each of which may be empty. The first block comes immediately after b. "
                + "Its entries exceed every entry of the second block, which comes immediately after "
                + "the largest smaller entry. If there is no smaller entry, the suffix is increasing. "
                + "This shape characterizes precisely the inputs whose output avoids 231."))),
            DescribeRole.Theorem))));
}
