using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.VincularStack;

internal sealed class ZhaoAscentMachineDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A sortable run drains all entries except the first in decreasing order.",
        H("The 1-32 and 12-3 Stack"),
        Blocks(Describe.Lean(
            DescribeId.Create("zhao-ascent-stack-decreasing-output"),
            DeclarationHandle.Create("D5/S3/Combinatorics/VincularStack/ZhaoAscentMachine.output_avoids_iff_descending"),
            H("The order of the output"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Words/zhao2024vincular")),
            Blocks(Paragraph(Text("For a nonempty list of distinct input values, the output avoids 231 exactly "
                + "when the first input is the last output and all the other entries appear in "
                + "strictly decreasing order. The first guard looks for an adjacent descent above "
                + "the incoming value. The second guard looks for a value above the current top "
                + "when the incoming value is smaller than the top. These guards preserve the first "
                + "input at the bottom of the stack."))),
            DescribeRole.Theorem))));
}
