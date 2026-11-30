using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Grp;

internal sealed class SegDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cutting the letters of a tape into segments", H("Cutting the letters of a tape into segments"),
        Blocks(
            Paragraph(Text("The letters come in reverse order; the segments are made from the last partner to the first one. Every segment is closed by a separator and stands in front of the string that the partner has from the later tapes.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Grp/Seg.segB_does"),
                H("segB_does"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("**The program cuts.**")))))));
}
