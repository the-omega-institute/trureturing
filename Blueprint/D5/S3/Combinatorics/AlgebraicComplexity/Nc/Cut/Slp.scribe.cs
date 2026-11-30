using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Cut;

internal sealed class SlpDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Straight-line programs over a small alphabet", H("Straight-line programs over a small alphabet"),
        Blocks(
            Paragraph(Text("A family of functions with values in `Fin D` is computed in `p` steps if there is a list of `p` functions, each an input coordinate, a constant, or an arbitrary binary operation of two earlier ones, that contains the family.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cut/Slp.IsSlpStep"),
                H("IsSlpStep"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("One step of a straight-line program with input coordinates `inp`."))), DescribeRole.Definition))));
}
