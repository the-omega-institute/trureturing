using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Tow;

internal sealed class FromPriceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The laws at the vertices of a tower, from prices", H("The laws at the vertices of a tower, from prices"),
        Blocks(
            Paragraph(Text("`VLaws`: the laws for one local structure (chambers Fl, near pairs Nr), the same for all towers. They exist by Paper.thm_laws, see Paper.exists_laws.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Tow/FromPrice.sum_off"),
                H("sum_off"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("Sums over ordered and over unordered pairs.")))))));
}
