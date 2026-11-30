using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Cross;

internal sealed class MeixDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two families of polynomials", H("Two families of polynomials"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cross/Meix.map_mC"),
                H("map_mC"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("`mB y r n = [tⁿ] (1+t)^r/(1+yt)^(r+1)`, `mC y r n = [tⁿ] (1+yt)^r/(1+t)^(r+1)`. That these are the coefficients, the relation between the two families and the orthogonality relation are Paper.meixner_B, meixner_C, meixner_reciprocal and eq_orth (Paper/Identity.lean).")))))));
}
