using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Price;

internal sealed class BorderSumDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sums up to ε: powers, extraction of a coefficient, restrictions", H("Sums up to ε: powers, extraction of a coefficient, restrictions"),
        Blocks(
            Paragraph(Text("The helpers of the lemma `few`. A local map with entries in `K[ε]` is a family of matrices of polynomials; `polyApp` is the array that it makes of a tensor.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Price/BorderSum.le_coeff"),
                H("le_coeff"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("**Paper: Lemma few, extraction of a coefficient.** The coefficient of ε ^ D of the image of a tensor z under local maps with polynomial entries is a sum of at most (D + 1) ^ #parties restrictions of z, so a spectral point is at most that many times its value at z.")))))));
}
