using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Rate;

internal sealed class TruncateDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Truncation of the constants of an approximate circuit", H("Truncation of the constants of an approximate circuit"),
        Blocks(
            Paragraph(Text("An approximate circuit has constants in the field of Laurent series in ε. If every constant is cut off at a high power of ε, the output changes only by terms with positive powers of ε. So the constants may be taken to be Laurent polynomials. This is the first half of the proof of the lemma of the paper that reduces to the algebraic closure of the prime field; the second half is in Nc/Rate/Transfer.lean.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Rate/Truncate.of_laurentPolynomial"),
                H("of_laurentPolynomial"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("Conversely, a circuit over the Laurent polynomials in ε is a circuit over the Laurent series.")))))));
}
