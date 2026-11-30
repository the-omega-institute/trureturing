using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Acc;

internal sealed class LowDegDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Low degree is fast, over commutative rings", H("Low degree is fast, over commutative rings"),
        Blocks(
            Paragraph(Text("The parts of positive degree of the gates of a circuit, along a line, are power series that satisfy quadratic equations; `W` sums the coefficients of products of them.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Acc/LowDeg.sum_coeff_eq_eval"),
                H("sum_coeff_eq_eval"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("All parts of a polynomial.")))))));
}
