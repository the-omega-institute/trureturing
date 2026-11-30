using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.CaseI;

internal sealed class GeoDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The points of the lower bound for the complete network", H("The points of the lower bound for the complete network"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/CaseI/Geo.sum_sg"),
                H("sum_sg"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("In ℝ^k the ends (a, b), a ≠ b, stand at p a b = (e_a − e_b)/(2√2), so that p a b and p b a have distance one. For a balanced set A ⊂ [k] there is a point x with ‖x‖ = 1/(6√k) such that the distances from p a b to x (a ∈ A) and to −x (a ∉ A) add up to at most k(k−1)/2 − k/12.")))))));
}
