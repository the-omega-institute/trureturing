using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Rate;

internal sealed class DefsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Definitions for the quantitative theorem", H("Definitions for the quantitative theorem"),
        Blocks(
            Paragraph(Text("Approximate circuits; families of polynomials that are complete for grid sums (the permanent, the Hamiltonian cycle polynomial); the exponent of a unit tensor; sums of restrictions up to ε.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Rate/Defs.BSum"),
                H("BSum"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("`t` is a sum of restrictions of the `b k` up to ε, with denominators at most ε ^ D: with local maps that are polynomials in ε, the sum is ε ^ D * t + ε ^ (D + 1) * (anything). For D = 0 constant maps give the exact relation."))), DescribeRole.Definition))));
}
