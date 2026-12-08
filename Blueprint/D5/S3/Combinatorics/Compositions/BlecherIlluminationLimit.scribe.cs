using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Compositions;

internal sealed class BlecherIlluminationLimitDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Compositions/BlecherIlluminationLimit.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/blecher2025casting");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two-sided finite estimates and the limit for the lattice visibility count in Conjecture 32.",
        H("The limiting proportion of northwest-lit square cells"),
        Blocks(
            Describe.Lean(DescribeId.Create("total-cells-normalized-bounds"),
                DeclarationHandle.Create(Owner + "totalCells_normalized_bounds"),
                H("Finite bounds for the lit-cell proportion"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For each n ≥ 3, divide the total lit-square count by n times 2 raised to n − 1. "
                        + "The result is at least 3/8 − 1/(8n) and at most 3/8 + 27/(8n). Combine the "
                        + "additive cell identity with the bounds for the mean node count at n, n − 1, and n "
                        + "− 2."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("total-cells-normalized-tendsto"),
                DeclarationHandle.Create(Owner + "totalCells_normalized_tendsto"),
                H("The lattice-count limit for Conjecture 32"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Conjecture 32, p. 172, asks for the limit of the proportion of squares lit across "
                        + "all compositions of a given weight. It states, “The proportion of cells that are "
                        + "lit by North West light in compositions of n tends to 3/8 as n → ∞.” At each "
                        + "positive weight there are 2 raised to n − 1 ordered compositions and each "
                        + "contributes exactly n squares. The normalized aggregate thus has the stated "
                        + "denominator. The two finite error terms tend to zero as n tends to infinity over "
                        + "the naturals.")),
                    Paragraph(Text(
                        "The numerator here counts squares by their lattice-corner predicate. The "
                        + "real-ray model uses the same count at each weight by the boundary-point "
                        + "equivalence in BlecherRealRay."))),
                DescribeRole.Theorem))));
}
