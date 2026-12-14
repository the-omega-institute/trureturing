using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Depth.ContinuedFractions;

internal sealed class GravgaardLeeZeroResidueDocument : IScribeDocumentDefinition
{
    private const string Owner =
        "D5/S1/Depth/ContinuedFractions/GravgaardLeeZeroResidue.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Asymptotics/gravgaardlee2026decomposition");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A bounded continued fraction and a point in the unit-interval complement of the "
            + "bounded-digit union cannot sum to an integer.",
        H("Gravgaard and Lee’s Conjecture 2.8"),
        Blocks(
            Definition("bounded-digit-class", "Regular continued fractions with digits at most k",
                "boundedDigitClass",
                "Section 1.1 defines F≤k using infinite regular continued fractions "
                    + "[a₁,a₂,…] with 1 ≤ aᵢ ≤ k. For x in (0,1), the Lean definition "
                    + "requires every position of (GenContFract.of x).s to contain a pair "
                    + "with numerator one and an integer partial denominator in that range. "
                    + "Stream index n reads the (n+1)st digit. The limit equivalence identifies "
                    + "membership at each k with being the limit of the finite nested reciprocals "
                    + "of one infinite sequence of natural digits in [1,k]. The length-zero "
                    + "truncation is 0. A bound of zero gives an empty class."),
            Definition("bounded-digit-union", "The union of bounded-digit classes", "B",
                "B is the union of the stream digit classes over all natural digit bounds k. "
                    + "The equivalence at each k identifies B with the union of the paper’s "
                    + "nested-fraction limit sets."),
            Definition("conjecture-2-8", "Coverage by integer translates", "claim",
                "Section 2.1 uses the union of the nested-fraction limit sets from Section 1.1. "
                    + "For every real r, the claim asks for x in that union, y in its complement "
                    + "in [0,1], and an integer m with x + y = r + m. The complement includes "
                    + "both endpoints and every rational in [0,1]."),
            Describe.Lean(
                DescribeId.Create("gravgaard-lee-zero-residue"),
                DeclarationHandle.Create(Owner + "result"),
                H("The mixed sumset omits zero modulo one"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "The Gauss map sends x to the fractional part of 1/x and drops "
                        + "the first regular continued-fraction digit. Removing or restoring "
                        + "that first digit preserves membership in B for x in (0,1). "
                        + "For 0 < x < 1/2, one Gauss step from x and two from 1 − x reach "
                        + "the same tail. Applying the same identity to 1 − x treats x > 1/2. "
                        + "The stream at 1/2 terminates. It follows that x ∈ B if and only "
                        + "if 1 − x ∈ B.")),
                    Paragraph(Text(
                        "The proof identifies the limit union with B and converts integer-translate "
                        + "coverage into equivalent fractional-part coverage for the mixed sumset "
                        + "formed from B and its complement in [0,1]. Every such sum lies strictly "
                        + "between zero and two. An integer sum must therefore equal one, "
                        + "forcing the second summand to be "
                        + "1 − x, which belongs to B. The fractional-part image omits zero, "
                        + "which refutes the claim at r = 0."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("gravgaard-lee-2026-conjecture-2-8"),
                    ResolutionKind.Refuted)))));

    private static DocumentBlock Definition(string id, string title, string declaration, string prose) =>
        Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);
}
