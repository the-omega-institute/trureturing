using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.DingOriginalIndicator;

internal sealed class DingASevenCoordinatesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/DingOriginalIndicator/ASevenCoordinates.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RegularSequences/ding2026reduction");

    private static DocumentBlock DescribeEntry(string id, string name, string heading, string text,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id),
            DeclarationHandle.Create(Prefix + name), H(heading), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(text))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sixteen modulus-seven series coordinates are polynomially independent.",
        H("Series coordinates of the modulus-seven digit system"),
        Blocks(
            DescribeEntry("original-series", "aSevenSeries", "Ordinary generating series",
                "The coefficient at n is the rational cast of the original term a₇(n).",
                DescribeRole.Definition),
            DescribeEntry("digit-series", "coordinates", "Coordinate generating series",
                "Each power series has the corresponding entry of the digit vector as its coefficient.",
                DescribeRole.Definition),
            DescribeEntry("transition", "transition", "Transition matrix",
                "The polynomial transition is M₀ + xM₁, formed from the two digit matrices.",
                DescribeRole.Definition),
            DescribeEntry("degree-one-independence", "bounded_relation_zero",
                "Independence in degrees zero and one",
                "If a polynomial row of degree at most one annihilates the coordinate vector, "
                + "all its coefficients vanish.",
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("polynomial-independence"),
                DeclarationHandle.Create(Prefix + "independent_coordinates"),
                H("Polynomial independence"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Taking the ordinary generating series of each digit "
                        + "coordinate yields the vector V. The two digit equations give "
                        + "V(x) = (M₀ + xM₁)V(x²). The transition determinant at x = 2 is 87 modulo 101.")),
                    Paragraph(Text("The degree-one coefficient test uses the sixteen series "
                        + "followed by their shifts by x. In the row order 0 through 20, 22, 23, "
                        + "24, 26, 27, 32, 36, 37, 39, 44 and 48, the determinant is "
                        + "79 modulo 101.")),
                    Paragraph(Text("For a polynomial row relation of degree bound D > 1, "
                        + "multiply by the transition and take the even and odd sections. "
                        + "Each section gives a row relation of degree at most floor((D + 1)/2). "
                        + "The sections determine the product row. Since the transition has "
                        + "nonzero determinant, the finite coefficient test thus excludes "
                        + "all nonzero polynomial row relations."))),
                DescribeRole.Theorem))));
}
