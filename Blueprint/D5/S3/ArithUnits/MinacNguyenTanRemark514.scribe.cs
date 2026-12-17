using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ArithUnits;

internal sealed class MinacNguyenTanRemark514Document : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ArithUnits/minacnguyentan2026isomorphic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Distinct divisor sets give isomorphic gcd-graphs at a fixed polynomial modulus "
            + "whose irreducible factors have degrees 1, 2 and 3.",
        H("Isomorphic gcd-graphs at a fixed polynomial modulus"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("minac-nguyen-tan-remark-5-14"),
                DeclarationHandle.Create("D5/S3/ArithUnits/MinacNguyenTanRemark514.result"),
                H("Refutation of Mináč–Nguyen–Tân Remark 5.14"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Remark 5.14 asks whether two distinct sets of proper divisors of a fixed "
                        + "nonunit polynomial over a finite field always give nonisomorphic gcd-graphs "
                        + "when distinct irreducible factors have unequal degrees. Divisors up to "
                        + "associates are represented by their monic polynomials. The graph has "
                        + "vertices in the quotient by the principal ideal (f), and quotient classes "
                        + "of p and q are adjacent exactly when the monic gcd of p − q and f lies "
                        + "in the divisor set. The Lean claim retains the arbitrary finite field, "
                        + "the common modulus, the factor degree hypothesis, and the distinctness "
                        + "and exclusion conditions on the divisor sets.")),
                    Paragraph(Text(
                        "Over F₂ take A = X, B = X² + X + 1, C = X³ + X + 1 and f = ABC. "
                        + "Every monic irreducible factor of f is A, B or C. The first divisor set "
                        + "is {1, A, B, AB} and the second is {1, A, B, C, AC, BC}. Membership in the "
                        + "first set for a divisor of f means C does not divide it. Membership "
                        + "in the second means AB does not divide it.")),
                    Paragraph(Text(
                        "The Chinese remainder theorem splits the quotient into coordinates "
                        + "modulo AB and C. The first graph is adjacent exactly when the C "
                        + "coordinates differ, and the second exactly when the AB coordinates "
                        + "differ. Each coordinate is represented by the three coefficients of "
                        + "its unique remainder of degree below three, including zero. Swapping those coefficient "
                        + "vectors gives the graph isomorphism."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("minac-nguyen-tan-remark-5-14"),
                    ResolutionKind.Refuted))), []));
}
