using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Certificates.Polynomials;

internal sealed class GreenfieldCBRefutationDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PrimeForms/greenfield1998bertrand");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Greenfield–Greenfield Conjecture 1 is false",
        H("A polynomial counterexample to eventual combinatorial Bertrand pairing"),
        Blocks(
            Paragraph(Text(
                "Greenfield and Greenfield's Journal of Integer Sequences 1 (1998), "
                    + "Article 98.1.2, Conjecture 1 asserts that every integer-coefficient "
                    + "polynomial positive on positive integers has eventual combinatorial "
                    + "Bertrand property exactly when f(x)+f(y) is irreducible and has "
                    + "content 1. Definition 2 quantifies over a threshold K and every "
                    + "k > K, with a pairing of the complete prefix f(1), ..., f(2k). "
                    + "The paper leaves the coefficient ring for irreducibility implicit.")),
            Describe.Lean(
                DescribeId.Create("greenfield-conjecture-one-refuted"),
                DeclarationHandle.Create(
                    "D5/S0/Certificates/Polynomials/GreenfieldCBRefutation.result"),
                H("The published equivalence is false"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Take f(n) = n^2 + 2. The formal claim uses f in Z[x], "
                            + "substitutes independent variables in Z[x,y], and defines "
                            + "content as the natural gcd of the absolute coefficients. "
                            + "The witness is positive for every positive integer, "
                            + "x^2 + y^2 + 4 is irreducible over Z[x,y], and its "
                            + "coefficient gcd is 1. A factorization of the monic quadratic "
                            + "in x would force opposite constant coefficients at y=0 "
                            + "whose product is 4, contradicting nonpositivity of the "
                            + "negative square.")),
                    Paragraph(Text(
                        "For every k >= 1, an index i with 3 not dividing i+1 has "
                            + "f(i+1) divisible by 3. Two such values have a sum divisible "
                            + "by 3 and greater than 3, so they cannot form a prime sum. "
                            + "A partner involution would inject all nonmultiples of 3 "
                            + "among the first 2k indices into the multiples of 3, but "
                            + "there are more nonmultiples. Thus no nonempty even prefix has "
                            + "the required pairing, so the eventual property fails.")),
                    Paragraph(Text(
                        "The failure is in the sufficiency direction. Necessity is a separate question."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("greenfield-greenfield-conjecture-one-refutation"),
                    ResolutionKind.Refuted))),
        []));
}
