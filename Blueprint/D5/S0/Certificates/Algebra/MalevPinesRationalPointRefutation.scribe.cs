using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Certificates.Algebra;

internal sealed class MalevPinesRationalPointRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/malevpines2020rps");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The image of the RPS square map on the rational points over the field of seven "
            + "elements lies in a proper Zariski closed subset.",
        H("Malev–Pines Conjecture 13 on Rational Points"),
        Blocks(
            Definition("points", "Points", "The free coordinate space has basis (1, P, R, S)."),
            Definition("basis-vector", "basisVector", "A coordinate basis vector has one in its own slot."),
            Definition("basis-product", "basisProduct",
                "The basis is idempotent, 1 is the unit, and the unordered mixed products are "
                + "PR = P, PS = S, and RS = R."),
            Definition("product", "product",
                "The product extends the basis table bilinearly. It is commutative, and the "
                + "bracketings (PR)S and P(RS) give S and P respectively."),
            Definition("trace", "trace", "The trace sums the four coordinates and is multiplicative."),
            Definition("monomial", "Monomial",
                "A bracketed monomial is a variable or a binary product of bracketed monomials."),
            Definition("degree", "degree", "The degree counts variable occurrences."),
            Definition("evaluate-monomial", "evalMonomial",
                "Substitute the input for each variable and evaluate each binary multiplication in order."),
            Definition("bracketed-polynomial", "BracketedPolynomial",
                "The polynomial is a finite coefficient combination of bracketed monomials."),
            Definition("evaluate", "evaluate", "Sum the scaled evaluations of the monomials."),
            Definition("homogeneous", "Homogeneous", "All monomials in the support have a common degree."),
            Definition("coefficient-sum", "coefficientSum", "Sum the coefficients of the monomials."),
            Definition("point-to-prime", "pointToPrime",
                "A point maps to the kernel of its coordinate polynomial evaluation."),
            Definition("rational-zariski", "rationalZariski",
                "The topology induced by the map to the prime spectrum has precisely the common "
                + "zero sets of coordinate polynomials as its closed sets."),
            Definition("zero-set", "zeroSet", "Every polynomial in the given family vanishes at the point."),
            Definition("claim", "claim",
                "Over every coefficient field, each homogeneous one-variable polynomial with "
                + "nonzero coefficient sum has dense image in the rational-point Zariski topology."),
            Definition("square-polynomial", "squarePolynomial",
                "Over the field of seven elements, the monomial (XX) has coefficient one and degree two."),
            Definition("trace-polynomial", "tracePolynomial", "Sum the four coordinate variables."),
            Definition("separating-polynomial", "Q",
                "Take the fourth power of the trace polynomial minus the trace polynomial."),
            Definition("excluded-point", "threeRock", "The rock coordinate is three and the others are zero."),
            Describe.Lean(DescribeId.Create("rational-point-claim-refuted"),
                DeclarationHandle.Create(Prefix + "result"), H("Refutation on rational points"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The output trace of a square is the square of the input trace. In the field "
                    + "of seven elements every scalar square is fixed by fourth power. Thus Q "
                    + "vanishes throughout the image and takes the value one at 3R. Its proper "
                    + "closed zero set contains the closure of the image."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("malev-pines-conjecture-13-rational-points"),
                    ResolutionKind.Refuted)))));

    private static DocumentBlock Definition(string id, string declaration, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(id),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);
}
