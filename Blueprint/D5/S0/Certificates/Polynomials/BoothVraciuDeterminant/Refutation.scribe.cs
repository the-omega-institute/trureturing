using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Certificates.Polynomials.BoothVraciuDeterminant;

internal sealed class RefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Certificates/Polynomials/BoothVraciuDeterminant/Refutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/boothvraciu2026lefschetzmatrices");

    private static readonly Formula K = F.Id("K");
    private static readonly Formula L = F.Id("L");
    private static readonly Formula A = F.Id("a");
    private static readonly Formula Nat = Seq(Mathbb, Grp(F.Id("N")));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A nonzero 83rd forward difference contradicts the predicted determinant degree of 82.",
        H("A counterexample to Booth and Vraciu's determinant degree formula"),
        Blocks(
            Definition("paper-matrix", "paperMatrix", "Polynomial matrix",
                MatrixType(),
                AssessedProvenance.FromLiterature(Source),
                Paragraph(Text(
                    "Equations (10) and (11) use one-based integer indices i and j, obtained "
                        + "by adding one to the underlying Fin values. Write B(t,k) for the falling "
                        + "factorial of t of order k divided by k!, with B(t,k)=0 for k<0. Here a "
                        + "denotes the paper's a₃. For j≤2L−a the entries are B(t,i−j+K) when i≤L "
                        + "and B(t,j−i+L−K) when i>L. For j>2L−a put ℓ=j−(2L−a+1). The entries "
                        + "are (−1)^(L−K+i−ℓ) B(t+L−i+ℓ,a−1) when i≤L and "
                        + "(−1)^(i−K−ℓ+ε) B(2L−i+ℓ,a−1) when i>L."))),
            Definition("determinant-polynomial", "determinantPolynomial", "Determinant polynomial",
                Equal(Apply("determinantPolynomial", K, L, A, Varepsilon),
                    Apply("det", Apply("paperMatrix", K, L, A, Varepsilon))),
                AssessedProvenance.FromLiterature(Source),
                Paragraph(Text("With K, L, a and ε natural, take the determinant of "),
                    Ref(Prefix + "paperMatrix"), Text(" over the rational polynomial ring."))),
            Definition("predicted-degree", "predictedDegree", "Predicted natural degree",
                PredictedDegree(),
                AssessedProvenance.FromLiterature(Source),
                Paragraph(Text(
                    "Conjecture 3.7 takes δ=L−K. For natural inputs K, L and a, all arithmetic "
                        + "inside toNat uses integer casts. At the witness (K,L,a,ε)=(5,10,5,0), "
                        + "the predicted degree is 100−25+7=82."))),
            Definition("degree-claim", "claim", "Conjecture 3.7",
                Seq(Name("claim"), Sp, Iff, Sp, Parenthesized(Claim())),
                AssessedProvenance.FromLiterature(Source),
                Paragraph(Text(
                    "The natural inputs and the five hypotheses give the range of Equation (12) "
                        + "and the two allowed parities. The degree in Lean is Polynomial.natDegree."))),
            Describe.Lean(
                DescribeId.Create("booth-vraciu-conjecture-3-7-refuted"),
                DeclarationHandle.Create(Prefix + "result"),
                H("Conjecture 3.7 is false"),
                StatementSource.FromAuthor(Disp(Seq(Neg, Sp, Parenthesized(Claim())))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "At each of the integers 0 through 83, the rational polynomial evaluation "
                            + "equals the cast of an integer determinant. Reducing those integer "
                            + "matrices modulo 1000003 preserves their determinants. Row swaps and "
                            + "lower and upper triangular factors certify all 84 reduced determinants. "
                            + "Their signed binomial sum is 375536 modulo 1000003, so the rational "
                            + "83rd unit forward difference at zero is nonzero.")),
                    Paragraph(Text(
                        "The 83rd difference of a polynomial of degree at most 82 vanishes. The "
                            + "witness therefore gives degree at least 83. These evaluations concern the "
                            + "polynomial with ε fixed at zero. The exact degree and the other parity "
                            + "are outside the scope of the Lean result."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("booth-vraciu-2026-determinant-degree"),
                    ResolutionKind.Refuted)))));

    private static DocumentBlock Definition(string id, string declaration, string title,
        Formula formula, AssessedProvenance provenance, DocumentBlock narrative) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.FromAuthor(Disp(formula)), provenance, Blocks(narrative),
            DescribeRole.Definition);

    private static Formula Name(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Apply(string name, params Formula[] arguments) =>
        new Formula.Apply(Name(name), [.. arguments]);
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula AtMost(Formula left, Formula right) => Seq(left, Sp, Le, Sp, right);

    private static Formula MatrixType()
    {
        var indices = Apply("Fin", Multiply(D(2), L));
        var polynomials = Seq(Mathbb, Grp(F.Id("Q")), OpenBracket, F.Id("X"), CloseBracket);
        return Seq(Apply("paperMatrix", K, L, A, Varepsilon), Colon, Sp,
            Apply("Matrix", indices, indices, polynomials));
    }

    private static Formula PredictedDegree()
    {
        var delta = Parenthesized(Subtract(L, K));
        var correction = Subtract(Add(Subtract(Subtract(L, K), K), Multiply(D(2), A)), D(3));
        var degree = Add(Subtract(new Formula.Power(L, D(2)), Multiply(A, delta)),
            Apply("max", D(0), correction));
        return Equal(Apply("predictedDegree", K, L, A), Apply("toNat", degree));
    }

    private static Formula Claim() =>
        Seq(Forall, Sp, K, Comma, Sp, L, Comma, Sp, A, Comma, Sp, Varepsilon, Colon, Sp, Nat,
            Comma, Sp,
            AtMost(D(1), K), Sp, To, Sp,
            AtMost(D(1), A), Sp, To, Sp,
            AtMost(Add(K, A), L), Sp, To, Sp,
            AtMost(L, Multiply(D(2), K)), Sp, To, Sp,
            AtMost(Varepsilon, D(1)), Sp, To, Sp,
            Equal(Apply("natDegree", Apply("determinantPolynomial", K, L, A, Varepsilon)),
                Apply("predictedDegree", K, L, A)));
}
