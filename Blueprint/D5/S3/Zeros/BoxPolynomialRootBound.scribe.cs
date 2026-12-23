using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros;

internal sealed class BoxPolynomialRootBoundDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Zeros/BoxPolynomialRootBound";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/ehrenborghapphedmarkhettle2017boxpolynomials");
    private static Formula Z => F.Id("z");
    private static Formula M => F.Id("m");
    private static Formula N => F.Id("n");
    private static Formula Field(string letter) => Seq(Mathbb, Grp(F.Id(letter)));
    private static Formula BoxAtZ => Seq(F.Id("B"), Underscore, Grp(M, Comma, N), Open, Z, Close);

    private static Formula Result => Seq(
        Forall, Sp, M, Comma, N, InMacro, Sp, Field("N"), Comma, Sp,
        Forall, Sp, Z, InMacro, Sp, Field("C"), Comma, Sp,
        BoxAtZ, Eq, D(0), Sp, Rightarrow, Sp,
        new Formula.Power(Seq(Open, Operatorname, Grp(F.Id("Im")), Sp, Z, Close), D(2)),
        Leq, Sp, new Formula.Fraction(Seq(N, M, Open, M, Minus, D(1), Close), D(2, 4)));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The square of each box-polynomial root ordinate is at most the width times the degree "
        + "times one less than the degree, divided by 24.",
        H("The squared bound on box-polynomial root ordinates"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("box-polynomial-partition-sum"),
                DeclarationHandle.Create(Module + ".partitionPolynomial"),
                H("The box polynomial of a rectangle"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "For natural m and n, the polynomial B(m,n) is the sum over all weakly decreasing "
                    + "lists of m natural numbers between zero and n, with each list included once. "
                    + "For a list with entries a, the summand is the product of the factors X+a. "
                    + "The empty list contributes one. The Lean encoding implements Definition 2.1 "
                    + "of Ehrenborg, Happ, Hedmark and Hettle, Box polynomials and the excedance "
                    + "matrix, arXiv:1708.09804v1, p. 2."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("box-polynomial-squared-root-ordinate-bound"),
                DeclarationHandle.Create(Module + ".partitionPolynomial_root_im_sq_le"),
                H("Squared ordinate bound for every root"),
                StatementSource.FromAuthor(Disp(Result)),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Conjecture 9.7 of Ehrenborg, Happ, Hedmark and Hettle, arXiv:1708.09804v1, "
                        + "p. 22, asks for a uniform bound of order m√n. The squared estimate implies "
                        + "that bound with constant 1/√24 by using m(m−1) ≤ m² and taking square roots. "
                        + "The degree-zero polynomial is one, the degree-one "
                        + "root is −n/2, and at width zero the polynomial is X to the power m. "
                        + "The same bound holds throughout these boundary cases.")),
                    Paragraph(Text(
                        "Splitting the partition sum at its last entry gives the box recurrence. "
                        + "The forward difference Δp(X)=p(X+1)−p(X) and multiplication by X obey "
                        + "the commutation rule that yields the same recurrence for the n-fold "
                        + "difference of X to the power m+n divided by n!. This is Theorem 2.6 "
                        + "of the source and gives an equivalent polynomial for every m and n.")),
                    Paragraph(Text(
                        "Centering at −n/2 replaces the forward differences by differences at "
                        + "shifts +1/2 and −1/2. A strict comparison of the products of squared "
                        + "moduli forces each centered root onto the imaginary axis. The coefficient "
                        + "below the leading term vanishes, and the ratio of the second coefficient "
                        + "below the leading term to the leading coefficient is nm(m−1)/24 for m≥2. "
                        + "Viète's formula and the degree-two Newton identity give the sum of "
                        + "squared ordinates nm(m−1)/12, with roots counted by multiplicity. "
                        + "A nonreal root and its conjugate contribute twice its square, giving "
                        + "the individual squared bound nm(m−1)/24.")),
                    Paragraph(Text(
                        "For positive width, after centering, making monic and rotating to real roots, the n-fold "
                        + "convolution of the width-one polynomial has differential symbol "
                        + "(2 sin(u/2)/u) to the power n. The general finite free convolution theorem "
                        + "of Marcus, Spielman and Srivastava, arXiv:1504.00350v1, Theorems 1.1 and 1.7, "
                        + "gives O(m+√(mn)) for this specialization, "
                        + "which implies the uniform order in Conjecture 9.7. The coefficient argument "
                        + "here gives the explicit squared bound."))),
                DescribeRole.Theorem))));
}
