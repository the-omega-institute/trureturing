using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Decoherence;

internal sealed class GeometricSurvivalLevelsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Decoherence/GeometricSurvivalLevels.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A quantum system with finitely many energy levels can keep an exactly geometric survival probability only for a bounded number of steps.",
        H("How long finitely many levels can decay geometrically"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("geometric-survival-horizon-bound"),
                DeclarationHandle.Create(Module + "horizon_bound"),
                H("The horizon bound"),
                StatementSource.FromAuthor(Disp(Horizon())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A state with weights p(k) on n eigenvectors, whose eigenvalues z(k) have modulus one, returns to itself after t steps with "
                        + "amplitude a(t), the sum of p(k)z(k)^t. The hypotheses say that the return probability |a(t)|^2 equals x^t for every t from 1 to T. "
                        + "Weights may vanish and eigenvalues may coincide.")),
                    Paragraph(Text(
                        "The matrix with entries x^|i-j|, for i and j from 0 to T, has the entries |a(i-j)|^2. Its quadratic form at a real vector y is the sum over "
                        + "pairs of levels k and l of p(k)p(l) times the squared modulus of the sum of y(j)(z(k)/z(l))^j. The pairs with k = l "
                        + "contribute the sum of p(k)^2 times c^2, where c is the sum of the y(j), and the other pairs contribute nonnegative terms.")),
                    Paragraph(Text(
                        "Take y(j) = (1 - x)/(1 + x), increased by x/(1 + x) at each of the two ends. A geometric series shows that every row of the matrix "
                        + "has product 1 with y, so the quadratic form equals c, and c = 1 + T(1 - x)/(1 + x). Comparing the two values gives the first inequality. "
                        + "The sum of the p(k)^2 is at least 1/n, which gives the second.")),
                    Paragraph(Text(
                        "For T at least 1 the condition that x is nonnegative follows from the survival law. "
                        + "For T = 0 the first inequality always holds and the second holds when x is at least -1; it can fail below that, as n = 2 and x = -2 show."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("geometric-survival-matrix-criterion"),
                DeclarationHandle.Create(Module + "levels_of_comparisonMatrix_posDef"),
                H("A matrix that forces many levels"),
                StatementSource.FromAuthor(Disp(Criterion())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Here M(x,T) is the real matrix with rows and columns 0 to T, with diagonal entries 1 and off-diagonal entries -(√x)^|i-j|. "
                        + "For negative x the square root is read as 0. A negative x is possible only for T = 0, since the law at t = 1 makes x a squared modulus, "
                        + "so for negative x and T at least 1 the statement is empty.")),
                    Paragraph(Text(
                        "If n is at most T, there is a nonzero complex vector v such that the sum of v(j)z(k)^j vanishes for every level k. Then the "
                        + "quadratic form of the moment matrix at v is zero. Its diagonal entries are 1 and its other entries have modulus (√x)^|i-j|, so the form is at least the "
                        + "quadratic form of M(x,T) at the vector of moduli |v(j)|, which is positive. This is a contradiction."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("geometric-survival-criterion-range"),
                DeclarationHandle.Create(Module + "comparisonMatrix_posDef_iff"),
                H("Where the matrix criterion applies at all times"),
                StatementSource.FromAuthor(Disp(Range())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Write r = √x. The entries of row i outside the diagonal have absolute values with sum (2r - r^(i+1) - r^(T-i+1))/(1 - r) when r is less than 1. "
                        + "For r at most 1/3 this is less than 1, so the matrix is strictly diagonally dominant and positive definite.")),
                    Paragraph(Text(
                        "For r between 1/3 and 1, the sum of all entries, multiplied by 1 - r, is at most (T + 1)(1 - 3r) + 2r/(1 - r). This is negative for large T, so the "
                        + "quadratic form at the all-ones vector is negative. For r at least 1 the matrix with T = 1 already fails.")),
                    Paragraph(Text(
                        "The square root of a negative number is read as 0, so the matrix is the identity for x at most 0. "
                        + "Together with the preceding theorem, a geometric law with x at most 1/9 through time T needs at least T + 1 levels."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("geometric-survival-two-three-levels"),
                DeclarationHandle.Create(Module + "horizon_of_few_levels"),
                H("Two and three levels"),
                StatementSource.FromAuthor(Disp(FewLevels())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Levels of weight zero may be added, so assume three levels. Let y(1), y(2), y(3) be the cosines of the three phase differences and w(1), w(2), w(3) twice the products of "
                        + "the corresponding weights. Each |a(t)|^2 is a constant plus the sum of w(k) times the Chebyshev polynomial of degree t at y(k). Hence the "
                        + "moments m(j), the sums of w(k)(1 - y(k))y(k)^j, are fixed polynomials in x for j up to T - 1.")),
                    Paragraph(Text(
                        "With two levels only one product is nonzero, so m(0)m(2) = m(1)^2. For T at least 3 this reads (x - 1)^2(x + 1) = 0, "
                        + "which is impossible for nonnegative x different from 1.")),
                    Paragraph(Text(
                        "With three levels the phase differences add up to zero, so 1 - y(1)^2 - y(2)^2 - y(3)^2 + 2y(1)y(2)y(3) = 0. For T at least 5 there are also two Vieta "
                        + "relations among m(0) to m(4). Eliminating the second and third elementary symmetric functions of the y(k) leaves, for their sum e, "
                        + "the equation 4e^2 + (6 - 2x)e + x^2 - x + 2 = 0. Its discriminant is 4(1 + x)(1 - 3x), so x is at most 1/3. The horizon bound "
                        + "with n = 3 and T at least 5 requires x to be at least 3/7. This is a contradiction.")),
                    Paragraph(Text(
                        "The value x = 1 must be excluded, since one stationary level keeps the law with x = 1 forever."))),
                DescribeRole.Theorem))));

    private static Formula X(string name) => F.Id(name);
    private static Formula Set(string name) => Seq(Mathbb, Grp(X(name)));
    private static Formula FinN => Seq(Operatorname, Grp(X("Fin")), Open, X("n"), Close);
    private static Formula At(string name, string index) => Seq(X(name), Open, X(index), Close);
    private static Formula Ratio => new Formula.Fraction(Seq(X("T"), Open, D(1), Minus, X("x"), Close), Seq(D(1), Plus, X("x")));
    private static Formula Matrix => Seq(X("M"), Open, X("x"), Comma, X("T"), Close);
    private static Formula SumLevels(Formula body) => Seq(new Formula.Subscript(Sum, X("k")), Sp, body);

    private static Formula Binders() => Seq(
        Forall, Sp, X("n"), Comma, X("T"), InMacro, Sp, Set("N"), Comma, Sp,
        Forall, Sp, X("p"), Colon, FinN, To, Sp, Set("R"), Comma, Sp,
        Forall, Sp, X("z"), Colon, FinN, To, Sp, Set("C"), Comma, Sp,
        Forall, Sp, X("x"), InMacro, Sp, Set("R"), Comma);

    private static Formula Weights() => Seq(
        Open, Forall, Sp, X("k"), Comma, Sp, D(0), Leq, Sp, At("p", "k"), Close, Sp, Land, Sp,
        SumLevels(At("p", "k")), Eq, D(1), Sp, Land, Sp,
        Open, Forall, Sp, X("k"), Comma, Sp, Lvert, Sp, At("z", "k"), Rvert, Eq, D(1), Close, Sp, Land);

    private static Formula Law() => Seq(
        Open, Forall, Sp, X("t"), InMacro, Sp, Set("N"), Comma, Sp, D(1), Leq, Sp, X("t"), Leq, Sp, X("T"), Sp, Rightarrow, Sp,
        Lvert, Sp, SumLevels(Seq(At("p", "k"), At("z", "k"), Caret, Grp(X("t")))), Rvert, Caret, Grp(D(2)), Eq,
        X("x"), Caret, Grp(X("t")), Close);

    private static Formula Horizon() => new Formula.Aligned([
        Binders(),
        Weights(),
        Seq(Law(), Sp, Land, Sp, D(0), Leq, Sp, X("x"), Sp, Rightarrow),
        Seq(Open, SumLevels(Seq(At("p", "k"), Caret, Grp(D(2)))), Close, Sp, Open, D(1), Plus, Ratio, Close, Leq, Sp, D(1), Sp, Land, Sp,
            X("T"), Open, D(1), Minus, X("x"), Close, Leq, Sp, Open, X("n"), Minus, D(1), Close, Open, D(1), Plus, X("x"), Close),
    ]);

    private static Formula Criterion() => new Formula.Aligned([
        Binders(),
        Weights(),
        Seq(Law(), Sp, Land, Sp, Operatorname, Grp(X("PosDef")), Open, Matrix, Close, Sp, Rightarrow),
        Seq(X("T"), Plus, D(1), Leq, Sp, X("n")),
    ]);

    private static Formula Range() => Seq(
        Forall, Sp, X("x"), InMacro, Sp, Set("R"), Comma, Sp,
        Open, Open, Forall, Sp, X("T"), InMacro, Sp, Set("N"), Comma, Sp, Operatorname, Grp(X("PosDef")), Open, Matrix, Close, Close, Sp,
        Leftrightarrow, Sp, X("x"), Leq, Sp, new Formula.Fraction(D(1), D(9)), Close);

    private static Formula FewLevels() => new Formula.Aligned([
        Binders(),
        Weights(),
        Seq(Law(), Sp, Land, Sp, X("x"), Neq, Sp, D(1), Sp, Rightarrow),
        Seq(Open, X("n"), Leq, Sp, D(2), Sp, Rightarrow, Sp, X("T"), Leq, Sp, D(2), Close, Sp, Land, Sp,
            Open, X("n"), Leq, Sp, D(3), Sp, Rightarrow, Sp, X("T"), Leq, Sp, D(4), Close),
    ]);
}
