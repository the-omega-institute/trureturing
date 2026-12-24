using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Walks.VirenP8;

internal sealed class ExplicitDensityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Walks/VirenP8/ExplicitDensity";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Observer/viren2026uniformaveragemixing");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An explicit smooth probability density gives uniform average mixing on the eight-vertex path.",
        H("An explicit positive-time density for uniform average mixing on the eight-vertex path"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("viren-p8-explicit-density"),
                DeclarationHandle.Create(Module + ".result"),
                H("A squared-sinc sampling density"),
                StatementSource.FromAuthor(F.Disp(DensityStatement())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Viren asks in the third question of Section 7 whether there is a natural explicit sampling density on the eight-vertex path. "
                            + "The matrix A has entry one for consecutive vertices numbered zero through seven and zero otherwise. "
                            + "The real sinc function equals sin(x)/x away from zero and equals one at zero. "
                            + "Use the restriction of the displayed density to positive times.")),
                    Paragraph(Text(
                        "In the moment formula, m(r,s) equals one for equal mode indices, minus one eighth for distinct indices of the same parity, "
                            + "and zero for opposite parities. Lambda at mode r is twice the cosine of (r+1) pi/9. "
                            + "The moment formula holds for every ordered pair of modes numbered zero through seven.")),
                    Paragraph(Text(
                        "The cosine upper bound of one makes each trigonometric factor nonnegative. "
                            + "Multiplication by a character for an eigenvalue difference shifts the terms of the product on an integer lattice. "
                            + "The constant coefficient after the shift has numerator 48, minus 6, or 0 over denominator 48. "
                            + "The same computation applies to every ordered pair.")),
                    Paragraph(Text(
                        "The bound on the lattice indices reduces frequency separation to the integer box of radius ten in the first two coordinates. "
                            + "Rational bounds from the cubic for a and the identity b = a squared minus two give integer approximations at scale one million "
                            + "with error at most one in each scaled coordinate. The nonzero residues stay at least 2500 from multiples of one million, "
                            + "and the perturbation is at most 20. The triangular Fourier transform of the squared-sinc window therefore retains precisely the zero frequency. "
                            + "Evenness of the cosine-weighted integrands gives the factor of two on the positive half-line.")),
                    Paragraph(Text(
                        "The Dirichlet sine vectors diagonalize the consecutive-vertex adjacency. Expanding the squared complex modulus gives the ordered cosine sum. "
                            + "Completeness of the sine projectors and its reversal-signed form give the two parity contributions. "
                            + "The sum of the squares of the projectors is (2 plus the equality indicator plus the reversal indicator) divided by 18. "
                            + "Combining these sums with the target moments gives one eighth for every pair of vertices."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("viren-2026-p8-explicit-sampling-density"),
                    ResolutionKind.Proved)))));

    private static Formula DensityStatement()
    {
        var reals = F.Seq(F.Mathbb, F.Grp(F.Id("R")));
        var interval = F.Seq(F.Open, Num(0), F.Comma, F.Infty, F.Close);
        var vertices = Call("Fin", Num(8));
        var t = Id("t");
        var r = Id("r");
        var s = Id("s");
        var u = Id("u");
        var v = Id("v");
        var a = Id("a");
        var b = Id("b");
        var eta = Id("eta");
        var f = Id("f");
        var value = Call("f", t);
        var x = Multiply(a, t);
        var y = Multiply(b, t);
        var left = Subtract(Num(1), Frac(
            Add(Add(Call("cos", Add(Multiply(Num(2), x), y)),
                Call("cos", Add(x, Multiply(Num(2), y)))), Call("cos", Subtract(x, y))), Num(4)));
        var right = Subtract(Num(1), Frac(
            Add(Add(Call("cos", Subtract(Add(x, y), t)), Call("cos", Add(x, t))),
                Call("cos", Add(y, t))), Num(3)));
        var sincSquare = new Formula.Power(Call("sinc", Multiply(eta, t)), Num(2));
        var scale = Multiply(Frac(Multiply(Num(2), eta), F.Pi), sincSquare);
        var gap = Parenthesize(Subtract(Lambda(r), Lambda(s)));
        var cosine = Call("cos", Multiply(gap, t));
        var transition = Call("exp", Multiply(Multiply(Id("i"), t), Id("A")));
        var probability = Call("normSq", new Formula.Apply(transition, [u, v]));
        var smoothClass = F.Seq(F.Id("C"), F.Caret, F.Grp(F.Infty), interval);
        return new Formula.Aligned([
            F.Seq(Equal(a, Multiply(Num(2), Call("cos", Frac(Multiply(Num(2), F.Pi), Num(9))))),
                F.Comma, F.Quad, F.Sp,
                Equal(b, Multiply(Num(2), Call("cos", Frac(Multiply(Num(4), F.Pi), Num(9))))),
                F.Comma, F.Quad, F.Sp, Equal(eta, Frac(Num(1), Num(1024)))),
            ForAll(t, reals, Equal(value,
                Multiply(Multiply(scale, Parenthesize(left)), Parenthesize(right)))),
            F.Seq(ForAll(t, reals, new Formula.Relation(Num(0),
                    FormulaRelationOperator.LessThanOrEqual, value)),
                F.Comma, F.Quad, F.Sp, f, F.Sp, F.InMacro, F.Sp, smoothClass,
                F.Comma, F.Quad, F.Sp, Call("IntegrableOn", f, interval)),
            Equal(Integral(value), Num(1)),
            ForAll(r, vertices, ForAll(s, vertices, Equal(Integral(Multiply(value, cosine)), Call("m", r, s)))),
            ForAll(u, vertices, ForAll(v, vertices,
                Equal(Integral(Multiply(value, probability)), Frac(Num(1), Num(8)))))
        ]);
    }

    private static Formula Lambda(Formula index) => new Formula.Subscript(F.LambdaLower, index);

    private static Formula Parenthesize(Formula term) => F.Seq(F.Left, F.Open, term, F.Right, F.Close);

    private static Formula Frac(Formula numerator, Formula denominator) =>
        new Formula.Fraction(numerator, denominator);

    private static Formula ForAll(Formula name, Formula type, Formula conclusion) =>
        F.Seq(F.Forall, F.Sp, name, F.Colon, F.Sp, type, F.Comma, F.Sp, conclusion);

    private static Formula Integral(Formula integrand) =>
        F.Seq(F.Int, F.Underscore, F.Grp(Num(0)), F.Caret, F.Grp(F.Infty), F.Thin,
            integrand, F.Thin, F.Id("d"), F.Id("t"));
}
