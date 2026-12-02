using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.SeriesInequalities;

internal sealed class OccilBernsteinCorrectionConvergenceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/SeriesInequalities/OccilBernsteinCorrectionConvergence.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/AnalyticClosure/occil2026bernreq");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform convergence from below for the attained-maximum correction and a quartic obstruction to the midpoint bound and dyadic increase.",
        H("Bernstein correction convergence and quartic obstructions"),
        Blocks(
            Entry("maximum_corrected_uniform", "Uniform convergence from below", MaximumStatement(),
                "For continuous real u on I = [0,1], compactness supplies the attained absolute error M(n) for every n. "
                + "The notation maxError records both the bound and its attainment. The polynomial evaluation equals "
                + "Mathlib's Bernstein approximation on I, so M(n) is the supremum norm of its error and tends to zero. "
                + "The corrected values are below u, with absolute error at most 2M(n). These bounds give uniform "
                + "convergence along any degrees d(k) tending to infinity, in particular d(k) = k and d(k) = 2^(k+1)."),
            Entry("midpoint_below_iff", "When midpoint correction gives a lower bound", MidpointStatement(),
                "The nonnegative Bernstein weights sum to one and have the evaluation point as the weighted "
                + "mean of the grid nodes at positive degree. Jensen's inequality therefore makes the raw error "
                + "nonnegative on I for convex u. The midpoint-corrected polynomial lies below u on all of I "
                + "exactly when this absolute error attains its maximum at the midpoint."),
            Entry("quartic", "The symmetric quartic", Seq(
                    Forall, Sp, x, InMacro, Sp, Real, Comma, Quartic(x), Eq, Fraction(1, 2), Plus,
                    Open, x, Minus, Fraction(1, 2), Close, Caret, Grp(D(4))),
                "The quartic is centered at the midpoint of the unit interval.", DescribeRole.Definition),
            Entry("quartic_obstructions", "Midpoint overshoot and dyadic decrease", QuarticStatement(),
                "The quartic is continuous, symmetric, and admissible, meaning convex on I with values in (0,1]. "
                + "With t = x(1−x), the raw errors at degrees two and four are 3t/8−t² and "
                + "17t/64−29t²/32. The degree-two error has maximum 9/256 at x = 1/4 and midpoint "
                + "value 1/32. Subtracting the midpoint error leaves an excess of 1/256 at x = 1/4. "
                + "At degree four the error at x = 1/5 is 193/10000, larger than 147/8192 at x = 1/4. "
                + "Thus the degree-four maximum correction lies strictly below the degree-two correction at x = 1/4, "
                + "where the degree-two correction equals the quartic."))));

    private static DocumentBlock Entry(string name, string title, Formula formula, string prose,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create("occil-" + name.Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role);

    private static readonly Formula u = F.Id("u"), x = F.Id("x"), n = F.Id("n"), k = F.Id("k"),
        d = F.Id("d"), m = F.Id("M"), q = F.Id("q"), bigN = F.Id("N"), interval = F.Id("I");
    private static readonly Formula Natural = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula Real = Seq(Mathbb, Grp(F.Id("R")));
    private static readonly Formula AtTop = F.Id("atTop");

    private static Formula Fraction(long numerator, long denominator) =>
        Seq(Frac, Grp(Num(numerator)), Grp(Num(denominator)));

    private static Formula Bernstein(Formula degree, Formula f, Formula point) =>
        Seq(F.Id("B"), Underscore, Grp(degree), Open, f, Close, Open, point, Close);

    private static Formula At(Formula f, Formula argument) => Seq(f, Open, argument, Close);

    private static Formula Quartic(Formula point) => At(q, point);

    private static Formula MaxError(Formula f, Formula degree, Formula error) =>
        Call("maxError", f, degree, error);

    private static Formula MidpointError(Formula f, Formula degree) =>
        Call("midpointError", f, degree);

    private static Formula MaximumStatement() => Seq(
        Forall, Sp, u, Colon, Real, To, Real, Comma, d, Colon, Natural, To, Natural, Comma, Nl,
        Call("ContinuousOn", u, interval), Sp, Land, Sp, Call("Tendsto", d, AtTop, AtTop), Implies, Sp, Nl,
        Exists, Sp, m, Colon, Natural, To, Real, Comma, Nl,
        Open, Forall, Sp, n, InMacro, Sp, Natural, Comma, MaxError(u, n, At(m, n)), Close,
        Sp, Land, Sp, Call("Tendsto", m, AtTop, Call("nhds", D(0))), Sp, Land, Sp, Nl,
        Open, Forall, Sp, n, InMacro, Sp, Natural, Comma, x, InMacro, Sp, interval, Comma,
        Bernstein(n, u, x), Minus, At(m, n), Le, Sp, At(u, x), Sp, Land, Sp,
        Lvert, Sp, Bernstein(n, u, x), Minus, At(m, n), Minus, At(u, x), Rvert, Sp,
        Le, Sp, D(2), At(m, n), Close, Sp, Land, Sp, Nl,
        Call("TendstoUniformlyOn",
            Seq(Open, k, Comma, x, Close, Mapsto, Sp, Bernstein(At(d, k), u, x), Minus, At(m, At(d, k))),
            u, AtTop, interval));

    private static Formula MidpointStatement() => Seq(
        Forall, Sp, u, Colon, Real, To, Real, Comma, n, InMacro, Sp, Natural, Comma,
        Call("ConvexOn", interval, u), Sp, Land, Sp, D(0), Lt, n, Implies, Sp, Nl,
        Open, Open, Forall, Sp, x, InMacro, Sp, interval, Comma,
        Bernstein(n, u, x), Minus, MidpointError(u, n), Le, Sp, At(u, x), Close, Sp, Iff, Sp,
        MaxError(u, n, MidpointError(u, n)), Close);

    private static Formula QuarticStatement() => Seq(
        Call("Continuous", q), Sp, Land, Sp, Call("admissible", q), Sp, Land, Sp,
        Open, Forall, Sp, x, InMacro, Sp, Real, Comma, Quartic(Seq(D(1), Minus, x)), Eq, Quartic(x), Close,
        Sp, Land, Sp, Nl,
        MaxError(q, D(2), Fraction(9, 256)), Sp, Land, Sp,
        MidpointError(q, D(2)), Eq, Fraction(1, 32), Sp, Land, Sp, Nl,
        Bernstein(D(2), q, Fraction(1, 4)), Minus, MidpointError(q, D(2)), Minus,
        Quartic(Fraction(1, 4)), Eq, Fraction(1, 256), Sp, Land, Sp, Nl,
        Open, Forall, Sp, m, Comma, bigN, InMacro, Sp, Real, Comma,
        MaxError(q, D(2), m), Sp, Land, Sp, MaxError(q, D(4), bigN), Implies, Sp,
        Bernstein(D(4), q, Fraction(1, 4)), Minus, bigN, Lt,
        Bernstein(D(2), q, Fraction(1, 4)), Minus, m, Close);
}
