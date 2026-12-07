using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.HilbertOperators;

internal sealed class BakerQuarticThresholdDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/HilbertOperators/BakerQuarticThreshold";
    private static readonly LibraryNoteRef Baker =
        LibraryNoteRef.Create("D5/L/HilbertOperators/baker2014anisotropic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Baker's normalized quartic integral operator has spectral threshold one.",
        H("The exact threshold for Baker's quartic integral operator"),
        Blocks(
            D("L2RealLine", "Complex Lebesgue L²",
                Seq(V("L2RealLine"), Sp, Eq, Sp,
                    Call("Lp", V("Complex"), Num(2), Call("volume", V("Real")))),
                AssessedProvenance.FromRepo(), DescribeRole.Definition,
                "The carrier is complex L² on the real line with Lebesgue measure."),
            D("RealizesIntegral", "The integral equation almost everywhere", RealizationStatement(),
                AssessedProvenance.FromLiterature(Baker), DescribeRole.Definition,
                "Every input is mapped to the almost-everywhere class given by the integral in equation (1) at t = 2. "
                + "The normalized kernel includes the factor 1/π."),
            D("claim", "The exact operator threshold",
                Seq(V("claim"), Sp, Leftrightarrow, Sp, Par(ThresholdStatement())),
                AssessedProvenance.FromRepo(Baker), DescribeRole.Definition,
                "Baker, arXiv v2, p. 13, §4.4. \"Open Problem. Determine whether or not Kₜ,ₐ admits a negative eigenvalue for "
                + "t = 2 and 0 < a ≤ 12 =: a₀(2).\" "
                + "The claim gives the answer on the full positive parameter line and specifies existence and uniqueness "
                + "of the compact self-adjoint realization with the normalized integral action. The integrand is Lebesgue integrable at each real x for each L² input."),
            D("result", "The spectral threshold is one", V("claim"),
                AssessedProvenance.FromRepo(Baker), DescribeRole.Theorem,
                "On Baker's interval the operator has no negative eigenvalue on (0, 1] and has a strictly negative "
                + "eigenvalue with a nonzero eigenvector on (1, 12]. The positive half follows from the quartic factorization, "
                + "Schur products and a reproducing kernel Hilbert space realization. Above one a two-point imaginary "
                + "obstruction transfers via Cauchy's formula to a strict real Gram witness. Interval indicators give a "
                + "negative quadratic form and compact self-adjoint spectral theory gives the eigenvalue.",
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("baker-2014-quartic-operator-threshold"), ResolutionKind.Proved)))));

    private static DocumentBlock.Describe D(string declaration, string title, Formula formula,
        AssessedProvenance provenance, DescribeRole role, string prose,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("baker-quartic-threshold-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Owner + "." + declaration), H(title),
            StatementSource.FromAuthor(Disp(formula)), provenance, Blocks(Paragraph(Text(prose))), role, openProblemResolutionClaim: resolution);

    private static Formula V(string name) => F.Id(name);
    private static Formula Num(byte value) => F.D(value);
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(V(name))), [.. arguments]);
    private static Formula Par(Formula value) => Seq(Left, Open, value, Right, Close);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Some(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula OperatorType() => Call("CLM", V("Complex"), V("L2RealLine"), V("L2RealLine"));

    private static Formula RealizationStatement()
    {
        var a = V("a");
        var f = V("f");
        var x = V("x");
        var y = V("y");
        var t = V("T");
        var integrand = Call("mul", Call("ofReal", Call("normalizedKernel", a, x, y)), Call("Apply", f, y));
        return All("a", V("Real"), All("T", OperatorType(),
            Seq(Call("RealizesIntegral", a, t), Sp, Leftrightarrow, Sp,
                All("f", V("L2RealLine"), Call("EventuallyEq", Call("ae", Call("volume", V("Real"))),
                    Call("CoeFun", Call("Apply", t, f)),
                    Seq(LambdaLower, Sp, x, Sp, Mapsto, Sp, Int, Sp, integrand, Sp, V("dy")))))));
    }

    private static Formula ThresholdStatement()
    {
        var a = V("a");
        var t = V("T");
        var u = V("U");
        var f = V("f");
        var l = V("lambda");
        var negativeEigenvalue = Some("lambda", V("Real"), Seq(l, Sp, Lt, Sp, Num(0), Sp, Land, Sp,
            Some("f", V("L2RealLine"), Seq(Neg, Par(Seq(f, Sp, Eq, Sp, Num(0))), Sp, Land, Sp,
                Call("Apply", t, f), Sp, Eq, Sp, Call("smul", Call("ofReal", l), f)))));
        var uniqueness = All("U", OperatorType(),
            Seq(Call("RealizesIntegral", a, u), Sp, Implies, Sp, u, Sp, Eq, Sp, t));
        var x = V("x");
        var y = V("y");
        var integrand = Call("mul", Call("ofReal", Call("normalizedKernel", a, x, y)), Call("Apply", f, y));
        var wellDefined = All("f", V("L2RealLine"), All("x", V("Real"),
            Call("Integrable", Seq(LambdaLower, Sp, y, Sp, Mapsto, Sp, integrand), Call("volume", V("Real")))));
        return All("a", V("Real"), Seq(Num(0), Sp, Lt, Sp, a, Sp, Implies, Sp,
            Par(wellDefined), Sp, Land, Sp, Some("T", OperatorType(),
            Seq(Call("RealizesIntegral", a, t), Sp, Land, Sp, Call("IsCompactOperator", t), Sp, Land, Sp,
                Call("IsSelfAdjoint", t), Sp, Land, Sp, Par(uniqueness), Sp, Land, Sp,
                Par(Seq(Call("IsPositive", t), Sp, Leftrightarrow, Sp, a, Sp, Leq, Sp, Num(1))), Sp, Land, Sp,
                Par(Seq(Par(negativeEigenvalue), Sp, Leftrightarrow, Sp, Num(1), Sp, Lt, Sp, a))))));
    }
}
