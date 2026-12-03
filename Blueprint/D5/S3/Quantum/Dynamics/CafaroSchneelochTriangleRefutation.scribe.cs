using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics;

internal sealed class CafaroSchneelochTriangleRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/CafaroSchneelochTriangleRefutation.";
    private const string Slug = "cafaro-schneeloch-2026-volume-complexity-triangle";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ContinuousObservables/cafaroschneeloch2026qubitcomplexity");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A single C¹ qubit evolution violates the Cafaro–Schneeloch volume-complexity triangle inequality.",
        H("Volume complexity on three successive rays"),
        Blocks(
            Node("claim", "Triangle inequality on a regular chart", ClaimFormula(),
                "For every normalized C¹ state on the real time line and one continuous Hamiltonian, the chart evolution requires Hermiticity, the Schrödinger equation with ℏ=1, the equation (3) readouts θ=2 arctan(|ψ₁|/|ψ₀|) and φ=arg ψ₁−arg ψ₀, and 0<θ<π, 0≤φ<2π, all at every time. Each pair of endpoint rays is distinct up to unit complex phase. Each closed segment requires both angle images to have more than one point and its normalizer to be positive. The area uses the integral of √(sin²θ/16). The access rectangle uses the two coordinates at the segment start and at the current time. Its time integral is divided by the segment duration. The normalizer uses separate attained angle extrema. Complexity is the difference between the normalizer and the mean area divided by the normalizer. These are equations (1), (3), (6)–(9) and (11)–(13).",
                DescribeRole.Definition, literary: true),
            Node("exactFigures", "Exact mean area, normalizer and complexity", FiguresFormula(),
                "The equality is over all three segment indices. For [0,1], [1,2] and [0,2], the ordered triples of mean area, normalizer and complexity are (59/280, 1/4, 11/70), (59/1120, 1/16, 11/70), (33/224, 1/4, 23/56). The volume integration reduces to the integral of (q(t)−q(a))²/4 on each segment with start a.",
                DescribeRole.Theorem),
            Node("counterexample", "The fixed Hamiltonian trajectory", WitnessFormula(),
                "Let S be 3u²−2u³ after clamping u to [0,1], q(t)=S(4t)−S(4(t−1))/2, θ(t)=arccos(1/2−q(t)) and φ(t)=q(t). The matrix U has rows (cos(θ/2),−sin(θ/2)) and (exp(iφ)sin(θ/2),exp(iφ)cos(θ/2)). It is C¹ and unitary on both sides at every time. The state ψ is its first column and H=iU′Uᴴ gives chart evolution on the whole real line. The three distinct rays are evaluated at 0, 1 and 2. The polar images are [π/3,2π/3], [π/2,2π/3] and [π/3,2π/3]. The azimuthal images are [0,1], [1/2,1] and [0,1]. Every lower endpoint is strictly below the corresponding upper endpoint. The positive normalizers and exact complexities follow from the area computations. The reverse gap is 27/280.",
                DescribeRole.Theorem),
            Node("result", "Refutation of the universal inequality", new Formula.Not(Named("claim")),
                "The fixed evolution and the ordered times 0, 1 and 2 satisfy every premise of the claim. Its full-segment complexity exceeds the two subsegment complexities added together. The reference is §V.2.2 after equation (115). The sufficient-conditions question remains.",
                DescribeRole.Theorem, resolution: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create(Slug), ResolutionKind.Refuted)))));

    private static DocumentBlock Node(string name, string title, Formula formula, string prose,
        DescribeRole role, bool literary = false, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("cafaro-schneeloch-" + name.ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(Disp(formula)),
            literary ? AssessedProvenance.FromLiterature(Source) : AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role, resolution);

    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Apply(string name, params Formula[] args) => new Formula.Apply(Named(name), [.. args]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula RealType => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Impliesq(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Lt(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Plusq(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Minusq(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Fractionq(Formula a, Formula b) => new Formula.Fraction(a, b);

    private static Formula ClaimFormula()
    {
        var p = F.Id("p");
        var h = F.Id("h");
        var t = F.Id("theta");
        var f = F.Id("phi");
        var a = F.Id("a");
        var b = F.Id("b");
        var c = F.Id("c");
        Formula Ray(Formula x, Formula y) => Apply("DistinctRays", Apply("at", p, x), Apply("at", p, y));
        Formula Adm(Formula x, Formula y) => Apply("SegmentAdmissible", t, f, x, y);
        Formula C(Formula x, Formula y) => Apply("volumeComplexity", t, f, x, y);
        var conclusion = Le(C(a, c), Plusq(C(a, b), C(b, c)));
        var premises = new[] { Lt(a, b), Lt(b, c), Ray(a, b), Ray(b, c), Ray(a, c),
            Adm(a, b), Adm(b, c), Adm(a, c) };
        foreach (var premise in premises.Reverse()) conclusion = Impliesq(premise, conclusion);
        return All("p", Named("QubitStatePath"), All("h", Named("QubitMatrixPath"),
            All("theta", Named("RealPath"), All("phi", Named("RealPath"),
                Impliesq(Apply("ChartEvolution", p, h, t, f),
                    All("a", RealType, All("b", RealType, All("c", RealType, conclusion))))))));
    }

    private static Formula FiguresFormula()
    {
        var i = F.Id("i");
        return All("i", Apply("Fin", D(3)), Equal(Apply("segmentFigures", i), Apply("expectedFigures", i)));
    }

    private static Formula WitnessFormula()
    {
        var theta = Named("theta");
        var phi = Named("phi");
        var psi = Named("psi");
        var u = F.Id("U");
        var t = F.Id("t");
        var zero = D(0);
        var one = D(1);
        var two = D(2);
        Formula Ray(Formula a, Formula b) => Apply("DistinctRays", Apply("at", psi, a), Apply("at", psi, b));
        Formula Adm(Formula a, Formula b) => Apply("SegmentAdmissible", theta, phi, a, b);
        Formula C(Formula a, Formula b) => Apply("volumeComplexity", theta, phi, a, b);
        var sum = Plusq(C(zero, one), C(one, two));
        var piThird = Fractionq(Named("pi"), D(3));
        var piHalf = Fractionq(Named("pi"), two);
        var twoPiThird = Fractionq(Seq(two, Sp, Named("pi")), D(3));
        Formula Range(Formula f, Formula a, Formula b, Formula lo, Formula hi) =>
            Equal(Apply("image", f, Apply("Icc", a, b)), Apply("Icc", lo, hi));
        var clauses = new[] {
            Apply("ContDiffOne", u), All("t", RealType, Apply("TwoSidedUnitary", Apply("at", u, t))),
            Apply("ChartEvolution", psi, F.Id("H"), theta, phi),
            All("t", RealType, Equal(Apply("at", psi, t),
                Apply("BlochRepresentative", Apply("at", theta, t), Apply("at", phi, t)))),
            Ray(zero, one), Ray(one, two), Ray(zero, two),
            Adm(zero, one), Adm(one, two), Adm(zero, two),
            Range(theta, zero, one, piThird, twoPiThird),
            Range(theta, one, two, piHalf, twoPiThird),
            Range(theta, zero, two, piThird, twoPiThird),
            Range(phi, zero, one, zero, one),
            Range(phi, one, two, Fractionq(one, two), one),
            Range(phi, zero, two, zero, one),
            Equal(C(zero, one), Fractionq(D(1, 1), D(7, 0))),
            Equal(C(one, two), Fractionq(D(1, 1), D(7, 0))),
            Equal(C(zero, two), Fractionq(D(2, 3), D(5, 6))),
            Equal(Minusq(C(zero, two), Seq(Open, sum, Close)), Fractionq(D(2, 7), D(2, 8, 0))),
            new Formula.Not(Seq(Open, Le(C(zero, two), sum), Close))
        };
        var result = clauses[^1];
        for (var i = clauses.Length - 2; i >= 0; --i)
            result = And(clauses[i], result);
        return result;
    }
}
