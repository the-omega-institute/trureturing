using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.BanachGeometry;

internal sealed class FiniteCircularConstantDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/BanachGeometry/FiniteCircularConstant.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/lizhaoli2026circularjordan");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A quotient–remainder formula gives the exact finite circular von Neumann–Jordan constant, with an explicit attaining pair.",
        H("Finite circular von Neumann–Jordan constants on complex sup-norm spaces"),
        Blocks(
            Paragraph(Text("Li, Zhao and Li ask for the finite upper constant when the complex sup-norm dimension is less than the phase count in arXiv:2611.29266v1, §11(4). The formula below holds for m ≥ 2 and n ≥ 1. The norm on ℂⁿ is the maximum coordinate modulus, and ωₘ = exp(2πi/m).")),
            Entry("finite-phase-quotient", "quotient", "Finite phase quotient", Quotient(),
                "Equation (3.1) averages the squared norms over every phase k from 0 through m − 1. Its denominator is the sum of the two squared input norms. The constant is the supremum of the quotient over pairs other than (0,0).",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Entry("attaining-norms", "extremal_norms", "Unit norms of the attaining pair",
                Seq(Norm(F.Id("x")), Eq, D(1), Sp, Land, Sp, Norm(F.Id("y")), Eq, D(1)),
                "Use the natural quotient q and remainder r of m divided by n. For j = 0,…,n−1, put aⱼ = jq + min(j,r), and let sⱼ = q + 1 for j < r and sⱼ = q otherwise. Set xⱼ = 1 and yⱼ = exp(−i(2aⱼ + sⱼ − 1)π/m). Every coordinate of both vectors has modulus one, and n ≥ 1.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)),
            Entry("attained-quotient", "extremal_quotient", "Quotient of the explicit pair",
                Seq(Q(), Eq, D(1), Plus,
                    new Formula.Fraction(Seq(Open, F.Id("n"), Minus, F.Id("r"), Close,
                        F.Id("g"), Open, F.Id("q"), Close, Plus, F.Id("r"), F.Id("g"),
                        Open, F.Id("q"), Plus, D(1), Close), F.Id("m"))),
                "For m ≥ 2 and n ≥ 1, the phase blocks with starts aⱼ and sizes sⱼ cover all phases. For g(s) = sin(sπ/m)/sin(π/m), the contribution of coordinate j on its own block is 2sⱼ + 2g(sⱼ). The sup norm is at least that coordinate modulus at each phase, so the sum reaches the universal upper bound.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)),
            Entry("exact-finite-constant", "circularConstant_eq", "Exact constant for m ≥ 2 and n ≥ 1", Exact(),
                "Let q and r be the natural quotient and remainder of m divided by n. For each input pair, assign every phase to a coordinate attaining its sup norm. The root sum on each part is bounded by the sine profile of its size. The discrete balancing inequality bounds the sum of these profiles, and 2‖x‖∞‖y‖∞ ≤ ‖x‖∞² + ‖y‖∞² gives the quotient bound. The explicit unit pair attains it, so the value is the supremum. Specializing to n < m answers §11(4). At n = 1 the formula gives 1. At n = m, q = 1 and r = 0. At n > m, q = 0 and r = m. In both cases n ≥ m the numerator of the fraction is m sin(π/m), so the value agrees with the known constant 2.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("li-zhao-li-2026-finite-circular-constant"),
                    ResolutionKind.Proved))),
        []));

    private static DocumentBlock Entry(string id, string name, string title, Formula formula, string prose,
        DescribeRole role, AssessedProvenance provenance, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), provenance, Blocks(Paragraph(Text(prose))), role, resolution);

    private static Formula Q() => Seq(new Formula.Subscript(F.Id("Q"), F.Id("m")),
        Open, F.Id("x"), Comma, F.Id("y"), Close);
    private static Formula Norm(Formula value) => new Formula.Subscript(new Formula.Norm(value), Infty);
    private static Formula Square(Formula value) => new Formula.Power(value, D(2));
    private static Formula Quotient() => Seq(Q(), Eq, new Formula.Fraction(
        Seq(new Formula.Fraction(D(1), F.Id("m")),
            new Formula.Subscript(Sum, Seq(F.Id("k"), Eq, D(0))), Caret, Grp(F.Id("m"), Minus, D(1)), Sp,
            Square(Norm(Seq(F.Id("x"), Plus, new Formula.Power(
                new Formula.Subscript(Omega, F.Id("m")), F.Id("k")), F.Id("y"))))),
        Seq(Square(Norm(F.Id("x"))), Plus, Square(Norm(F.Id("y"))))));

    private static Formula Sine(Formula multiplier) => Seq(Sin, Open,
        new Formula.Fraction(multiplier, F.Id("m")), Close);
    private static Formula Exact() => Seq(
        new Formula.Power(new Formula.Subscript(F.Id("C"), F.Id("NJ")), Seq(OpenBracket, F.Id("m"), CloseBracket)),
        Open, new Formula.Power(new Formula.Subscript(Ell, Infty), F.Id("n")), Close, Eq, D(1), Plus,
        new Formula.Fraction(
            Seq(Open, F.Id("n"), Minus, F.Id("r"), Close, Sine(Seq(F.Id("q"), Pi)),
                Plus, F.Id("r"), Sine(Seq(Open, F.Id("q"), Plus, D(1), Close, Pi))),
            Seq(F.Id("m"), Sine(Pi))));
}
