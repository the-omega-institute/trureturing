using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.QiGuoExpDigamma;

internal sealed class RefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/QiGuoExpDigamma/Refutation.";
    private static readonly LibraryNoteRef QiGuo =
        LibraryNoteRef.Create("D5/L/Analysis/qiguo2009expdigamma");
    private static readonly LibraryNoteRef QiMortici =
        LibraryNoteRef.Create("D5/L/Analysis/qimortici2015expdigamma");

    private static readonly LibraryNoteRef Cryptids =
        LibraryNoteRef.Create("D5/L/Weil/cryptids2026rhpsi");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exponential digamma defect violates the signed derivative inequalities on the positive half-line.",
        H("Complete monotonicity of the exponential digamma defect"), Blocks(
            Describe.Lean(DescribeId.Create("qi-exp-digamma-q"), DeclarationHandle.Create(Prefix + "Q"),
                H("The exponential digamma defect"),
                StatementSource.FromAuthor(Disp(Defect())), AssessedProvenance.FromLiterature(QiGuo),
                Blocks(Paragraph(Text("Equation (6) defines Q(x) = exp(ψ(x + 1)) − x for x > −1. The real logarithmic derivative logDeriv Real.Gamma is ψ on positive arguments."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("qi-exp-digamma-claim"), DeclarationHandle.Create(Prefix + "claim"),
                H("Complete monotonicity on the positive half-line"),
                StatementSource.FromAuthor(Disp(Equal(F.Id("claim"), Claim()))),
                AssessedProvenance.FromLiterature(QiMortici),
                Blocks(Paragraph(Text("Qi–Mortici §1.1, p. 2: “By the way, as a conjecture posed in [15, Remark 3.6], the complete monotonicity of the function Q(x) on (0, ∞) still keeps open.” For this analytic Q, ContDiffOn at rank ω in the reused predicate is equivalent to the published smoothness condition at rank ∞ with the same sign inequalities. The predicate requires the inequality (−1)ᵏQ⁽ᵏ⁾(x) ≥ 0 for all positive real x and all natural k, including zero."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("qi-exp-digamma-result"), DeclarationHandle.Create(Prefix + "result"),
                H("A negative signed derivative at a positive point"),
                StatementSource.FromAuthor(Disp(new Formula.Not(Seq(Open, Claim(), Close)))),
                AssessedProvenance.FromRepo(QiMortici, QiGuo, Cryptids),
                Blocks(
                    Paragraph(Text("The frozen DigammaBinet Foundation supplies differentiableOn_digamma_rightHalfPlane, digamma_ofReal_eq_deriv_log_Gamma and ofReal_ne_neg_natCast_of_pos. On the open right half-plane the first gives analyticity by Mathlib's analyticOnNhd. For positive real s the second, with Mathlib's real logarithmic derivative identity, identifies the real digamma, and the third excludes all poles in the recurrence. These inputs reuse the Cryptids proof by Google LLC (Apache-2.0).")),
                    Paragraph(Text("For every x > −1 and every natural N, some natural k ≥ N has (−1)ᵏQ⁽ᵏ⁾(x) < 0. This order may depend on x and N. In particular the proof applies this fact at x = 1. For s = x + 1 > 0 the recurrence gives exp(ψ(s)) = exp(−1/s) exp(ψ(s + 1)). Its smooth extension through zero has all derivatives zero there and is positive for positive s. No derivative can be nonpositive throughout an interval (0, b), by repeated application of the mean value theorem from zero.")),
                    Paragraph(Text("For k ≥ 2 the affine correction has zero kth derivative. If all signed derivatives from a given order onward had nonnegative signs at x, Taylor expansion of a sufficiently high odd derivative on the complex disk centered at s = x + 1 of radius s would propagate those signs left to 0 < s′ < s. The odd derivative would then be nonpositive throughout that interval, contradicting the endpoint argument. The endpoint argument at order three also gives Q'''(x) > 0 at some point in every interval (−1, −1 + ε) with ε > 0.")),
                    Paragraph(Text("Qi–Guo Remark 5 asks for complete monotonicity on (−1, ∞): “It is conjectured that the function Q(x) defined in (6) is completely monotonic on (−1, ∞), that is, (−1)ᵏ[Q(x)]⁽ᵏ⁾ ≥ 0 on (−1, ∞) for k ≥ 0.” Restricting its sign inequalities to x > 0 includes the witness at x = 1."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("qi-mortici-exp-digamma"), ResolutionKind.Refuted))),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Weil/Mertens/Cryptids/DigammaBinet/Foundation"))
        ]));

    private static Formula Defect()
    {
        Formula x = F.Id("x");
        Formula digamma = new Formula.Apply(F.Id("logDeriv"),
            [Qualified("Real", "Gamma"), Add(x, Num(1))]);
        return Seq(Forall, Sp, x, Colon, Sp, F.Id("Real"), Comma, Sp,
            Equal(new Formula.Apply(F.Id("Q"), [x]),
                Subtract(new Formula.Apply(Qualified("Real", "exp"), [digamma]), x)));
    }

    private static Formula Claim() =>
        new Formula.Apply(Qualified("D5", "S3", "Analytic", "ExpRatioCM", "Defs", "CompletelyMonotoneOn"),
            [F.Id("Q")]);

    private static Formula Qualified(params string[] names) =>
        Seq(names.SelectMany((name, index) => index == 0
            ? new[] { Operatorname, Grp(F.Id(name)) }
            : new[] { Dot, Operatorname, Grp(F.Id(name)) }).ToArray());
}
