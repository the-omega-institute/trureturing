using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Hilbert;

internal sealed class DarsesProbabilisticNymanBeurlingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Observer/Hilbert/DarsesProbabilisticNymanBeurling.";

    private static Formula At(Formula symbol, Formula index) =>
        Seq(symbol, Underscore, Grp(index));

    private static Formula GramComparison()
    {
        var j = F.Id("j");
        var previous = Seq(j, Minus, D(1));
        var epsilon = At(Varepsilon, j);
        var a = At(F.Id("a"), j);
        var b = At(F.Id("b"), j);
        return Disp(Seq(
            Frac, Grp(At(F.Id("A"), j)), Grp(At(F.Id("A"), previous)), Le, a, Lt, b, Le,
            Frac, Grp(At(F.Id("B"), j)), Grp(At(F.Id("B"), previous)), Comma, Sp,
            D(0), Lt, epsilon, Lt, D(1), Comma, Sp,
            a, Eq, Open, D(1), Minus, epsilon, Close, b));
    }

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A one-point probability model meets Darses's strict Gram, product, and Mellin conditions.",
        H("Darses's probabilistic Nyman–Beurling model"),
        Blocks(
            Paragraph(Text(
                "Sébastien Darses, Study GRH via pNB (S'il vous plaît), arXiv:2612.18792v1, pp. 1–3, "
                + "asks for one model and one parameter sequence satisfying (3) and (4), with (6) and (7) unconditional.")),
            Paragraph(Text(
                "Use a single point of mass one and set X_(k,α)=1/k for k≥1 and α>0. "
                + "Lean uses index k−1 for the paper's index k. For n≥1 the maximum Θ_n equals 1, "
                + "so the event Θ_n≤1 has probability one. Evaluation at the point identifies the real product "
                + "L² space isometrically with real L²(0,∞). Thus the distances and Gram determinants use the "
                + "full half-line. Write e_k(t)={1/(kt)} and V_j=span(e_1,…,e_j). For β>0 take T_β=f_floor(β), "
                + "where the supported targets f_m converge to q=e_1−2e_2. At stage n≥1 take (α(n),β(n))=(1,n).")),
            Paragraph(Text(
                "Under this isometry, the expected integrated squared error in equation (2) is the "
                + "squared L² norm of the residual T_β−∑ c_k e_k, with k=1,…,n. As the coefficients "
                + "range over ℝⁿ, the sums fill V_n, which is closed because it is finite-dimensional. "
                + "The coefficient infimum is therefore d(T_β,V_n)².")),
            Theorem("gram-target-first", "A_eq_target_first", "The paper's target-first determinant",
                "For every f in real L²(0,∞) and every natural j, A_j(f), defined with f last, "
                + "equals the Gram determinant of (f,e_1,…,e_j). Simultaneously permuting rows and columns "
                + "preserves the determinant."),
            Theorem("gram-distance", "A_div_B", "The Gram quotient is the squared distance",
                "For every f in real L²(0,∞) and every natural j, A_j(f)/B_j=d(f,V_j)², "
                + "where B_j is the Gram determinant of (e_1,…,e_j). Orthogonal projection of f onto V_j "
                + "gives the determinant factorization. The dilation vectors are linearly independent, so B_j>0."),
            Theorem("condition-6", "condition6", "Strict Gram comparison (6)",
                "For every β>0 and every natural j≥1, let a_j=A_j(T_β)/A_(j−1)(T_β), "
                + "b_j=B_j/B_(j−1), and ε_j=1−d(T_β,V_j)²/d(T_β,V_(j−1))². "
                + "Both Gram determinants are positive at every index. The inequality "
                + "A_j(T_β)/A_(j−1)(T_β)≤a_j<b_j≤B_j/B_(j−1) holds, with 0<ε_j<1 "
                + "and a_j=(1−ε_j)b_j. Both outside bounds are attained. The strict inequalities "
                + "follow from the positive, strictly decreasing squared distances of every chosen target.",
                StatementSource.FromAuthor(GramComparison())),
            Theorem("condition-7", "condition7", "The weighted product has zero liminf (7)",
                "The liminf as n tends to infinity of ‖f_n‖² times the product of 1−ε_j "
                + "for j=2,…,n is zero. Every factor at stage n uses the same target f_n. "
                + "Writing δ_j(f)=d(f,V_j)², the expression telescopes to ‖f_n‖² δ_n(f_n)/δ_1(f_n). "
                + "The numerator tends to zero because q belongs to V_2 and f_n tends to q. "
                + "The denominator tends to δ_1(q)>0. This yields pNB because "
                + "δ_n(f_n) is bounded above by the weighted product. The arguments for (6) and (7) "
                + "are independent of zeta nonvanishing."),
            Theorem("time-integrability", "time_integrable", "The time integrals are defined",
                "For every β>0 and complex s with Re(s)>1/2, T_β(t)t^(s−1) is integrable on the positive "
                + "half-line and on [1,∞), and |T_β(t)|² is integrable on [1,∞). On (0,1) the Mellin "
                + "kernel is square-integrable in this range. Both tail integrands vanish almost everywhere. "
                + "Expectations of the resulting quantities are evaluations at the single point."),
            Theorem("condition-3", "condition3", "The tail condition (3)",
                "For every complex s, the maximum of the two tail quantities in Lean tends to zero "
                + "along (1,n). Both terms are zero at every stage because each target vanishes almost "
                + "everywhere on [1,∞). In the strip of Lemma 3.1 the defining integrals are integrable."),
            Theorem("condition-4", "condition4", "Positive Mellin liminf (4)",
                "For each complex s with 1/2<Re(s)<1, the liminf of the modulus of the event-restricted "
                + "full Mellin expectation is strictly positive. Restriction and complexification on "
                + "(0,1) give a continuous Mellin functional, so the expectation converges to "
                + "(2^(1−s)−1) ζ(s)/s. Since |2^(1−s)|=2^(1−Re(s))>1 and s is nonzero, this limit is "
                + "nonzero exactly when ζ(s) is nonzero. The frozen theorem riemannHypothesis "
                + "of type RiemannHypothesis in D5.S3.Zeros.GRH supplies ζ(s)≠0 in this strip."),
            Describe.Lean(
                DescribeId.Create("darses-conditions"),
                DeclarationHandle.Create(Prefix + "conditions"),
                H("The model laws and all four conditions"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The single-point measure is a probability measure. For every k≥1 and α>0, "
                        + "X_(k,α) is positive and integrable, and e_k is represented almost everywhere on "
                        + "the positive half-line by the fractional part of X_(k,α)/t at the sample point. "
                        + "For every n≥1 and α>0, Θ_n is the maximum of the first n variables.")),
                    Paragraph(Text(
                        "For every f in real L²(0,∞) and j≥0, A_j(f) agrees with the target-first "
                        + "Gram determinant and A_j(f)/B_j=d(f,V_j)². The determinants B_j and A_j(T_β) "
                        + "are positive for every j≥0 and β>0. For every β>0 and Re(s)>1/2, "
                        + "T_β(t)t^(s−1) is integrable on (0,∞) and [1,∞), and |T_β(t)|² is integrable "
                        + "on [1,∞).")),
                    Paragraph(Text(
                        "The same model satisfies (6) for every β>0 and j≥1, (7) along (1,n), and both "
                        + "(3) and (4) along (1,n) for every fixed s with 1/2<Re(s)<1. Lemma 3.1 applied "
                        + "to this model recovers the strip nonvanishing used to establish (4)."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("darses-probabilistic-nyman-beurling"),
                    ResolutionKind.Proved))),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Observer/Hilbert/DarsesSupportedTargets")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Zeros/GRH"))
        ]));

    private static DocumentBlock.Describe Theorem(string id, string name, string title, string statement,
        StatementSource? formula = null) =>
        Describe.Lean(DescribeId.Create("darses-" + id), DeclarationHandle.Create(Prefix + name),
            H(title), formula ?? StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), DescribeRole.Theorem);
}
