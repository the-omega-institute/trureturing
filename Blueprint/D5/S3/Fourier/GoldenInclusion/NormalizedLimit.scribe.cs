using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Fourier.GoldenInclusion;

internal sealed class NormalizedLimitDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Fourier/GoldenInclusion/NormalizedLimit";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Asymptotics/przybylski2026golden");
    private static Formula Reals => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Index => F.Id("j");
    private static Formula Scale => F.Id("c");
    private static Formula Minimizer => new Formula.Subscript(F.Id("s"), D(0));
    private static Formula FirstScale => new Formula.Fraction(D(5), D(4));
    private static Formula SecondScale => new Formula.Fraction(D(3), D(2));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two Fibonacci-scale subsequences have distinct limits for the normalized real inclusion length of the golden cosine sum.",
        H("Nonconvergence of the normalized golden cosine inclusion length"),
        Blocks(
            Paragraph(Text("Przybylski’s arXiv:2611.00973v3, §8.8 Question 3, asks whether the right-hand limit of the tolerance times the inclusion length exists at scale u = 1. Here φ = (1 + √5)/2, and the inclusion length is the infimum of positive lengths for which every closed real interval contains a real shift whose uniform translation error over all real evaluation times is at most the tolerance. The directional seminorm D is cosineDirectionalNorm from the concrete cosine local model. https://arxiv.org/html/2611.00973v3#Thmquestion3")),
            Describe.Lean(
                DescribeId.Create("fibonacci-tolerance"), DeclarationHandle.Create(Module + ".fibonacciTolerance"),
                H("Fibonacci-scale tolerance"), StatementSource.FromAuthor(Disp(ToleranceDefinition())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For arbitrary real κ and c and natural j, write ε(κ,c,j) for fibonacciTolerance κ c j. Its value is (κc/2) times the jth power of the inverse golden ratio. Positivity follows when κ and c are positive."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("distinct-subsequence-limits"), DeclarationHandle.Create(Module + ".cosine_normalized_distinct_subsequence_limits"),
                H("Distinct normalized limits at two scales"), StatementSource.FromAuthor(Disp(DistinctLimits())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("There exist real s₀ and κ such that κ equals D(s₀,φs₀+1), κ is positive, and κ is at most D(s,φs+1) for every real s. With this same attained minimum, both tolerance sequences for c = 5/4 and c = 3/2 tend to zero through strictly positive values as the natural index tends to infinity. The normalized inclusion lengths along them tend to κ(5/4)φ²/(2√5) and κ(3/2)φ²/(2√5), respectively, and the first constant is strictly smaller than the second.")),
                    Paragraph(Text("The concrete cosine transverse window theorem supplies the common minimum and positive constants A and B. For any fixed 1 < c < φ, the inner and outer full widths are cφ⁻ʲ minus and plus 2Bε(κ,c,j)². Eventually both lie strictly between φ⁻ʲ and φ^(1−j). The golden window gap theorem then gives integer return gap F(j+2) for each window. Every inner return has a real almost period within Aε, and every real almost period is within Aε of an outer return. Moving each point by this distance changes a covering-length bound by at most 2Aε. The inclusion length differs from F(j+2) by at most 2Aε eventually. Binet’s formula gives φ⁻ʲF(j+2) tending to φ²/√5, while the normalized comparison error is at most 2Aε² and tends to zero. Both 5/4 and 3/2 are strictly inside the required window."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("normalized-no-limit"), DeclarationHandle.Create(Module + ".cosine_normalized_no_limit"),
                H("The positive right-hand limit does not exist"), StatementSource.FromAuthor(Disp(NoLimit())),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Suppose the normalized inclusion length had a real limit l as the tolerance tends to zero from above. Composing that convergence with each of the two positive tolerance sequences would give l as the limit of both normalized sequences. Uniqueness of real limits contradicts their strict ordering. This gives a negative answer to Question 3 for the scale-one cosine sum with the stated real closed-interval inclusion length."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("przybylski-2026-golden-inclusion-length"), ResolutionKind.Refuted)))));

    private static Formula ToleranceDefinition() => Seq(
        Forall, Sp, Binder(Kappa, Reals), Sp, Binder(Scale, Reals), Sp,
        Binder(Index, Naturals), Comma, Sp, Tolerance(Scale), Eq,
        new Formula.Fraction(Seq(Kappa, Sp, Scale), D(2)),
        new Formula.Power(Paren(new Formula.Power(Varphi, Seq(Minus, D(1)))), Index));

    private static Formula DistinctLimits() => new Formula.Aligned([
        Seq(Exists, Sp, Binder(Minimizer, Reals), Sp, Binder(Kappa, Reals), Comma),
        Seq(Kappa, Eq, DirectionalNorm(Minimizer), Sp, Land, Sp, D(0), Lt, Kappa, Sp, Land),
        Seq(Paren(Seq(Forall, Sp, Binder(F.Id("s"), Reals), Comma, Sp, Kappa, Le, Sp,
            DirectionalNorm(F.Id("s")))), Sp, Land),
        Seq(PositiveToleranceLimit(FirstScale), Sp, Land, Sp, PositiveToleranceLimit(SecondScale), Sp, Land),
        Seq(NormalizedLimit(FirstScale), Sp, Land),
        Seq(NormalizedLimit(SecondScale), Sp, Land),
        Seq(LimitConstant(FirstScale), Lt, LimitConstant(SecondScale))
    ]);

    private static Formula NoLimit() => Seq(Neg, Sp, Exists, Sp, Binder(F.Id("l"), Reals), Comma, Sp,
        new Formula.Subscript(Lim, Seq(Varepsilon, To, Sp, new Formula.Power(D(0), Plus))), Sp,
        Varepsilon, Sp, Call("L", Varepsilon), Eq, F.Id("l"));

    private static Formula PositiveToleranceLimit(Formula scale) => Seq(
        Tolerance(scale), new Formula.Subscript(To, Seq(Index, To, Infty)), new Formula.Power(D(0), Plus));

    private static Formula NormalizedLimit(Formula scale) => Seq(
        new Formula.Subscript(Lim, Seq(Index, To, Infty)), Sp,
        Tolerance(scale), Call("L", Tolerance(scale)), Eq, LimitConstant(scale));

    private static Formula LimitConstant(Formula scale) => new Formula.Fraction(
        Seq(Kappa, Sp, scale, new Formula.Power(Varphi, D(2))), Seq(D(2), Sqrt, Grp(D(5))));

    private static Formula DirectionalNorm(Formula s) => Call("D", s, Seq(Varphi, Sp, s, Plus, D(1)));
    private static Formula Tolerance(Formula scale) => new Formula.Apply(Varepsilon, [Kappa, scale, Index]);
    private static Formula Binder(Formula variable, Formula type) => Paren(Seq(variable, Colon, Sp, type));
    private static Formula Paren(Formula body) => Seq(Open, body, Close);
    private static Formula Call(string name, params Formula[] args) => new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
}
