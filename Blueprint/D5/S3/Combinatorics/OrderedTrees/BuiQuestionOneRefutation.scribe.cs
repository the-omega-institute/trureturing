using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.OrderedTrees;

internal sealed class BuiQuestionOneRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/OrderedTrees/BuiQuestionOneRefutation.";
    private static readonly LibraryNoteRef Bui = LibraryNoteRef.Create("D5/L/LinearAlgebra/bui2024growthbilinearii");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A nonnegative two-dimensional bilinear product with positive seed has an attained "
            + "maximum over all bracketings and exponential growth rate one. Its dyadic maxima "
            + "rule out every eventual two-sided power order.",
        H("Exact power order for bilinear tree growth"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("bui-question-one-claim"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("Bui's Question 1"),
                StatementSource.FromAuthor(Question(refuted: false)),
                AssessedProvenance.FromLiterature(Bui),
                Blocks(
                    Paragraph(Text(
                        "For a positive dimension d, index coordinates by I(d), the integers "
                        + "from zero through d − 1. The seed s has strictly positive entries. "
                        + "Each entry of the coefficient tensor C is nonnegative. For input vectors "
                        + "x and y, output coordinate k is the sum of C(k,i,j) x(i) y(j) over "
                        + "i and j in I(d).")),
                    Paragraph(Text(
                        "A full ordered binary tree places s at each leaf and applies the product "
                        + "in left-to-right order at every internal node. Let A(C,s,n) be the set "
                        + "of all coordinates of all root values on n leaves. The predicate M(C,s,g) "
                        + "says that for every positive n, g(n) belongs to A(C,s,n) and bounds "
                        + "every element of that set from above. The limit fixes the rate λ. "
                        + "Question 1 asks for positive constants a and b and a single real exponent "
                        + "r, independent of n, that satisfy both inequalities."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("bui-question-one-result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("Dyadic maxima refute the power comparison"),
                StatementSource.FromAuthor(Question(refuted: true)),
                AssessedProvenance.FromRepo(Bui),
                Blocks(
                    Paragraph(Text(
                        "Use seed (1,1) and multiply (x,y) by (u,v) to obtain "
                        + "(xu, xu + (yu + xv)/2). The output tensors have C(0,0,0) and "
                        + "C(1,0,0) equal to one, C(1,0,1) and C(1,1,0) equal to one half, "
                        + "and all other coefficients zero.")),
                    Paragraph(Text(
                        "Every first coordinate remains one. Each second coordinate is at least one "
                        + "and an internal node adds one to the mean of its child scores. There is "
                        + "a bracketing on every positive number of leaves, and each of these "
                        + "bracketings has height bounded by its leaf count. The finite collection "
                        + "of eligible trees therefore attains the maximum, with the second "
                        + "coordinate attaining the coordinate maximum on every tree.")),
                    Paragraph(Text(
                        "For subtrees with p and q leaves, the inequality 4pq ≤ (p+q)² "
                        + "shows that the logarithmic upper bounds on the two child scores "
                        + "give the upper bound 1 + log₂(p+q) at the parent. The complete tree "
                        + "of height k has 2^k leaves and score k + 1, attaining the bound. "
                        + "The weaker bounds 1 ≤ g(n) ≤ n squeeze the nth roots to one.")),
                    Paragraph(Text(
                        "An exponent r ≤ 0 would bound the dyadic maxima uniformly. For r > 0 "
                        + "the logarithm is little-o of x^r, so along n = 2^k the ratio "
                        + "(k+1)/n^r tends to zero. Thus the positive lower constant fails "
                        + "for every positive r, even if both estimates are only required eventually."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("bui-2024-bilinear-growth-question-1"),
                    ResolutionKind.Refuted)))));

    private static Formula Question(bool refuted)
    {
        Formula d = F.Id("d"), c = F.Id("C"), s = F.Id("s"), k = F.Id("k");
        Formula i = F.Id("i"), j = F.Id("j"), g = F.Id("g"), n = F.Id("n");
        Formula r = F.Id("r"), a = F.Id("a"), b = F.Id("b");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var reals = Seq(Mathbb, Grp(F.Id("R")));
        var dimension = Power(reals, d);
        var indices = Call(F.Id("I"), d);
        var gn = Call(g, n);
        var scale = Seq(Power(n, r), Power(LambdaLower, n));
        var limit = Equal(
            Seq(new Formula.Subscript(Lim, Seq(n, To, Sp, Infty)),
                Power(gn, new Formula.Fraction(D(1), n))),
            LambdaLower);
        var hypotheses = Seq(
            Open, Forall, Sp, k, InMacro, Sp, indices, Comma, Sp,
            D(0), Lt, Call(s, k), Close, Land, Sp,
            Open, Forall, Sp, k, Comma, i, Comma, j, InMacro, Sp, indices, Comma, Sp,
            D(0), Le, Sp, Call(c, k, i, j), Close);
        var endpoints = Seq(a, scale, Le, Sp, gn, Le, Sp, b, scale);
        var proposition = new Formula.Aligned([
            Seq(Amp, Forall, Sp, d, InMacro, Sp, naturals, Comma, Sp,
                c, InMacro, Sp, Power(reals, Seq(d, Times, Sp, d, Times, Sp, d)), Comma, Sp,
                s, InMacro, Sp, dimension, Comma),
            Seq(Amp, Open, d, Gt, D(0), Land, Sp, hypotheses, Close, Longrightarrow, Sp,
                Exists, Sp, g, Colon, naturals, To, Sp, reals, Comma, Sp,
                LambdaLower, InMacro, Sp, reals, Comma),
            Seq(Amp, Quad, Sp, Call(F.Id("M"), c, s, g), Land, Sp, limit, Land, Sp,
                Open, Exists, Sp, r, Comma, a, Comma, b, InMacro, Sp, reals, Comma),
            Seq(Amp, Quad, Quad, D(0), Lt, a, Land, Sp, D(0), Lt, b, Land, Sp,
                Open, Forall, Sp, n, InMacro, Sp, naturals, Comma, Sp,
                n, Gt, D(0), Longrightarrow, Sp, endpoints, Close, Close),
        ]);
        return Disp(refuted ? Seq(Neg, Sp, Left, OpenBracket, proposition, Right, CloseBracket) : proposition);
    }

    private static Formula Call(Formula name, params Formula[] args) =>
        new Formula.Apply(name, [.. args]);

    private static Formula Power(Formula value, Formula exponent) => new Formula.Power(value, exponent);
}
