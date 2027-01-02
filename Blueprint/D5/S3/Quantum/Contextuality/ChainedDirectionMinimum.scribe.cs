using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Contextuality;

internal sealed class ChainedDirectionMinimumDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Contextuality/ChainedDirectionMinimum.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Over a finite set of directions closed under the quarter turn, the least chained sum of 2n directions "
        + "is the least sum of squared sines of the gaps left in a quarter turn by min(2n, N) of its N points.",
        H("Minimal Chained Sum over a Finite Direction Set"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("chained-squared-sine"),
                DeclarationHandle.Create(Module + "sinSq"),
                H("Squared sine modulo a half turn"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, t, Sp, InMacro, Sp, Mathbb, Grp(F.Id("R")), Comma, Sp,
                    Call("sinSq", Class(t)), Eq, SquaredSine(t)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A direction is an angle modulo π, and [t] is the class of the real number t. The square of the "
                    + "sine has period π, so it is a function of the direction."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("chained-chain"),
                DeclarationHandle.Create(Module + "IsChain"),
                H("Chains of directions"),
                StatementSource.FromAuthor(Disp(Seq(
                    Call("IsChain", d, n, x), Sp, Leftrightarrow, Sp,
                    Open, Forall, Sp, i, Sp, Lt, Sp, TwoN(), Comma, Sp, At(x, i), Sp, InMacro, Sp, d, Close, Sp,
                    Land, Sp, At(x, TwoN()), Eq, At(x, D(0)), Plus, Class(Quarter())))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A chain consists of 2n directions of D, repetitions allowed. The entry after the last one is the "
                    + "first direction turned by π/2. Entries with larger index play no role."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("chained-sum"),
                DeclarationHandle.Create(Module + "chainedSum"),
                H("Chained sum"),
                StatementSource.FromAuthor(Disp(Seq(
                    Call("chainedSum", n, x), Eq, Sum, Underscore, Grp(i, Eq, D(0)), Caret,
                    Grp(TwoN(), Minus, D(1)), Call("sinSq", Seq(At(x, Seq(i, Plus, D(1))), Minus, At(x, i)))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For a chain the last term is the squared cosine of the angle between the last and the first "
                        + "direction. So this is the chained Bell quantity of n settings on each side: 2n − 1 "
                        + "neighbouring pairs and one closing pair, with x standing for the polarizer angle or for half "
                        + "the Bloch angle of a direction in a plane. If the correlation of two settings is the cosine "
                        + "of their Bloch angle, the chained correlation sum equals 2n minus twice this number.")),
                    Paragraph(Text(
                        "The chained inequality goes back to P. M. Pearle (1970) and to S. L. Braunstein and C. M. Caves "
                        + "(1990); these two papers were not re-read. Over all quantum observables the correlation sum is "
                        + "at most 2n·cos(π/(2n)) (S. Wehner, Phys. Rev. A 73 (2006) 022110). Wehner's abstract states the "
                        + "correlation inequality and its bound; writing it with squared sines of half angles is done "
                        + "here, and the bound then becomes the lower bound 2n·sin²(π/(4n)). The theorem below gives the "
                        + "optimum when the directions must come from a given finite set."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("chained-quarter-points"),
                DeclarationHandle.Create(Module + "quarterPoints"),
                H("Points in a quarter turn"),
                StatementSource.FromAuthor(Disp(Seq(
                    p, Sp, InMacro, Sp, Points(), Sp, Leftrightarrow, Sp,
                    D(0), Sp, Le, Sp, p, Sp, Lt, Sp, Quarter(), Sp, Land, Sp, Class(p), Sp, InMacro, Sp, d))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "When D is closed under the quarter turn, every class of D modulo π/2 has exactly one "
                    + "representative here, so the number N of these points is the number of classes, and D has 2N "
                    + "elements."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("chained-point"),
                DeclarationHandle.Create(Module + "point"),
                H("Points in increasing order"),
                StatementSource.FromAuthor(Disp(Seq(
                    T, Eq, OpenBrace, Call("point", T, i), Sp, Mid, Sp, i, Sp, Lt, Sp, Size(T), CloseBrace, Sp,
                    Land, Sp, Open, Forall, Sp, i, Comma, Sp, j, Comma, Sp, i, Sp, Lt, Sp, j, Sp, Lt, Sp, Size(T), Sp,
                    Rightarrow, Sp, Call("point", T, i), Sp, Lt, Sp, Call("point", T, j), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The points of a finite set T of real numbers are numbered from zero in increasing order. "
                    + "Indices beyond the last point give the value 0 and are never used."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("chained-gap-sum"),
                DeclarationHandle.Create(Module + "gapSum"),
                H("Gap sum"),
                StatementSource.FromAuthor(Disp(Seq(
                    Call("gapSum", T), Eq, Sum, Underscore, Grp(i, Eq, D(0)), Caret,
                    Grp(Size(T), Minus, D(1)), SquaredSine(Seq(s, Underscore, Grp(i, Plus, D(1)), Minus,
                        s, Underscore, Grp(i))), Comma, Quad, Sp,
                    s, Underscore, Grp(i), Eq, Call("point", T, i), Sp, Open, i, Sp, Lt, Sp, Size(T), Close,
                    Comma, Quad, Sp,
                    s, Underscore, Grp(Size(T)), Eq, Call("point", T, D(0)), Plus, Quarter()))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The last gap runs from the last point to the first point advanced by π/2, so the gaps of a "
                    + "nonempty set add up to π/2. A single point has the one gap π/2 and gap sum 1."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("chained-gap-sums"),
                DeclarationHandle.Create(Module + "gapSums"),
                H("Gap sums of subsets of a given size"),
                StatementSource.FromAuthor(Disp(Seq(
                    Call("gapSums", d, k), Eq, OpenBrace, Call("gapSum", T), Sp, Mid, Sp,
                    T, Sp, Subseteq, Sp, Points(), Sp, Land, Sp, Size(T), Eq, k, CloseBrace))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "These are the values reached by choosing k of the N points in a quarter turn."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("chained-least-gap-sum"),
                DeclarationHandle.Create(Module + "leastGapSum"),
                H("Least gap sum"),
                StatementSource.FromAuthor(Disp(Seq(
                    Call("leastGapSum", d, k), Eq, Call("inf", Call("gapSums", d, k))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For k at most N the infimum is a minimum; this is the first clause of the theorem."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("minimal-chained-sum"),
                DeclarationHandle.Create(Module + "minimal_chained_sum"),
                H("Minimal chained sum"),
                StatementSource.FromAuthor(Main()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Here N is the number of points of D in a quarter turn. The minimum for n settings on each side "
                        + "is the least gap sum of min(2n, N) points. It drops strictly with each available point from "
                        + "the third one on, and it reaches the gap sum of all N points exactly when 2n ≥ N. One or two "
                        + "points always give gap sum 1, which is why the strict decrease starts at two.")),
                    Paragraph(Text(
                        "Two nonnegative angles x and y with x + y ≤ π/2 satisfy sin²(x+y) − sin²x − sin²y = "
                        + "2·sin x·sin y·cos(x+y) ≥ 0, so splitting a step never raises the cost.")),
                    Paragraph(Text(
                        "Lower bound: let T be the set of points of a quarter turn visited by the chain, up to quarter "
                        + "turns. Repeat T with period π/2 along the real line and let F increase by sin² of the gap "
                        + "from each point to the next. By the inequality above, a step of length at most π/2 from u to "
                        + "v costs at least |F(v) − F(u)|. Choose for every step of the chain a representative of "
                        + "length at most π/2. The lifted chain ends an odd number of quarter turns away from its "
                        + "start, so F changes by at least the gap sum of T along it, whatever backtracking or "
                        + "winding occurs. Since T has at most min(2n, N) points, the bound follows once it is known "
                        + "that more points give a smaller gap sum.")),
                    Paragraph(Text(
                        "That comparison uses the same function F: the points of a subset form a walk through the "
                        + "larger set. If the subset has at least two points, all its gaps are shorter than π/2, and "
                        + "a gap that contains a new point makes the inequality strict.")),
                    Paragraph(Text(
                        "Attainment: visit the points of an optimal T in increasing order, stop at the first point "
                        + "advanced by π/2, and stay there for the remaining steps. Closure under the quarter turn is "
                        + "needed here. The directions 0 and ±arctan 2 are not closed under it. A hand computation shows "
                        + "that every chain in them has sum at least 1, while the set closed up under the quarter turn has "
                        + "gap sum 19/25.")),
                    Paragraph(Text(
                        "No source for the formula over a finite direction set was found in a web search; no priority "
                        + "is claimed. The theorem concerns directions in one plane."))),
                DescribeRole.Theorem))));

    private static readonly Formula t = F.Id("t");
    private static readonly Formula x = F.Id("x");
    private static readonly Formula n = F.Id("n");
    private static readonly Formula k = F.Id("k");
    private static readonly Formula l = F.Id("l");
    private static readonly Formula i = F.Id("i");
    private static readonly Formula j = F.Id("j");
    private static readonly Formula d = F.Id("D");
    private static readonly Formula p = F.Id("p");
    private static readonly Formula s = F.Id("s");
    private static readonly Formula T = F.Id("T");
    private static readonly Formula N = F.Id("N");

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Quarter() => Seq(Pi, Slash, D(2));

    private static Formula TwoN() => Seq(D(2), n);

    private static Formula Class(Formula angle) => Seq(OpenBracket, angle, CloseBracket);

    private static Formula At(Formula sequence, Formula index) => Seq(sequence, Underscore, Grp(index));

    private static Formula SquaredSine(Formula angle) =>
        Seq(Sin, Caret, Grp(D(2)), Open, angle, Close);

    private static Formula Points() => Call("quarterPoints", d);

    private static Formula Size(Formula set) => Seq(Lvert, Sp, set, Rvert);

    private static Formula Least(Formula size) => Call("leastGapSum", d, size);

    private static Formula SomeChain(Formula value) =>
        Seq(Exists, Sp, x, Comma, Sp, Call("IsChain", d, n, x), Sp, Land, Sp, Call("chainedSum", n, x), Eq, value);

    private static Formula Main() => Disp(new Formula.Aligned([
        Seq(d, Sp, Neq, Sp, Emptyset, Sp, Land, Sp, Open, Forall, Sp, x, Sp, InMacro, Sp, d, Comma, Sp,
            x, Plus, Class(Quarter()), Sp, InMacro, Sp, d, Close, Sp, Land, Sp, N, Eq, Size(Points()),
            Sp, Rightarrow),
        Seq(Open, Forall, Sp, k, Sp, Le, Sp, N, Comma, Sp,
            Call("IsLeast", Call("gapSums", d, k), Least(k)), Close, Sp, Land),
        Seq(Open, Forall, Sp, n, Sp, Gt, Sp, D(0), Comma, Sp,
            Call("IsLeast", Seq(OpenBrace, F.Id("c"), Sp, Mid, Sp, SomeChain(F.Id("c")), CloseBrace),
                Least(Seq(Min, Open, TwoN(), Comma, Sp, N, Close))), Close, Sp, Land),
        Seq(Open, Forall, Sp, k, Comma, Sp, l, Comma, Sp, D(2), Sp, Le, Sp, k, Sp, Lt, Sp, l, Sp, Le, Sp, N, Sp,
            Rightarrow, Sp, Least(l), Sp, Lt, Sp, Least(k), Close, Sp, Land),
        Seq(Open, Forall, Sp, n, Sp, Gt, Sp, D(0), Comma, Sp, Open, Forall, Sp, x, Comma, Sp,
            Call("IsChain", d, n, x), Sp, Rightarrow, Sp, Least(N), Sp, Le, Sp, Call("chainedSum", n, x), Close, Sp,
            Land),
        Seq(Open, Open, SomeChain(Least(N)), Close, Sp, Leftrightarrow, Sp, N, Sp, Le, Sp, TwoN(), Close, Close),
    ]));
}
