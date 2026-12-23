using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis.IntervalStreams;

internal sealed class LevelwiseOverlapDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analysis/IntervalStreams/LevelwiseOverlap";

    public DocumentDefinition Create()
    {
        Formula i = F.Id("I"), j = F.Id("J"), k = F.Id("K"), x = F.Id("x"), y = F.Id("y"),
            s = F.Id("s"), t = F.Id("t"), n = F.Id("n"), m = F.Id("m"), e = F.Id("e");
        Formula degenerate = All(Vars(x, y), If(C("traps", j, x, y), Le(y, x)));
        Formula transfer = If(And(C("overlap", i, j), C("overlap", j, k)), C("overlap", i, k));
        Formula keeping = All(Vars(i, k), If(And(C("keeps", i), C("keeps", k)), transfer));
        Formula framed = And(And(C("nested", i), C("ordered", i)), And(C("nested", k), C("ordered", k)));
        Formula nested = All(Vars(i, k), If(framed, transfer));
        Formula middle = And(And(C("nested", j), C("ordered", j)),
            All(Vars(s, t), If(C("traps", j, s, t), Le(t, s))));
        Formula failure = And(And(C("overlap", i, j), C("overlap", j, k)), new Formula.Not(C("overlap", i, k)));
        Formula width = Minus(C("upper", j, m), C("lower", j, m));
        Formula narrow = All(e, If(Lt(D(0), e), All(n, new Formula.Not(All(m, If(Le(n, m), Le(e, width)))))));
        Formula shrinking = All(e, If(Lt(D(0), e), new Formula.Not(All(m, Le(e, width)))));
        return DocumentDefinition.Create(ScribeNode.Create(
            "Levelwise overlap is transitive through exactly the middle streams that trap no gap.",
            H("Levelwise overlap of interval streams"),
            Blocks(
                Paragraph(Text("An interval stream I is a sequence of lower endpoints lower(I, n) and upper endpoints upper(I, n) in a type with a decidable, transitive and total relation ≤. Antisymmetry is not needed, so two fractions that represent the same number may stay distinct. The results apply to finite fractions, an integer numerator over a positive denominator; an additional undefined value that is comparable to nothing would violate totality and is excluded. The relation overlap(I, J) says that lower(I, n) ≤ upper(J, n) and lower(J, n) ≤ upper(I, n) at every level n. When the endpoints of each interval are in order, written ordered(I), this says that the two closed intervals meet at every level. The stream is nested when lower endpoints never decrease and upper endpoints never increase.")),
                Paragraph(Text("Overlap at one level is not transitive: two intervals can touch opposite ends of a third. What repairs transitivity is information from deeper levels. A stream keeps its bounds, written keeps(I), when for each n every element strictly below lower(I, n) is strictly below all lower endpoints from some level on, and every element strictly above upper(I, n) is strictly above all upper endpoints from some level on. Nested streams keep their bounds, with n itself as that level. A pair (x, y) is trapped by J, written traps(J, x, y), when from some level on every interval of J has lower endpoint at most x and upper endpoint at least y.")),
                Law("interval-stream-transitive-middle", "transitive_middle_iff", "Transitivity through a middle stream",
                    And(Same(degenerate, keeping), Same(degenerate, nested)),
                    "The stream J is arbitrary. The three conditions are therefore equivalent: J traps no pair with x strictly below y; overlap is transitive through J between all streams that keep their bounds; overlap is transitive through J between all nested streams with ordered endpoints.",
                    "The equivalence describes the middle stream. For the outer streams, keeping their bounds is a sufficient condition; it is not claimed to be the weakest one. It is weaker than asking later endpoints to respect the earlier ones exactly: the lower endpoints 0, −1, −1/2, −1/3, … with upper endpoint 1 keep their bounds, although no later lower endpoint reaches 0.",
                    "Suppose I and K overlap J but the lower endpoint of I at level n lies strictly above the upper endpoint of K there. If elements lie strictly inside this gap, the kept bounds place a smaller gap between the later endpoints of K and I; if there are none, the endpoints themselves serve. Overlap with J then makes J trap a gap; the other inequality is symmetric. Conversely, let J trap a pair with x ≤ y from level n on. Finitely many endpoints have a common bound in a total preorder, so there is one interval around x that meets the first n intervals of J; repeating it n times and then taking [x, x] forever gives a nested stream overlapping J. The same construction around y gives a second one. Transitivity at level n then forces y ≤ x.",
                    "The constant streams [0, 0], [0, 1] and [1, 1] show the simplest failure: the middle one traps the pair (0, 1). The condition is weaker than small width for a middle stream that is not nested: the intervals [n, n + 1] all have width one and trap no pair with x < y."),
                Law("interval-stream-outer-hypothesis", "outer_hypothesis_not_removable", "Omitting the hypothesis on the outer streams fails",
                    All(Vars(x, y), If(new Formula.Not(Le(y, x)), Some(Seq(i, Comma, Sp, j, Comma, Sp, k),
                        And(And(And(C("ordered", i), middle), And(C("nested", k), C("ordered", k))), failure)))),
                    "Take I equal to [x, x] at level zero and [y, y] afterwards, J equal to [x, y] at level zero and [y, y] afterwards, and K constantly [y, y]. Then J and K are nested, J has shrunk to a point after one step, and only I breaks nesting; I and K are disjoint at level zero. Overlap is symmetric, so the hypothesis on K cannot simply be omitted either. This does not say that the hypothesis is necessary for a given pair of streams."),
                Law("rational-interval-stream-overlap", "rational_overlap_equivalence", "Overlap of exact rational streams",
                    And(And(All(i, If(C("ordered", i), C("overlap", i, i))),
                        All(Vars(i, j), If(C("overlap", i, j), C("overlap", j, i)))),
                        All(Seq(i, Comma, Sp, j, Comma, Sp, k), If(And(And(C("keeps", i), C("keeps", k)), narrow), transfer))),
                    "Endpoints are exact finite fractions, an integer numerator over a positive denominator, compared by cross multiplication. The width condition asks that no positive fraction e bounds the width from below at all levels m ≥ n; classically, some level m ≥ n has width below e. No rate is prescribed and J need not be nested. In particular overlap is an equivalence relation on the nested streams with ordered endpoints that satisfy the width condition, and a bound such as two to the power minus n is one way to guarantee it.",
                    "The first two clauses only rearrange the definitions. For the third, if J trapped a pair with x < y, then at every deep level the gap y − x would be at most the width of J, since y is at most the upper endpoint and x at least the lower one. This contradicts the width condition for e = y − x.",
                    "For a middle stream that is not nested, narrow intervals must recur at arbitrarily deep levels. Let J be [0, 0] at level zero and [0, 1] afterwards, let I be constantly [0, 0], and let K be [0, 1] at level zero and [1, 1] afterwards. Then I and K are nested and both overlap J, but they are disjoint at level one."),
                Law("rational-interval-stream-shrinking", "rational_shrinking_iff_transitive", "Shrinking is transitivity for nested rational streams",
                    All(j, If(And(C("nested", j), C("ordered", j)), Same(shrinking, nested))),
                    "For nested J the widths never increase, so the condition says that they tend to zero. It is therefore exactly what transitivity through J requires; the triple of constant streams [0, 0], [0, 1], [1, 1] fails because the middle width stays one. No real numbers are used.",
                    "Suppose every width is at least e > 0 and J traps no gap. Choose a unit fraction d with 2d ≤ e. If no lower endpoint reached lower(J, 0) + (n + 1)d although some lower endpoint reached lower(J, 0) + nd, then from that level on J would trap the pair lower(J, 0) + (n + 1)d < lower(J, 0) + (n + 2)d. So the lower endpoints pass every multiple of d above lower(J, 0), and hence pass upper(J, 0), which nesting and the order of the endpoints forbid."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula And(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Minus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Some(Formula variables, Formula body) => Grp(Seq(Open, Exists, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, Formula second) => Seq(first, Comma, Sp, second);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
