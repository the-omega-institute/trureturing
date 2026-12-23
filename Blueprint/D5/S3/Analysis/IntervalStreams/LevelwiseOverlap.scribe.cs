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
        Formula settling = All(Vars(i, k), If(And(C("settles", i), C("settles", k)), transfer));
        Formula framed = And(And(C("nested", i), C("ordered", i)), And(C("nested", k), C("ordered", k)));
        Formula nested = All(Vars(i, k), If(framed, transfer));
        Formula middle = And(And(C("nested", j), C("ordered", j)),
            All(Vars(s, t), If(C("traps", j, s, t), Le(t, s))));
        Formula failure = And(And(C("overlap", i, j), C("overlap", j, k)), new Formula.Not(C("overlap", i, k)));
        Formula narrow = All(e, If(Lt(D(0), e), All(n, Some(m, And(Le(n, m),
            Lt(Minus(C("upper", j, m), C("lower", j, m)), e))))));
        return DocumentDefinition.Create(ScribeNode.Create(
            "Levelwise overlap of interval streams is transitive through exactly those middle streams that trap no gap.",
            H("Levelwise overlap of interval streams"),
            Blocks(
                Paragraph(Text("An interval stream I is a sequence of lower endpoints lower(I, n) and upper endpoints upper(I, n) in a type with a transitive total relation ≤; antisymmetry is not needed, so fractions that represent the same number may stay distinct. The relation overlap(I, J) says that lower(I, n) ≤ upper(J, n) and lower(J, n) ≤ upper(I, n) at every level n. When the endpoints of each interval are in order, written ordered(I), this says that the two closed intervals meet at every level. The stream is nested when lower endpoints never decrease and upper endpoints never increase.")),
                Paragraph(Text("Overlap at one level is not transitive: two intervals can touch opposite ends of a third. What repairs transitivity is information from deeper levels. A stream settles when for each n there is a later level from which on every lower endpoint is at least lower(I, n) and every upper endpoint is at most upper(I, n); nested streams settle, with n itself as that level. A pair (x, y) is trapped by J, written traps(J, x, y), when from some level on every interval of J has lower endpoint at most x and upper endpoint at least y.")),
                Law("interval-stream-transitive-middle", "transitive_middle_iff", "Transitivity through a middle stream",
                    And(Grp(Same(degenerate, settling)), Grp(Same(degenerate, nested))),
                    "The stream J is arbitrary. The three conditions are therefore equivalent: J traps no pair with x strictly below y; overlap is transitive through J between all settling streams; overlap is transitive through J between all nested streams with ordered endpoints.",
                    "If I and K overlap J but the lower endpoint of I at level n were not at most the upper endpoint of K there, those two endpoints would form a pair trapped by J, because both streams settle; the other inequality is symmetric. Conversely, let J trap a pair with x ≤ y from level n on. Finitely many endpoints have a common bound in a total preorder, so there is one interval around x that meets the first n intervals of J; repeating it n times and then taking [x, x] forever gives a nested stream overlapping J. The same construction around y gives a second one. Transitivity at level n then forces y ≤ x.",
                    "The constant streams [0, 0], [0, 1] and [1, 1] show the simplest failure: the middle one traps the pair (0, 1). The condition is weaker than small width for a middle stream that is not nested: the intervals [n, n + 1] all have width one and trap no pair with x < y."),
                Law("interval-stream-settling-needed", "settling_hypothesis_necessary", "The outer streams must settle",
                    All(Vars(x, y), If(new Formula.Not(Le(y, x)), Some(Seq(i, Comma, Sp, j, Comma, Sp, k),
                        And(And(And(C("ordered", i), middle), And(C("nested", k), C("ordered", k))), failure)))),
                    "Take I equal to [x, x] at level zero and [y, y] afterwards, J equal to [x, y] at level zero and [y, y] afterwards, and K constantly [y, y]. Then J and K are nested, J has shrunk to a point after one step, and only I breaks nesting; I and K are disjoint at level zero. Overlap is symmetric, so the hypothesis on K is needed in the same way."),
                Law("rational-interval-stream-overlap", "rational_overlap_equivalence", "Overlap of exact rational streams",
                    And(And(All(i, If(C("ordered", i), C("overlap", i, i))),
                        All(Vars(i, j), If(C("overlap", i, j), C("overlap", j, i)))),
                        All(Seq(i, Comma, Sp, j, Comma, Sp, k), If(And(And(C("settles", i), C("settles", k)), narrow), transfer))),
                    "Endpoints are exact ratios: an integer numerator over a positive denominator, compared by cross multiplication. The width condition asks that for every positive ratio e and every level n some level m ≥ n has width below e. No rate is prescribed and J need not be nested. In particular overlap is an equivalence relation on the nested streams with ordered endpoints whose width tends to zero, and a bound such as two to the power minus n is one way to guarantee the width condition.",
                    "If J trapped a pair with x < y, then at every deep level the gap y − x would be at most the width of J, since y is at most the upper endpoint and x at least the lower one. This contradicts a width below y − x. The comparison of differences is carried out on cross products of integers."))));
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
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Forall, Sp, variables, Comma, Sp, body));
    private static Formula Some(Formula variables, Formula body) => Grp(Seq(Exists, Sp, variables, Comma, Sp, body));
    private static Formula Vars(Formula first, Formula second) => Seq(first, Comma, Sp, second);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
