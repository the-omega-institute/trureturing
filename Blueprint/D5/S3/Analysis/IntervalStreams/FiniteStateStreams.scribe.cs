using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis.IntervalStreams;

internal sealed class FiniteStateStreamsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analysis/IntervalStreams/FiniteStateStreams";

    public DocumentDefinition Create()
    {
        Formula I = F.Id("I");
        Formula V = F.Id("values");
        Formula k = F.Id("k");
        Formula n = F.Id("n");
        Formula r = F.Id("r");
        Formula x = F.Id("x");
        Formula J = F.Id("J");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Machines with n states give the nested interval streams that settle from level n-1.",
            H("Interval sequences of finite machines"),
            Blocks(
                Paragraph(Text("An interval has two endpoints, which are exact finite ratios and are compared by value. A sequence I assigns to each natural number k, its level, an interval I(k) with endpoints lower(I, k) and upper(I, k). It is ordered when each lower endpoint is at most the upper one, and nested when every later interval lies inside every earlier one. The width of an interval is its upper minus its lower endpoint. It is dyadic when it is ordered and nested and the width of I(k) is at most 2^-k at every level k.")),
                Paragraph(Text("The condition generated(I, n) says that there are a type covered by a list of at most n states, a step function on it, a starting state and an output interval for each state such that I(k) equals the output after k steps. Equality of intervals means that both pairs of endpoints agree as ratios; it is written same(I, J). The condition settled(I, n) says that from level n on all intervals of I lie inside each other. The condition shrinks(I) says that the widths tend to zero: for every ratio e > 0 there is a level from which on every width has absolute value at most e.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("generated-iff-settled", "generated_iff_settled", "The number of states is the settling level plus one",
                    All(Vars(I, n), If(C("nested", I), Same(C("generated", I, Plus(n, D(1))), C("settled", I, n)))),
                    "The endpoints need not be in order, and the widths need not tend to zero.",
                    "This is Omega.IntervalMachine.generatedBy_iff."),
                Law("state-count-sharp", "state_count_sharp", "The number of states cannot be smaller",
                    All(n, And(C("dyadic", C("T", n)), C("generated", C("T", n), Plus(n, D(2))), Not(C("generated", C("T", n), Plus(n, D(1)))))),
                    "The sequence T(n) has the interval [0, 2^-k] at each level k ≤ n and the interval [0, 0] at each level k > n.",
                    "This is Omega.IntervalMachine.shrinkThenStop_sharp."),
                Law("finite-states-iff-rational", "finite_states_iff_rational", "Finite machines give exactly the rational limits",
                    And(All(I, If(C("nested", I), All(n, Same(And(C("generated", I, Plus(n, D(1))), C("shrinks", I)),
                            Some(r, All(k, If(Le(n, k), C("same", C("I", k), C("point", r))))))))),
                        All(r, And(C("dyadic", C("const", r)), C("generated", C("const", r), D(1))))),
                    "Here r is a ratio, point(r) is the interval [r, r], and const(r) is the sequence with this interval at every level.",
                    "These are Omega.IntervalMachine.generatedBy_and_shrinks_iff and one_state, and Omega.RatioInterval.Sequence.isDyadic_const."),
                Law("finite-state-limit", "finite_state_limit", "The limit of a finite machine",
                    All(Vars(I, n), If(And(C("nested", I), C("rate", I), C("generated", I, Plus(n, D(1)))),
                        Some(r, And(All(k, If(Le(n, k), C("same", C("I", k), C("point", r)))),
                            All(k, And(Le(C("lower", I, k), r), Le(r, C("upper", I, k)))),
                            All(x, If(All(k, And(Le(C("lower", I, k), x), Le(x, C("upper", I, k)))), Eq(x, r))))))),
                    "The condition rate(I) says that the width of I(k) has absolute value at most 2^-k at every level k. The equation between x and r is equality of ratios.",
                    "This is Omega.IntervalMachine.rational_limit."),
                Law("settles-iff-finitely-many-values", "settles_iff_finitely_many_values", "Settling means finitely many intervals",
                    All(I, If(C("nested", I), Same(Some(V, And(All(k, Some(J, And(C("mem", J, V), C("same", C("I", k), J)))),
                            All(J, If(C("mem", J, V), Some(k, C("same", C("I", k), J)))))),
                        Some(n, C("settled", I, n))))),
                    "Here values is a finite list of intervals. The list must contain an equal of every interval of the sequence, and each of its entries must equal an interval of the sequence.",
                    "This is Omega.IntervalMachine.settled_iff_exactValues."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Not(Formula body) => new Formula.Not(Grp(Seq(Open, body, Close)));
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Some(Formula variables, Formula body) => Grp(Seq(Open, Exists, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
