using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ObserverMemory.Algorithms.ArchiveClock;

internal sealed class PeriodicReturnsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/ObserverMemory/Algorithms/ArchiveClock/PeriodicReturns";

    public DocumentDefinition Create()
    {
        Formula choose = F.Id("choose");
        Formula k = F.Id("k");
        Formula m = F.Id("m");
        Formula r = F.Id("r");
        Formula starts = F.Id("starts");
        Formula w = F.Id("w");
        Formula x = F.Id("x");
        Formula y = F.Id("y");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Finite criteria for a uniform clock estimate when the state sequences from the starts become periodic.",
            H("Uniform clock estimates for periodic state sequences"),
            Blocks(
                Paragraph(Text("The next state depends only on the state. The reading and the integer cost of a step may depend on the state and on the action, and every action is legal. An archive lists the actions with their readings. An integer estimate from the archive has the uniform radius r when, for every archive, it is within r of the cost of every replay of the archive from a listed start.")),
                Paragraph(Text("A word of actions matches for two starts x and y when it gives the same readings from both, and gap(w) is its cost from x minus its cost from y. The orbit of a start is its sequence of states.")),
                Law("radius-iff-matching-word-costs", "radius_iff_matching_word_costs", "A uniform radius for two starts whose state sequences return",
                    All(
                        Vars(x, y, m, r),
                        If(
                            And(Lt(D(0), m), Eq(C("orbit", x, m), x), Eq(C("orbit", y, m), y)),
                            Same(
                                C("estimate", x, y, r),
                                And(
                                    All(
                                        w,
                                        If(And(Eq(C("length", w), m), C("matches", w)), Eq(C("gap", w), D(0)))),
                                    All(
                                        w,
                                        If(
                                            And(Lt(C("length", w), m), C("matches", w)),
                                            And(
                                                Le(Neg(Times(D(2), r)), C("gap", w)),
                                                Le(C("gap", w), Times(D(2), r))))))))),
                    "estimate(x, y, r) says that an estimate with the uniform radius r exists for the starts x and y. m is a common return time and need not be the least one. Words longer than m need no check.",
                    "This is Omega.Computability.ArchivePeriod.decoder_iff_period_word_bounds."),
                Law("radius-iff-computed-extremes", "radius_iff_computed_extremes", "The criterion through computed extremes",
                    If(
                        C("certified", choose),
                        And(
                            All(Vars(k, x, y), C("extremes", k, x, y, C("computed", k, x, y))),
                            All(
                                Vars(x, y, m, r),
                                If(
                                    And(Lt(D(0), m), Eq(C("orbit", x, m), x), Eq(C("orbit", y, m), y)),
                                    Same(
                                        C("estimate", x, y, r),
                                        And(
                                            C("within", D(0), C("computed", m, x, y)),
                                            All(
                                                k,
                                                If(
                                                    Lt(k, m),
                                                    C("within", Times(D(2), r), C("computed", k, x, y)))))))))),
                    "For every pair of states, choose returns two actions with equal readings and with the least and the greatest cost difference, or reports that no action has equal readings. From these choices, computed(k, x, y) returns the least and the greatest gap of the matching words of length k, or reports that there is none. within(s, u) says that both values in u lie between -s and s; it holds when there is no matching word.",
                    "This is Omega.Computability.ArchivePeriod.matchingExtrema_correct and Omega.Computability.ArchivePeriod.decoder_iff_period_extrema."),
                Law("radius-iff-joint-period-gaps", "radius_iff_joint_period_gaps", "One action and any finite list of starts",
                    All(
                        r,
                        Same(
                            C("estimate", starts, r),
                            All(
                                Vars(x, y),
                                And(
                                    Eq(
                                        C("gap", x, y, Plus(C("joint", x, y), C("common", x, y))),
                                        C("gap", x, y, C("joint", x, y))),
                                    All(
                                        k,
                                        If(
                                            Lt(k, Plus(C("joint", x, y), C("common", x, y))),
                                            And(
                                                Le(Neg(Times(D(2), r)), C("gap", x, y, k)),
                                                Le(C("gap", x, y, k), Times(D(2), r))))))))),
                    "There is one action and one reading, and x and y run over the list of starts. For every start x the state sequence repeats after tail(x) steps with the positive period period(x). joint(x, y) is the larger tail, common(x, y) is the least common multiple of the periods, and gap(x, y, k) is the difference of the costs of the first k steps.",
                    "This is Omega.Computability.ArchivePeriod.oneActionUniformRadius_iff_joint_window."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Neg(Formula body) => new Formula.Negate(body);
    private static Formula All(Formula variables, Formula body) =>
        Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
