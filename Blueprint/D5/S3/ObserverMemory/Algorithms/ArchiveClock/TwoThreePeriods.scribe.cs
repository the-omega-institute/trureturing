using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ObserverMemory.Algorithms.ArchiveClock;

internal sealed class TwoThreePeriodsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/ObserverMemory/Algorithms/ArchiveClock/TwoThreePeriods";

    public DocumentDefinition Create()
    {
        Formula charges = F.Id("charges");
        Formula d = F.Id("d");
        Formula k = F.Id("k");
        Formula r = F.Id("r");
        Formula x = F.Id("x");
        Formula y = F.Id("y");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Clocks on cycles in the ratio two to three whose cost difference triples one step before the common return.",
            H("Two clocks with periods in the ratio two to three"),
            Blocks(
                Paragraph(Text("One action moves from state to state, and every step has an integer charge. cost(x, k) is the total charge of the first k steps from x, and gap(k) = cost(x, k) - cost(y, k) for the two starts x and y.")),
                Law("gap-triples-at-last-step", "gap_triples_at_last_step", "The gap can triple at the last step before the common return",
                    All(
                        Vars(d, r),
                        If(
                            And(Le(D(2), d), Le(D(0), r)),
                            Some(
                                Vars(x, y),
                                And(
                                    C("positive", charges), Eq(C("orbit", x, Times(D(2), d)), x),
                                    Eq(C("orbit", y, Times(D(3), d)), y),
                                    Eq(
                                        C("cost", x, Times(D(2), d)),
                                        Times(Times(D(2), d), Plus(Times(D(4), r), D(1)))),
                                    Eq(
                                        C("cost", y, Times(D(3), d)),
                                        Times(Times(D(3), d), Plus(Times(D(4), r), D(1)))),
                                    All(
                                        k,
                                        If(
                                            Lt(k, Minus(Times(D(6), d), D(1))),
                                            And(
                                                Le(Neg(Times(D(2), r)), C("gap", k)),
                                                Le(C("gap", k), Times(D(2), r))))),
                                    Eq(C("gap", Minus(Times(D(6), d), D(1))), Times(D(6), r)))))),
                    "The states, the action and the charges are part of what exists. Both clocks have the mean charge 4 r + 1. The starts return after 2 d and 3 d steps, so both are back after 6 d steps. A check of all steps before 6 d - 1 is therefore not enough for a bound at every step.",
                    "This is Omega.Computability.ArchivePeriod.archiveClock_two_three_finite_radius_factor_sharp."))));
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
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Minus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Neg(Formula body) => new Formula.Negate(body);
    private static Formula All(Formula variables, Formula body) =>
        Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Some(Formula variables, Formula body) =>
        Grp(Seq(Open, Exists, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
