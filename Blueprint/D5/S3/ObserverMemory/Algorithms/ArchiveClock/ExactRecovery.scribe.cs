using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ObserverMemory.Algorithms.ArchiveClock;

internal sealed class ExactRecoveryDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/ObserverMemory/Algorithms/ArchiveClock/ExactRecovery";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("a");
        Formula b = F.Id("b");
        Formula d = F.Id("d");
        Formula i = F.Id("i");
        Formula j = F.Id("j");
        Formula l = F.Id("l");
        Formula n = F.Id("n");
        Formula p = F.Id("p");
        Formula q = F.Id("q");
        Formula w = F.Id("w");
        Formula x = F.Id("x");
        Formula y = F.Id("y");
        Formula left = C("replay", w, C("start", i));
        Formula right = C("replay", w, C("start", j));
        Formula sound = All(Vars(a, b), Same(C("sameReading", a, b), Eq(a, b)));
        Formula exact = F.Id("exact");
        Formula ambiguous = C("ambiguous", l);
        return DocumentDefinition.Create(ScribeNode.Create(
            "When an archive determines the accumulated cost exactly, and the sharp length bound for a shortest ambiguous archive.",
            H("Exact recovery of an archive clock"),
            Blocks(
                Paragraph(Text("A step function takes a state and an action. It is undefined when the action is illegal, and otherwise returns the next state and a reading. Each step has an integer cost. An archive is a finite list of actions, each with a reading. The replay of an archive w from a state x is defined when every action is legal and every reading agrees with the record, and replay(w, x) is then the accumulated integer cost. The comparison of readings is the Boolean function sameReading. The step function, the costs, this comparison and the finite list starts are arbitrary and are left out of the notation. The entry of starts at position i is start(i).")),
                Paragraph(Text("The statement exact says that some function d from archives to integers satisfies d(w) = replay(w, start(i)) for every archive w and every listed start from which w replays. An equation with a replay includes that the replay is defined, and an expression start(i) includes that the position i is listed.")),
                Paragraph(Text("The statement ambiguous(l) says that some archive of length at most l replays from two listed starts with different costs.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs. The module on archive clock recovery states related criteria for finite systems over Mathlib, with the length bound n² for an ambiguous archive.")),
                Law("archive-clock-exact-equal-costs", "exact_recovery_iff_equal_costs", "Exact recovery and equal costs",
                    Same(exact, All(Vars(i, j, w, a, b), If(And(Eq(left, a), Eq(right, b)), Eq(a, b)))),
                    "The theorem assumes nothing about the comparison of readings, and the states, actions and readings may form infinite types. The decoder in the proof is computed from the finite list of starts, and it returns the least cost of a replay.",
                    "This is Omega.Computability.exact_archive_decoder_iff."),
                Law("archive-clock-exact-reachable-steps", "exact_recovery_iff_reachable_steps", "Exact recovery and single steps",
                    If(sound, Same(exact, All(Vars(p, q, a), If(And(C("reached", p, q), C("sameStep", p, q, a)), Eq(C("cost", p, a), C("cost", q, a)))))),
                    "The statement reached(p, q) says that one archive, possibly empty, leads from two listed starts to the states p and q. The statement sameStep(p, q, a) says that the action a is legal at both states and returns equal readings there. The hypothesis says that the comparison of readings decides equality.",
                    "The criterion inspects single steps, so it can be checked by a search through the reached pairs of states.",
                    "This is Omega.Computability.exact_archive_decoder_iff_reachable_edges."),
                Law("archive-clock-exact-or-ambiguous", "exact_recovery_or_shortest_ambiguity", "Exact recovery or a short ambiguous archive",
                    If(And(sound, C("finite", n)), And(Or(exact, Some(w, And(C("differs", w), Le(D(1), C("length", w)), Le(Times(D(2), C("length", w)), Times(n, Minus(n, D(1)))), Not(C("ambiguous", Minus(C("length", w), D(1))))))), If(exact, All(w, Not(C("differs", w)))))),
                    "The statement finite(n) says that a finite list contains every action, that a list of length n contains every state, and that a Boolean function decides equality of states. The statement differs(w) says that w replays from two listed starts with different costs.",
                    "The first part returns one of the two alternatives without the law of excluded middle, because a search decides which one holds. In the second case the archive is shortest: no archive with fewer actions replays from two listed starts with different costs. Its length is at most n(n - 1)/2. The second part says that the two alternatives exclude each other. The list of states may contain repetitions.",
                    "This combines Omega.Computability.exact_archive_decoder_or_short_ambiguity and Omega.Computability.exact_archive_decoder_excludes_ambiguity."),
                Law("archive-clock-five-actions-sharp", "five_actions_attain_length_bound", "The length bound is attained with five actions",
                    All(n, If(Le(D(2), n), Some(l, And(Eq(Times(D(2), l), Times(n, Minus(n, D(1)))), C("clock", n, l))))),
                    "The statement clock(n, l) says that some clock with five actions, one reading and exactly n states, together with a list of starts, satisfies ambiguous(l) and does not satisfy ambiguous(l - 1). The five actions are the constructors of one type, which does not depend on n. The exact number of states is expressed by a list of length n that contains every state at exactly one position.",
                    "Hence n(n - 1)/2 is the largest possible length of a shortest ambiguous archive for every n ≥ 2, already among clocks with five actions.",
                    "This is Omega.Computability.five_actions_attain_pair_budget with Omega.Computability.archiveStatePairBudget_twice."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Or(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.Or, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Not(Formula body) => new Formula.Not(Paren(body));
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Some(Formula variables, Formula body) => Grp(Seq(Open, Exists, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);
    private static Formula Paren(Formula inner) => Grp(Seq(Open, inner, Close));
    private static Formula Minus(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Times(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
