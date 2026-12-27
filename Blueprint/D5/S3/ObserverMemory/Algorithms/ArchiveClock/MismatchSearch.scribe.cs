using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ObserverMemory.Algorithms.ArchiveClock;

internal sealed class MismatchSearchDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/ObserverMemory/Algorithms/ArchiveClock/MismatchSearch";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("a");
        Formula b = F.Id("b");
        Formula i = F.Id("i");
        Formula j = F.Id("j");
        Formula m = F.Id("m");
        Formula w = F.Id("w");
        Formula x = F.Id("x");
        Formula y = F.Id("y");
        Formula found = C("archive", m);
        Formula n = C("length", F.Id("states"));
        Formula stateSound = All(Vars(x, y), Same(C("sameState", x, y), Eq(x, y)));
        Formula readingSound = All(Vars(a, b), Same(C("sameReading", a, b), Eq(a, b)));
        Formula costSound = All(Vars(a, b), Same(C("sameCost", a, b), Eq(a, b)));
        Formula actions = All(a, Some(j, Eq(C("action", j), a)));
        Formula k = F.Id("k");
        return DocumentDefinition.Create(ScribeNode.Create(
            "An archive returned by breadth-first search has two costs. With all actions listed it is shortest and an empty queue certifies agreement. For n states n(n-1)/2 scans suffice.",
            H("Search for an archive with two costs"),
            Blocks(
                Paragraph(Text("States, actions, readings, costs, archives and replays are those of the module on the uniform error of an archive clock. The step function, the costs, the finite lists starts and actions, and the comparisons sameState, sameReading and sameCost are arbitrary and are left out of the notation. The entries at position i of the lists starts, actions and states are start(i), action(i) and state(i).")),
                Paragraph(Text("The search keeps a queue of pairs of states and a list of visited pairs. At the start it queues each pair of different listed starts once, up to order. Each scan removes one pair and tries the listed actions in order. For an action legal at both states with equal readings, unequal costs end the search with the archive that led to the pair, extended by this action. Equal costs queue the pair of next states if its states differ and it has not been visited, up to order.")),
                Paragraph(Text("With at most k scans, search(k) has one of three values. The value mismatch(m) carries two positions left(m) and right(m) in the list of starts and an archive archive(m). The value exhausted says that the queue became empty. The value fuelExhausted says that a pair was left in the queue after k scans.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("archive-clock-mismatch-replays", "returned_mismatch_replays", "A returned mismatch is genuine",
                    All(Vars(k, m), If(And(readingSound, costSound, Eq(C("search", k), C("mismatch", m))),
                        And(C("differs", found, C("left", m), C("right", m)),
                            Le(D(1), C("length", found)), Le(C("length", found), k)))),
                    "The statement differs(w, i, j) says that both starts are listed, that replay(w, start(i)) and replay(w, start(j)) are defined, and that they are different. The hypotheses say that the comparisons of readings and of costs decide equality. The list actions may omit actions, and the theorem assumes nothing about the comparison of states. With an incomplete list the archive found is genuine, but a shorter one may exist.",
                    "The first conjunct is Omega.Computability.searchArchiveClock_sound, and the two bounds are Omega.Computability.searchArchiveClock_length_bounds."),
                Law("archive-clock-mismatch-shortest", "returned_mismatch_shortest", "A returned mismatch is shortest",
                    All(Vars(k, m), If(And(stateSound, readingSound, costSound, actions, Eq(C("search", k), C("mismatch", m))),
                        Not(Some(Vars(w, i, j), And(Le(C("length", w), C("pred", C("length", found))), C("differs", w, i, j)))))),
                    "The hypotheses say that the three comparisons decide equality and that the list actions contains every action. By the previous theorem the archive found has at least one action and itself replays with two different costs, so it is a shortest archive with this property.",
                    "This is Omega.Computability.searchArchiveClock_shortest."),
                Law("archive-clock-exhausted-agreement", "exhausted_replays_agree", "An empty queue certifies agreement",
                    All(k, If(And(stateSound, readingSound, costSound, actions, Eq(C("search", k), F.Id("exhausted"))),
                        All(Vars(w, i, j), If(And(C("defined", w, i), C("defined", w, j)),
                            Eq(C("replay", w, C("start", i)), C("replay", w, C("start", j))))))),
                    "The statement defined(w, i) says that start(i) is listed and that replay(w, start(i)) is defined. The archive w has arbitrary length.",
                    "This is Omega.Computability.searchArchiveClock_exhausted_replay_agreement."),
                Law("archive-clock-pair-budget", "pair_budget_suffices", "A sufficient number of scans",
                    All(k, If(And(stateSound, All(x, Some(i, Eq(C("state", i), x))), Le(C("pairs", n), k)),
                        Not(Eq(C("search", k), F.Id("fuelExhausted"))))),
                    "Here pairs(0) = 0 and pairs(n + 1) = n + pairs(n), so pairs(n) = n(n - 1)/2 is the number of unordered pairs of different positions in a list of length n. The list states contains every state. The theorem assumes nothing about the comparisons of readings and costs or about the list of actions.",
                    "This is Omega.Computability.searchArchiveClock_decidesWithinPairBudget."))));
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
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Not(Formula body) => new Formula.Not(Grp(Seq(Open, body, Close)));
    private static Formula Some(Formula variable, Formula body) => Grp(Seq(Open, Exists, Sp, variable, Comma, Sp, body, Close));

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
