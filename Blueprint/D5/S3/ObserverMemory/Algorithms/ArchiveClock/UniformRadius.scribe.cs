using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ObserverMemory.Algorithms.ArchiveClock;

internal sealed class UniformRadiusDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/ObserverMemory/Algorithms/ArchiveClock/UniformRadius";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("a");
        Formula b = F.Id("b");
        Formula e = F.Id("e");
        Formula f = F.Id("f");
        Formula i = F.Id("i");
        Formula j = F.Id("j");
        Formula r = F.Id("r");
        Formula s = F.Id("s");
        Formula w = F.Id("w");
        Formula x = F.Id("x");
        Formula y = F.Id("y");
        Formula big = F.Id("D");
        Formula n = C("length", F.Id("states"));
        Formula c = F.Id("c");
        Formula p = F.Id("p");
        Formula q = F.Id("q");
        Formula covered = All(Vars(p, q), If(And(C("reached", p, q), Not(Eq(p, q))),
            Some(i, Eq(C("pair", i), Grp(Seq(Open, Vars(p, q), Close))))));
        Formula limit = Times(n, C("pred", n));
        Formula sound = All(Vars(a, b), Same(C("sameReading", a, b), Eq(a, b)));
        Formula cases = All(Vars(x, y), Or(Eq(x, y), Not(Eq(x, y))));
        Formula complete = All(x, Some(i, Eq(C("state", i), x)));
        return DocumentDefinition.Create(ScribeNode.Create(
            "The least error of a clock estimate for one archive, and finite criteria for a uniform error over all archives.",
            H("Uniform error of an archive clock"),
            Blocks(
                Paragraph(Text("A step function takes a state and an action. It is undefined when the action is illegal, and otherwise returns the next state and a reading. Each step has an integer cost. An archive is a finite list of actions, each with a reading. The replay of an archive w from a state x is defined when every action is legal and every reading agrees with the record, and replay(w, x) is then the accumulated integer cost. The step function, the costs, the comparison sameReading and the finite list starts are arbitrary and are left out of the notation. The entry of starts at position i is start(i), and the entry of states at position i is state(i).")),
                Paragraph(Text("The statement fits(w, e, r) says that for every listed start x at which replay(w, x) is defined, replay(w, x) ≤ e + r and e ≤ replay(w, x) + r. The statement decoder(r) says that some function d from archives to integers satisfies fits(w, d(w), r) for every archive w.")),
                Paragraph(Text("For listed starts x and y, a common archive is one whose replays from x and from y are both defined. Such an archive leads from the pair (x, y) to a pair of states. The statement certificate(h, D) says two things for all listed starts x and y. A common archive that leads from a pair reachable from (x, y) back to that pair has equal costs on both sides. For every common archive w of length at most h, replay(w, x) - replay(w, y) ≤ D and replay(w, y) - replay(w, x) ≤ D.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs. The module on weighted archive clocks states a criterion of the same form for systems with decidable domains, and its proof uses classical logic.")),
                Law("archive-clock-estimate-optimal", "archive_estimate_optimal", "The best estimate for one archive",
                    All(Vars(w, e, r), If(Eq(C("approximate", w), C("some", Vars(e, r))),
                        And(C("fits", w, e, r), All(Vars(f, s), If(C("fits", w, f, s), Le(r, s)))))),
                    "The computed value approximate(w) is undefined or a pair of an integer estimate e and a natural number r. It is formed from the least and the greatest cost of a replay from a listed start. The radius is half of their difference, rounded up, and the estimate is the least cost plus the radius. The theorem assumes nothing about the comparison of readings.",
                    "This is Omega.Computability.approximateArchiveClock_optimal."),
                Law("archive-clock-estimate-undefined", "no_estimate_excludes_replays", "No estimate means no replay",
                    All(w, If(Eq(C("approximate", w), F.Id("undefined")),
                        All(Vars(i, c), Not(Eq(C("replay", w, C("start", i)), c))))),
                    "The equation in the conclusion includes that start(i) is listed and that the replay is defined. The theorem assumes nothing about the comparison of readings.",
                    "The two theorems together say that approximate(w) is defined whenever some replay of w from a listed start is defined, and that it is then a best estimate. For an archive without such a replay they do not exclude that a value is returned. The definition returns undefined in that case, because it takes the least and the greatest cost of an empty set of replays.",
                    "This is Omega.Computability.approximateArchiveClock_none."),
                Law("archive-clock-uniform-radius-cover", "uniform_radius_iff_pair_cover", "The finite criterion with a list of pairs",
                    All(r, If(And(sound, cases, covered), Same(C("decoder", r), C("certificate", C("length", F.Id("pairs")), C("plus", r, r))))),
                    "The statement reached(p, q) says that some common archive, possibly empty, leads from a pair of listed starts to the pair (p, q). The list pairs contains ordered pairs of states, and pair(i) is its entry at position i. The third hypothesis says that every reached pair of different states occurs in the list. The list may contain further pairs and repetitions. The first two hypotheses say that the comparison of readings decides equality and that two states are equal or different.",
                    "The length bound is the length of the list. A list of the reached pairs of different states alone can be much shorter than a list of all pairs of different states.",
                    "This is Omega.Computability.archive_uniform_radius_iff_pair_cover."),
                Law("archive-clock-uniform-radius", "uniform_radius_iff", "The finite criterion for a uniform error",
                    All(r, If(And(sound, cases, complete), Same(C("decoder", r), C("certificate", limit, C("plus", r, r))))),
                    "This follows from the previous criterion. Let pairs list the pairs of entries at different positions of the list states. It has n(n - 1) entries, and it contains every pair of different states because states is complete. The hypotheses say that the comparison of readings decides equality, that two states are equal or different, and that the list states contains every state. The length bound is n(n - 1) for a list of n states, since pred(n) = n - 1 for positive n and pred(0) = 0. The list may repeat states. The law of excluded middle gives the second hypothesis for every type of states.",
                    "This is Omega.Computability.archive_uniform_radius_iff."),
                Law("archive-clock-least-uniform-radius", "least_uniform_radius_iff", "The least uniform error",
                    All(Vars(big, r, i, j, w), If(And(sound, cases, complete, C("certificate", limit, big),
                            Le(C("length", w), limit),
                            Eq(C("minus", C("replay", w, C("start", i)), C("replay", w, C("start", j))), big)),
                        Same(C("decoder", r), Le(C("half", big), r)))),
                    "The number half(D) is D/2 rounded up. The premise with the replays includes that both starts are listed and that both replays are defined. Thus D bounds the cost differences on all common archives of length at most n(n - 1), and one of these archives attains it.",
                    "This is Omega.Computability.archive_least_uniform_radius_iff."))));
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
    private static Formula Or(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Or, right);
    private static Formula Not(Formula body) => new Formula.Not(Grp(Seq(Open, body, Close)));
    private static Formula Some(Formula variable, Formula body) => Grp(Seq(Open, Exists, Sp, variable, Comma, Sp, body, Close));
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
