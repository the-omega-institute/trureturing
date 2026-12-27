using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ObserverMemory.Algorithms.ArchiveClock;

internal sealed class FiniteHorizonEstimateDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/ObserverMemory/Algorithms/ArchiveClock/FiniteHorizonEstimate";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("a");
        Formula b = F.Id("b");
        Formula h = F.Id("h");
        Formula i = F.Id("i");
        Formula j = F.Id("j");
        Formula r = F.Id("r");
        Formula w = F.Id("w");
        Formula left = C("replay", w, C("start", i));
        Formula right = C("replay", w, C("start", j));
        return DocumentDefinition.Create(ScribeNode.Create(
            "The uniform error of clock estimates on archives of bounded length, and when the estimate of one archive exists.",
            H("Archive clock estimates on archives of bounded length"),
            Blocks(
                Paragraph(Text("A step function takes a state and an action. It is undefined when the action is illegal, and otherwise returns the next state and a reading. Each step has an integer cost. An archive is a finite list of actions, each with a reading. The replay of an archive w from a state x is defined when every action is legal and every reading agrees with the record, and replay(w, x) is then the accumulated integer cost. The comparison of readings is the Boolean function sameReading. The step function, the costs, this comparison and the finite list starts are arbitrary and are left out of the notation. The entry of starts at position i is start(i).")),
                Paragraph(Text("The statement decoder(h, r) says that some function d from archives to integers satisfies replay(w, start(i)) ≤ d(w) + r and d(w) ≤ replay(w, start(i)) + r for every archive w of length at most h and every listed start from which w replays. An equation with a replay includes that the replay is defined, and an expression start(i) includes that the position i is listed.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs. The module on weighted clock estimation through a fixed length states a criterion of the same form over Mathlib.")),
                Law("archive-clock-horizon-radius", "horizon_radius_iff", "The criterion for archives of bounded length",
                    All(Vars(h, r), Same(C("decoder", h, r), All(Vars(i, j, w, a, b), If(And(Le(C("length", w), h), Eq(left, a), Eq(right, b)), Le(Minus(a, b), Times(D(2), r)))))),
                    "The positions i and j are arbitrary, so the condition bounds the difference in both directions. The theorem assumes nothing about the comparison of readings, and the states, actions and readings may form infinite types. An estimate for a replayed archive is the least cost plus r.",
                    "This is Omega.Computability.archive_decoder_through_iff."),
                Law("archive-clock-estimate-defined", "estimate_returned_iff_replay_exists", "When one archive has an estimate",
                    All(w, Same(Some(a, Eq(C("approximate", w), a)), Some(Vars(i, b), Eq(left, b)))),
                    "The computed value approximate(w) is undefined or a pair a of an integer estimate and a radius, as in the module on the uniform error of an archive clock. That module shows that a returned estimate is optimal. The theorem here says that an estimate is returned exactly for the archives that replay from some listed start.",
                    "This is Omega.Computability.approximateArchiveClock_some_iff."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Some(Formula variables, Formula body) => Grp(Seq(Open, Exists, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);
    private static Formula Minus(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Times(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
