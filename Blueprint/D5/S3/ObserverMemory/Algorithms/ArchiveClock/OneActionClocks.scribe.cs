using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ObserverMemory.Algorithms.ArchiveClock;

internal sealed class OneActionClocksDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/ObserverMemory/Algorithms/ArchiveClock/OneActionClocks";

    public DocumentDefinition Create()
    {
        Formula vblur = F.Id("blur");
        Formula vc = F.Id("c");
        Formula vequalReadings = F.Id("equalReadings");
        Formula vexact = F.Id("exact");
        Formula vh = F.Id("h");
        Formula vk = F.Id("k");
        Formula vn = F.Id("n");
        Formula voneAction = F.Id("oneAction");
        Formula vx = F.Id("x");
        Formula vy = F.Id("y");
        return DocumentDefinition.Create(ScribeNode.Create(
            "With one action, readings compared by equality and k allowed starts among n states, some archive of length at most n - k + 1 is ambiguous if any archive is, and this length is attained for all k from 2 to n.",
            H("Archive clocks with one action"),
            Blocks(
                Paragraph(Text("A step takes a state and an action. It is undefined when the action is illegal, and otherwise returns the next state and a reading. Each step has an integer cost. An archive is a finite list of actions, each with a reading. It replays from a state when every action is legal and every reading agrees with the record. An archive is ambiguous when it replays from two allowed starts with different costs, and ambiguous(h) says that some archive of length at most h is ambiguous.")),
                Paragraph(Text("The statement exact says that one function of the archive returns the cost of every successful replay from an allowed start, and decoder(h) says this for archives of length at most h. The step, the costs, the comparison of readings and the list of allowed starts are left out of the notation.")),
                Paragraph(Text("The statement states(n) says that a list of length n contains every state, possibly with repetitions, and chosen(k) that k different states are allowed starts. With one action an archive of length h is the list of the h readings along one orbit.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("given-starts-disagree-early", "given_starts_disagree_early", "Two given states disagree early",
                    All(Vars(vn, vx, vy, vh), If(And(voneAction, C("states", vn),
                    C("ambiguousPair", vx, vy, vh)), C("ambiguousPair", vx, vy, Minus(vn, D(1))))),
                    "The statement oneAction says that any two actions are equal; the action may be illegal in some states. ambiguousPair(x, y, h) says that some archive of length at most h replays from x and from y with different costs. Nothing is assumed about the comparison of readings.",
                    "This is Omega.Computability.one_action_ambiguity_within."),
                Law("decoder-iff-through-start-cutoff", "decoder_iff_through_start_cutoff", "Exact recovery with one action is decided by short archives",
                    All(Vars(vn, vk), If(And(voneAction, vequalReadings, C("states", vn),
                    C("chosen", vk)), And(Same(vexact, C("decoder", Plus(D(1), Minus(vn, vk)))),
                    All(vh, If(C("ambiguous", vh), C("ambiguous", Plus(D(1), Minus(vn, vk)))))))),
                    "The statement equalReadings says that the comparison of readings decides equality.",
                    "These are Omega.Computability.one_action_exact_decoder_iff_through_start_cutoff and one_action_allowed_ambiguity_within_start_cutoff."),
                Law("start-cutoff-attained", "start_cutoff_attained", "The length n - k + 1 is attained",
                    All(Vars(vn, vk), If(And(Le(D(2), vk), Le(vk, vn)), Some(vc,
                    And(C("exactStates", vc, vn), C("exactStarts", vc, vk), C("ambiguous", vc,
                    Plus(D(1), Minus(vn, vk))), Not(C("ambiguous", vc, Minus(vn, vk))))))),
                    "c is a clock with one action, which is legal in every state, and a constant reading. exactStates(c, n) says that a list of length n contains every state exactly once, and exactStarts(c, k) that the list of allowed starts has k members without repetition. For k = 2 the length is n - 1, the bound for two given states.",
                    "This is Omega.Computability.one_action_attains_start_cutoff."),
                Law("equal-readings-needed", "equal_readings_needed", "The comparison of readings must decide equality",
                    And(C("states", vblur, D(4)), C("chosen", vblur, D(3)), C("ambiguous", vblur,
                    D(3)), Not(C("ambiguous", vblur, Plus(D(1), Minus(D(4), D(3)))))),
                    "blur is a clock with one action, legal everywhere, four states and three different allowed starts, in which a missing reading agrees with every recorded one.",
                    "This is Omega.Computability.one_action_start_cutoff_needs_equal_readings."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Not(Formula value) => new Formula.Not(value);
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Minus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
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
