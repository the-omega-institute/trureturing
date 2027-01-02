using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ObserverMemory.Algorithms.ArchiveClock;

internal sealed class StartCutoffDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/ObserverMemory/Algorithms/ArchiveClock/StartCutoff";

    public DocumentDefinition Create()
    {
        Formula vc = F.Id("c");
        Formula vdecidable = F.Id("decidable");
        Formula vexact = F.Id("exact");
        Formula vj = F.Id("j");
        Formula vk = F.Id("k");
        Formula vn = F.Id("n");
        Formula vtriple = F.Id("triple");
        Formula vw = F.Id("w");
        return DocumentDefinition.Create(ScribeNode.Create(
            "With k allowed starts among n states the shortest ambiguous archive of a clock has length at most 1 + n(n - 1)/2 - k(k - 1)/2, and this length is attained for all k from 2 to n.",
            H("Cutoffs for a known number of starts"),
            Blocks(
                Paragraph(Text("A step takes a state and an action. It is undefined when the action is illegal, and otherwise returns the next state and a reading. Each step has an integer cost. An archive is a finite list of actions, each with a reading. It replays from a state when every action is legal and every reading agrees with the record. An archive is ambiguous when it replays from two allowed starts with different costs, and ambiguous(h) says that some archive of length at most h is ambiguous.")),
                Paragraph(Text("The statement exact says that one function of the archive returns the cost of every successful replay from an allowed start, and decoder(h) says this for archives of length at most h. The step, the costs, the comparison of readings and the list of allowed starts are left out of the notation.")),
                Paragraph(Text("The statement states(n) says that a list of length n contains every state, possibly with repetitions, and chosen(k) that k different states are allowed starts. pairs(n) is n(n - 1)/2, the number of pairs of different states.")),
                Paragraph(Text("The module on exact recovery has the bound n(n - 1)/2 for an unknown number of starts and five actions that attain it.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("decoder-iff-through-start-cutoff", "decoder_iff_through_start_cutoff", "Exact recovery is decided by archives up to the cutoff",
                    All(Vars(vn, vk), If(And(C("states", vn), C("chosen", vk)), Same(vexact,
                    C("decoder", Plus(D(1), Minus(C("pairs", vn), C("pairs", vk))))))),
                    "The actions and readings may form infinite types, and nothing is assumed about the comparison of readings.",
                    "This is Omega.Computability.exact_archive_decoder_iff_through_start_cutoff."),
                Law("decoder-or-ambiguity-within-start-cutoff", "decoder_or_ambiguity_within_start_cutoff", "Exact recovery or an ambiguous archive within the cutoff",
                    All(Vars(vn, vk), If(And(vdecidable, C("states", vn), C("chosen", vk)),
                    Or(vexact, Some(vw, And(C("differs", vw), Le(D(1), C("length", vw)),
                    Le(C("length", vw), Plus(D(1), Minus(C("pairs", vn), C("pairs", vk)))),
                    Not(C("ambiguous", Minus(C("length", vw), D(1))))))))),
                    "The statement decidable says that a finite list contains every action and that Boolean functions decide equality of states and of readings. differs(w) says that w replays from two allowed starts with different costs. The theorem returns one of the two cases, because a search decides which one holds.",
                    "This is Omega.Computability.exact_archive_decoder_or_ambiguity_within_start_cutoff."),
                Law("start-cutoff-attained", "start_cutoff_attained", "The cutoff is attained",
                    All(Vars(vn, vk), If(And(Le(D(2), vk), Le(vk, vn)), And(All(vj, Eq(Times(D(2),
                    C("pairs", vj)), Times(vj, Minus(vj, D(1))))), Some(vc, And(C("exactStates",
                    vc, vn), C("exactStarts", vc, vk), C("ambiguous", vc, Plus(D(1),
                    Minus(C("pairs", vn), C("pairs", vk)))), Not(C("ambiguous", vc,
                    Minus(C("pairs", vn), C("pairs", vk))))))))),
                    "c is a clock with one reading and the seven actions of one type, which does not depend on n and k. exactStates(c, n) says that a list of length n contains every state exactly once, and exactStarts(c, k) that the list of allowed starts has k members without repetition.",
                    "Hence this cutoff is the largest possible length of a shortest ambiguous archive for every n and every k from 2 to n.",
                    "These are Omega.Computability.archiveStatePairBudget_twice and seven_actions_attain_start_cutoff."),
                Law("repeated-starts-do-not-count", "repeated_starts_do_not_count", "The cutoff counts different starts",
                    And(C("ambiguous", vtriple, D(3)), Not(C("ambiguous", vtriple, Plus(D(1),
                    Minus(C("pairs", D(3)), C("pairs", D(3))))))),
                    "triple is a clock with the three states 0, 1 and 2 whose starts are listed as 0, 0 and 1. Only two of the three listed starts are different.",
                    "This is Omega.Computability.repeated_start_exceeds_start_cutoff."),
                Law("two-total-actions-attain-pair-bound", "two_total_actions_attain_pair_bound", "Two actions that are legal everywhere attain the bound for all pairs",
                    All(vn, If(Le(D(2), vn), Some(vc, And(C("permutes", vc), C("exactStates", vc,
                    vn), C("ambiguous", vc, C("pairs", vn)), Not(C("ambiguous", vc,
                    Minus(C("pairs", vn), D(1)))))))),
                    "c is a clock with two actions, and permutes(c) says that each of them is legal in every state and permutes the states. The readings are natural numbers and may depend on the state.",
                    "This is Omega.Computability.two_total_actions_attain_pair_budget."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Or(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Or, right);
    private static Formula If(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Not(Formula value) => new Formula.Not(value);
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Minus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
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
