using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AutomataCircuits;

internal sealed class PointedMachineReadoutsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/AutomataCircuits/PointedMachineReadouts";

    public DocumentDefinition Create()
    {
        Formula vB = F.Id("B");
        Formula vE = F.Id("E");
        Formula vM = F.Id("M");
        Formula vN = F.Id("N");
        Formula vR = F.Id("R");
        Formula vc = F.Id("c");
        Formula vequality = F.Id("equality");
        Formula vf = F.Id("f");
        Formula vg = F.Id("g");
        Formula vk = F.Id("k");
        Formula vm = F.Id("m");
        Formula vnone = F.Id("none");
        Formula vp = F.Id("p");
        Formula vq = F.Id("q");
        Formula vr = F.Id("r");
        Formula vs = F.Id("s");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Every sequence is the readout of a machine with explicit states, and two machines have equal readouts exactly when some relation between their states contains the two start states, holds only between states with equal items, and is kept by both steps.",
            H("Machines with explicit states and their readouts"),
            Blocks(
                Paragraph(Text("A machine M has a start state start(M) and a step. In the state s it emits the item out(M, s) and either stops or moves to the state next(M, s). The item with number k is read(M, k), and read(M, k) = none if the machine has stopped before. reads(M, f) says that read(M, k) = f(k) for every k, and never(M) that the machine never stops.")),
                Paragraph(Text("Sequences are compared at every index. from(M, s) is the machine with the same steps and the start s, and skip(m, M) the machine started in the state reached after m steps.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("sequences-are-readouts", "sequences_are_readouts", "Every sequence is the readout of a machine",
                    And(All(vf, C("reads", C("machine", vf), vf)), All(vM, And(Same(C("never", vM),
                        Some(vf, C("reads", vM, vf))), All(Vars(vf, vg), If(And(C("reads", vM, vf),
                        C("reads", vM, vg)), All(vk, Eq(C("f", vk), C("g", vk)))))))),
                    "machine(f) has the natural numbers as states and emits f(k) in the state k. The theorem does not say that f is computable.",
                    "These are Omega.Machine.reads_ofStream, productive_iff_reads and reads_unique."),
                Law("readout-iff-no-item-after-missing", "readout_iff_no_item_after_missing", "Which sequences with missing items are readouts",
                    And(All(vr, Same(Some(vM, All(vk, Eq(C("read", vM, vk), C("r", vk)))),
                        And(Ne(C("r", D(0)), vnone), All(vk, If(Eq(C("r", vk), vnone), Eq(C("r",
                        Plus(vk, D(1))), vnone)))))), All(vM, Some(vN, All(vk, Eq(C("read", vN, vk),
                        C("read", vM, vk)))))),
                    "The machines M in the first clause and N in the last one have the natural numbers as states.",
                    "These are Omega.Machine.exists_readout_iff and exists_natural_machine."),
                Law("agreement-iff-simulation", "agreement_iff_simulation", "Agreement of two machines",
                    And(All(Vars(vE, vM, vN), Same(C("agree", vE, vM, vN), Some(vR, C("simulation",
                        vE, vM, vN, vR)))), All(Vars(vM, vN), Same(C("agree", vequality, vM, vN),
                        All(vk, Eq(C("read", vM, vk), C("read", vN, vk)))))),
                    "agree(E, M, N) says that at every index both machines have stopped, or both have items related by E. simulation(E, M, N, R) says that R relates the starts, that related states emit items related by E, and that both stop or move to related states.",
                    "These are Omega.Machine.agree_iff_simulation and agree_eq_iff."),
                Law("readout-is-only-unfolding", "readout_is_only_unfolding", "The readout is the only unfolding",
                    All(vM, And(All(vp, Same(C("unfolds", vM, vp), All(Vars(vs, vk), Eq(C("p", vs,
                        vk), C("read", C("from", vM, vs), vk))))), All(Vars(vp, vq),
                        If(And(C("unfoldsForever", vM, vp), C("unfoldsForever", vM, vq)), All(vs,
                        If(C("never", C("from", vM, vs)), All(vk, Eq(C("p", vs, vk), C("q", vs,
                        vk))))))))),
                    "unfolds(M, p) says that p(s, 0) is the item of s and that p(s, k + 1) is p(t, k) for the next state t, or none if there is no next state. unfoldsForever is the version for items without none. The theorem gives equal values at every index and does not claim an equality of functions.",
                    "These are Omega.Machine.unfolds_iff and unfoldsForever_unique."),
                Law("pair-machine-readout", "pair_machine_readout", "The pair of two machines",
                    All(Vars(vc, vM, vN), And(All(vk, Eq(C("read", C("pair", vc, vM, vN), vk),
                        C("both", vc, C("read", vM, vk), C("read", vN, vk)))), Same(C("never",
                        C("pair", vc, vM, vN)), And(C("never", vM), C("never", vN))))),
                    "both(c, x, y) is c applied to two items, and none if one of them is missing.",
                    "These are Omega.Machine.readout_pair and productive_pair_iff."),
                Law("later-start-and-chosen-indices", "later_start_and_chosen_indices", "Later starts and chosen indices",
                    All(vM, And(All(vm, If(Ne(C("read", vM, vm), vnone), All(vk, Eq(C("read",
                        C("skip", vm, vM), vk), C("read", vM, Plus(vk, vm)))))), All(vf,
                        If(And(C("monotone", vf), Ne(C("read", vM, C("f", D(0))), vnone)), All(vk,
                        Eq(C("read", C("resample", vf, vM), vk), C("read", vM, C("f", vk)))))))),
                    "resample(f, M) starts at the index f(0) and makes f(k + 1) - f(k) steps for each of its own.",
                    "These are Omega.Machine.readout_skip and readout_resample."),
                Law("repeated-division-readout", "repeated_division_readout", "Repeated division as a machine",
                    All(vB, And(If(Le(D(2), vB), All(Vars(vN, vk), And(If(Lt(vk, C("max", D(1),
                        C("digits", vB, vN))), Eq(C("read", C("division", vB, vN), vk), C("digit", vB,
                        vN, vk))), If(Le(C("max", D(1), C("digits", vB, vN)), vk), Eq(C("read",
                        C("division", vB, vN), vk), vnone))))), Same(All(vN, Some(vk, Eq(C("read",
                        C("division", vB, vN), vk), vnone))), Ne(vB, D(1))))),
                    "division(B, N) emits the remainder of the state modulo B and hands over the quotient until this is zero. digits(B, N) is the number of digits of N in base B and digit(B, N, k) the digit with index k. For N = 0 one item zero is emitted.",
                    "These are Omega.Machine.readout_division and division_stops_iff."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Ne(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.NotEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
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
