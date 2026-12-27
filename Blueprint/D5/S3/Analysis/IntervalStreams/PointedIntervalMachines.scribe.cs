using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis.IntervalStreams;

internal sealed class PointedIntervalMachinesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analysis/IntervalStreams/PointedIntervalMachines";

    public DocumentDefinition Create()
    {
        Formula vD = F.Id("D");
        Formula vI = F.Id("I");
        Formula vJ = F.Id("J");
        Formula vK = F.Id("K");
        Formula vM = F.Id("M");
        Formula vN = F.Id("N");
        Formula vS = F.Id("S");
        Formula vX = F.Id("X");
        Formula vY = F.Id("Y");
        Formula va = F.Id("a");
        Formula vb = F.Id("b");
        Formula vc = F.Id("c");
        Formula vk = F.Id("k");
        Formula vl = F.Id("l");
        Formula vm = F.Id("m");
        Formula vn = F.Id("n");
        Formula vone = F.Id("one");
        Formula vp = F.Id("p");
        Formula vq = F.Id("q");
        Formula vs = F.Id("s");
        Formula vt = F.Id("t");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Machines that emit nested rational intervals of width at most 2^-k at step k are closed under sums, products and inverses away from zero, and these respect overlap at every step.",
            H("Arithmetic on machines that emit intervals"),
            Blocks(
                Paragraph(Text("A machine M emits at every step an interval with rational endpoints and hands over the next state or stops. dyadic(M) says that the machine never stops and that its intervals are ordered, nested and at most 2^-k wide at step k. overlap(M, N) says that at every step both machines have stopped or emit overlapping intervals.")),
                Paragraph(Text("sum(M, N) starts both machines one step later. prod(s, t, M, N) starts M after t + 1 and N after s + 1 steps. inv(n, t, M) starts M after max(n, 2t) steps and emits inverted intervals. item(M, k) is the interval emitted at step k, and mag(I) is the greater absolute value of the two endpoints of I.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("class-depends-on-reached-states", "class_depends_on_reached_states", "The class depends on the reached states only",
                    And(All(vI, Same(C("dyadic", C("machine", vI)), C("dyadicSequence", vI))),
                        All(vM, Same(C("dyadic", vM), All(Vars(vk, vs), If(Eq(C("state", vM, vk), vs),
                        And(C("ordered", C("out", vM, vs)), Le(C("width", C("out", vM, vs)), Frac(D(1),
                        Pow(D(2), vk))), Some(vt, And(Eq(C("next", vM, vs), vt), C("inside", C("out",
                        vM, vt), C("out", vM, vs)))))))))),
                    "dyadicSequence(I) is the condition on a sequence, and state(M, k) is the state after k steps.",
                    "These are Omega.IntervalMachine.isDyadic_ofStream_iff and isDyadic_iff_orbit."),
                Law("overlap-is-equivalence", "overlap_is_equivalence", "Overlap is an equivalence on the class",
                    All(Vars(vM, vN, vK), If(And(C("dyadic", vM), C("dyadic", vN), C("dyadic",
                        vK)), And(C("overlap", vM, vM), If(C("overlap", vM, vN), C("overlap", vN, vM)),
                        If(And(C("overlap", vM, vN), C("overlap", vN, vK)), C("overlap", vM, vK))))),
                    "Transitivity uses that the widths of N tend to zero. It fails for wide intervals.",
                    "These are Omega.IntervalMachine.overlap_refl, overlap_symm and overlap_trans."),
                Law("sum-machine", "sum_machine", "The sum of two machines",
                    All(Vars(vM, vN, vX, vY), And(If(And(C("dyadic", vM), C("dyadic", vN)),
                        C("dyadic", C("sum", vM, vN))), If(And(C("overlap", vM, vX), C("overlap", vN,
                        vY)), C("overlap", C("sum", vM, vN), C("sum", vX, vY))))),
                    "One extra step for both machines is enough.",
                    "These are Omega.IntervalMachine.isDyadic_add and overlap_add."),
                Law("product-machine", "product_machine", "The product of two machines",
                    All(Vars(vM, vN, vX, vY), And(All(Vars(vs, vt), If(And(C("dyadic", vM),
                        C("dyadic", vN), Le(C("mag", C("item", vM, Plus(vt, D(1)))), Pow(D(2), vs)),
                        Le(C("mag", C("item", vN, Plus(vs, D(1)))), Pow(D(2), vt))), C("dyadic",
                        C("prod", vs, vt, vM, vN)))), If(And(C("dyadic", vM), C("dyadic", vN)),
                        C("dyadic", C("prod", C("level", vM), C("level", vN), vM, vN))), All(Vars(vs,
                        vt, va, vb), If(And(C("nested", vM), C("nested", vX), C("nested", vN),
                        C("nested", vY), C("overlap", vM, vX), C("overlap", vN, vY)), C("overlap",
                        C("prod", vs, vt, vM, vN), C("prod", va, vb, vX, vY)))))),
                    "level(M) is a number computed from the first interval of M. nested(M) says that M never stops and that each of its intervals contains all later ones. The two ends need not be in order.",
                    "These are Omega.IntervalMachine.isDyadic_mul, isDyadic_mul_magnitudeLevel and overlap_mul."),
                Law("inverse-machine", "inverse_machine", "The inverse of a machine away from zero",
                    All(Vars(vM, vN), If(And(C("dyadic", vM), C("dyadic", vN)), And(All(Vars(vn,
                        vt), If(C("far", vn, vt, vM), And(C("dyadic", C("inv", vn, vt, vM)),
                        C("avoidsZero", C("inv", vn, vt, vM)), All(Vars(va, vb), C("overlap", C("prod",
                        va, vb, vM, C("inv", vn, vt, vM)), vone))))), All(vn, If(C("avoidsZeroAt", vM,
                        vn), C("far", vn, C("gap", vn, vM), vM))), All(Vars(vn, vt, va, vb),
                        If(And(C("far", vn, vt, vM), C("far", va, vb, vN), C("overlap", vM, vN)),
                        C("overlap", C("inv", vn, vt, vM), C("inv", va, vb, vN))))))),
                    "avoidsZeroAt(M, n) says that both ends of the interval at step n are positive, or both negative. avoidsZero(M) says this for every step. gap(n, M) is computed from its denominators. far(n, t, M) says that the lower end is at least 2^-t or the upper end at most -2^-t, and one is the machine with the constant interval [1, 1].",
                    "These are Omega.IntervalMachine.isDyadic_inv, isDyadic_inv_gapLevel, overlap_inv and overlap_mul_inv."),
                Law("reindexed-machine", "reindexed_machine", "Reading a machine at later steps",
                    All(Vars(vM, vI, vm), If(And(C("reads", vM, vI), C("ordered", vI), C("nested",
                        vI), C("modulus", vm, vI)), C("dyadic", C("resample", C("level", vm), vM)))),
                    "modulus(m, I) says that for every rational e > 0 the width of I(k) is at most e from level m(e) on, and level(m) sends k to the greatest of the numbers j and m(2^-j) with j at most k.",
                    "This is Omega.IntervalMachine.isDyadic_resample."),
                Law("finite-state-sequences-are-machine-readouts", "finite_state_sequences_are_machine_readouts", "Finite machines and finite-state sequences",
                    All(Vars(vI, vn), Same(C("generated", vI, vn), Some(Vars(vS, vl, vM, vJ),
                        And(Le(C("length", vl), vn), All(vs, C("member", vs, vl)), C("reads", vM, vJ),
                        C("same", vI, vJ))))),
                    "generated(I, n) says that there are at most n states, a map from states to states, a start and an interval for each state, and that the intervals along the orbit of the start equal those of I, where equality compares the two ends as rational numbers.",
                    "This is Omega.IntervalMachine.generatedBy_iff_machine."),
                Law("quadratic-machine-starts", "quadratic_machine_starts", "Which starts give a machine of the class",
                    And(All(Vars(vD, va, vb, vc), If(And(Eq(Plus(Times(va, va), vc),
                        Times(Times(vD, vb), vb)), Lt(D(0), va), Lt(D(0), vc), Le(D(2), vD)),
                        Same(C("dyadic", C("quadratic", vD, va, vb)), Le(vc, Times(Times(D(2), va),
                        vb))))), All(Vars(vp, vq), If(Lt(D(0), vq), Same(C("dyadic", C("pell", vp,
                        vq)), And(Le(Times(vp, vp), Plus(Times(Times(D(2), vq), vq), Times(vq, Plus(vp,
                        vq)))), Le(Times(Times(D(2), vq), vq), Plus(Times(vp, vp), Times(vq, Plus(vp,
                        vq))))))))),
                    "Each machine emits the interval between its state p/q and the next fraction, which it hands over. quadratic(D, a, b) starts with a/b, and its next fraction comes from the product of p + q r and a + b r, where r is a square root of D. pell(p, q) has the start p/q and the next fraction (p + 2q)/(p + q).",
                    "These are Omega.IntervalMachine.isDyadic_quadratic_iff and isDyadic_pell_iff."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Pow(Formula left, Formula right) => new Formula.Power(left, right);
    private static Formula Frac(Formula top, Formula bottom) => new Formula.Fraction(top, bottom);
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
