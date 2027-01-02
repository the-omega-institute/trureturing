using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis.IntervalStreams;

internal sealed class EffectiveIntervalMachinesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analysis/IntervalStreams/EffectiveIntervalMachines";

    public DocumentDefinition Create()
    {
        Formula vf = F.Id("f");
        Formula vk = F.Id("k");
        Formula vn = F.Id("n");
        Formula vp = F.Id("p");
        Formula vr = F.Id("r");
        Formula vs = F.Id("s");
        Formula vt = F.Id("t");
        Formula vu = F.Id("u");
        Formula vC = F.Id("C");
        Formula vI = F.Id("I");
        Formula vM = F.Id("M");
        Formula vN = F.Id("N");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Machines with a computable step that emit nested rational intervals of width at most 2^-k at step k: their readouts, their arithmetic, values of polynomials, inverses away from zero and rates found by search.",
            H("Effective machines that emit intervals"),
            Blocks(
                Paragraph(Text("A machine emits at every step an interval with rational endpoints and hands over the next state or stops. dyadic(I) says that the intervals I(k) are ordered, nested and at most 2^-k wide. overlap(M, N) says that at every step both machines have stopped or emit overlapping intervals. reads(M, I) says that M never stops and emits I(k) at step k.")),
                Paragraph(Text("The class C is a property of functions on the natural numbers. recursionClosed(C) says that it contains zero, the successor and the two components of a pair and is closed under pairing, composition and recursion, and searchClosed(C) adds least zeros. effective(C, M) says that dyadic holds for the readout of M and that the states have a coding for which the step is computable in C.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("effective-streams-iff", "effective_streams_iff", "The readouts of effective interval machines",
                    All(Vars(vC, vI), If(C("recursionClosed", vC), Same(Some(vM, And(C("effective",
                    vC, vM), C("reads", vM, vI))), And(C("computable", vC, vI), C("dyadic",
                    vI))))),
                    "computable(C, I) says that a function of C computes the code of the interval I(k) from k.",
                    "This is Omega.IntervalMachine.exists_isEffective_reads_iff."),
                Law("effective-arithmetic", "effective_arithmetic", "Effective machines are closed under arithmetic",
                    All(vC, If(C("recursionClosed", vC), And(All(vr, C("effective", vC, C("const",
                    vr))), All(Vars(vM, vN), If(And(C("effective", vC, vM), C("effective", vC,
                    vN)), And(C("effective", vC, C("neg", vM)), C("effective", vC, C("sum", vM,
                    vN)), C("effective", vC, C("prod", C("level", vM), C("level", vN), vM, vN)),
                    All(Vars(vs, vt), If(And(Le(C("mag", C("readout", vM, Plus(vt, D(1)))),
                    Pow(D(2), vs)), Le(C("mag", C("readout", vN, Plus(vs, D(1)))), Pow(D(2), vt))),
                    C("effective", vC, C("prod", vs, vt, vM, vN)))))))))),
                    "const(r) emits the interval [r, r] at every step. level(M) is a number computed from the first interval of M. prod(s, t, M, N) starts M after t + 1 and N after s + 1 steps, and mag(J) is the greater absolute value of the two endpoints of J.",
                    "These are Omega.IntervalMachine.isEffective_const, isEffective_neg, isEffective_add, isEffective_mul_magnitudeLevel and isEffective_mul."),
                Law("effective-polynomial", "effective_polynomial", "Values of polynomials at effective machines",
                    All(Vars(vC, vp, vM), If(C("recursionClosed", vC), And(If(C("effective", vC,
                    vM), C("effective", vC, C("val", vp, vM))), All(Vars(vI, vk), If(C("reads", vM,
                    vI), Eq(C("readout", C("val", vp, vM), vk), C("horner", vp, C("I", Plus(vk,
                    C("late", vp, vM)))))))))),
                    "p is a polynomial with rational coefficients, and horner(p, J) is its value at the interval J, computed in the nested form. late(p, M) is a number computed from p and the first interval of M. val(p, M) starts M after late(p, M) steps and emits the values of p at its intervals.",
                    "These are Omega.IntervalMachine.isEffective_polynomial and reads_polynomial."),
                Law("effective-inverse", "effective_inverse", "Inverses of effective machines away from zero",
                    All(Vars(vC, vM, vn), If(And(C("recursionClosed", vC), C("effective", vC, vM)),
                    And(If(C("avoidsZero", C("readout", vM, vn)), Some(vN, And(C("effective", vC,
                    vN), All(Vars(vs, vu), C("overlap", C("prod", vs, vu, vM, vN), C("const",
                    D(1))))))), All(vt, If(C("far", vn, vt, vM), And(C("effective", vC, C("inv",
                    vn, vt, vM)), All(Vars(vs, vu), C("overlap", C("prod", vs, vu, vM, C("inv", vn,
                    vt, vM)), C("const", D(1)))))))))),
                    "avoidsZero(J) says that both ends of J are positive, or both negative. far(n, t, M) says that at step n the lower end is at least 2^-t or the upper end at most -2^-t. inv(n, t, M) starts M after max(n, 2t) steps and emits inverted intervals.",
                    "These are Omega.IntervalMachine.exists_isEffective_inverse, isEffective_inv and overlap_mul_inv."),
                Law("effective-rate-by-search", "effective_rate_by_search", "A search replaces a given modulus",
                    All(Vars(vC, vM, vI), If(And(C("searchClosed", vC), C("computableStep", vC,
                    vM), C("reads", vM, vI), C("ordered", vI), C("nested", vI), All(vk, Some(vn,
                    Le(C("width", C("I", vn)), Pow(D(2), Neg(vk)))))), Some(vf, And(C("in", vf,
                    vC), C("effective", vC, C("resample", vf, vM)), C("overlap", C("resample", vf,
                    vM), vM))))),
                    "computableStep(C, M) says that the states of M have a coding for which the step is computable in C. resample(f, M) emits at step k what M emits at step f(k). No rate of convergence is given for M. The statement needs a class closed under search, as the recursive functions are.",
                    "This is Omega.IntervalMachine.exists_isEffective_resample."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Neg(Formula value) => new Formula.Negate(value);
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Pow(Formula left, Formula right) => new Formula.Power(left, right);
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
