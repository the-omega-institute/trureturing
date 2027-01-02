using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis.IntervalStreams;

internal sealed class EffectiveNumbersDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analysis/IntervalStreams/EffectiveNumbers";

    public DocumentDefinition Create()
    {
        Formula va = F.Id("a");
        Formula vb = F.Id("b");
        Formula vc = F.Id("c");
        Formula vk = F.Id("k");
        Formula vn = F.Id("n");
        Formula vp = F.Id("p");
        Formula vprimitive = F.Id("primitive");
        Formula vq = F.Id("q");
        Formula vrecursive = F.Id("recursive");
        Formula vx = F.Id("x");
        Formula vzeros = F.Id("zeros");
        Formula vC = F.Id("C");
        Formula vD = F.Id("D");
        Formula vF = F.Id("F");
        Formula vI = F.Id("I");
        Formula vJ = F.Id("J");
        Formula vM = F.Id("M");
        Formula vN = F.Id("N");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Zeros of rational polynomials and quadratic irrational numbers have effective interval machines, no computable list contains all effective numbers, and recursive machines give more numbers than primitive recursive ones.",
            H("Numbers given by effective machines"),
            Blocks(
                Paragraph(Text("A machine emits at every step an interval with rational endpoints and hands over the next state or stops. dyadic(I) says that the intervals I(k) are ordered, nested and at most 2^-k wide. overlap(M, N) says that at every step both machines have stopped or emit overlapping intervals. reads(M, I) says that M never stops and emits I(k) at step k.")),
                Paragraph(Text("The class C is a property of functions on the natural numbers. recursionClosed(C) says that it contains zero, the successor and the two components of a pair and is closed under pairing, composition and recursion, and searchClosed(C) adds least zeros. effective(C, M) says that dyadic holds for the readout of M and that the states have a coding for which the step is computable in C.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("zeros-by-one-program", "zeros_by_one_program", "One program for the zeros of all rational polynomials",
                    All(vC, If(C("recursionClosed", vC), And(C("computable", vC, vzeros),
                    All(Vars(vp, vI), If(C("ordered", vI), And(C("effective", vC, C("root", vp,
                    vI)), If(C("change", vp, vI), And(All(Vars(vk, vJ), If(Eq(C("readout",
                    C("root", vp, vI), vk), vJ), And(C("inside", vJ, vI), C("change", vp, vJ)))),
                    C("effective", vC, C("val", vp, C("root", vp, vI))), C("overlap", C("val", vp,
                    C("root", vp, vI)), C("const", D(0))))))))))),
                    "root(p, I) is the bisection of I for the sign of p, and the function zeros takes the coefficients of p, the interval I and a number k to the interval that root(p, I) emits at step k. change(p, I) says that p has a value at most zero at one end of I and a value at least zero at the other, and inside(J, I) that J lies in I. val(p, M) evaluates p at the machine M in the nested form, and const(0) is the machine that always emits [0, 0].",
                    "These are Omega.IntervalMachine.computable_root, isEffective_root, root_enclosure, isEffective_polynomial and polynomial_root."),
                Law("pell-machines-effective-iff", "pell_machines_effective_iff", "When the quadratic machines are effective",
                    All(vC, If(C("recursionClosed", vC), And(All(Vars(vD, va, vb, vx),
                    C("computableStep", vC, C("quadraticFrom", vD, va, vb, vx))), All(Vars(vD, va,
                    vb, vc), If(And(Eq(Plus(Times(va, va), vc), Times(vD, Times(vb, vb))), Lt(D(0),
                    va), Lt(D(0), vc), Le(D(2), vD)), Same(C("effective", vC, C("quadratic", vD,
                    va, vb)), Le(vc, Times(Times(D(2), va), vb))))), All(Vars(vp, vq), If(Lt(D(0),
                    vq), Same(C("effective", vC, C("pell", vp, vq)), And(Le(Times(vp, vp),
                    Plus(Times(D(2), Times(vq, vq)), Times(vq, Plus(vp, vq)))), Le(Times(D(2),
                    Times(vq, vq)), Plus(Times(vp, vp), Times(vq, Plus(vp, vq))))))))))),
                    "Each machine emits the interval between its state p/q and the next fraction. quadraticFrom(D, a, b, x) starts with the fraction x and multiplies p + q r by a + b r, where r is a square root of D, and quadratic(D, a, b) is this machine for x = a/b. computableStep(C, M) says that the states of M have a coding for which the step is computable in C, so the conditions concern only the nesting and the width 2^-k. pell(p, q) has the start p/q and the next fraction (p + 2q)/(p + q).",
                    "These are Omega.IntervalMachine.effective_quadratic, isEffective_quadratic_iff and isEffective_pell_iff."),
                Law("number-outside-effective-list", "number_outside_effective_list", "No computable list contains all effective numbers",
                    All(Vars(vC, vF), If(And(C("recursionClosed", vC), C("computable", vC, vF)),
                    Some(vN, And(C("effective", vC, vN), All(Vars(vn, vM), If(And(C("dyadic", vM),
                    C("reads", vM, C("F", vn))), Not(C("overlap", vN, vM)))))))),
                    "F is a family of sequences of intervals, and computable(C, F) says that the interval F(n, k) is computable from n and k together. The machine M has states of any type and need not be effective.",
                    "This is Omega.IntervalMachine.exists_isEffective_overlaps_none."),
                Law("recursive-number-without-primitive-recursive-machine", "recursive_number_without_primitive_recursive_machine", "Recursive machines reach more numbers",
                    And(All(vM, If(C("effective", vprimitive, vM), C("effective", vrecursive,
                    vM))), Some(vN, And(C("effective", vrecursive, vN), All(vM, If(C("effective",
                    vprimitive, vM), Not(C("overlap", vN, vM))))))),
                    "recursive and primitive are the classes of recursive and of primitive recursive functions.",
                    "These are Omega.IntervalMachine.IsEffective.mono, applied to Omega.Computability.recursive_of_primitiveRecursive, and Omega.IntervalMachine.exists_recursive_overlaps_no_primitiveRecursive."))));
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
    private static Formula If(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Not(Formula value) => new Formula.Not(value);
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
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
