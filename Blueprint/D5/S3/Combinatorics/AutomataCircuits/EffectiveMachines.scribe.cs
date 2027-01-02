using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AutomataCircuits;

internal sealed class EffectiveMachinesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/AutomataCircuits/EffectiveMachines";

    public DocumentDefinition Create()
    {
        Formula ve = F.Id("e");
        Formula vevaluation = F.Id("evaluation");
        Formula vf = F.Id("f");
        Formula vk = F.Id("k");
        Formula vmissing = F.Id("missing");
        Formula vn = F.Id("n");
        Formula vr = F.Id("r");
        Formula vx = F.Id("x");
        Formula vC = F.Id("C");
        Formula vM = F.Id("M");
        return DocumentDefinition.Create(ScribeNode.Create(
            "The least classes of functions closed under recursion and under search, their agreement with the usual definitions, and the sequences that machines with a computable step read out.",
            H("Computable functions and effective machines"),
            Blocks(
                Paragraph(Text("The functions take natural numbers to natural numbers, and a pair is passed as one number. recursionClosed(C) says that the class C contains zero, the successor and the two components of a pair and is closed under pairing, composition and recursion. searchClosed(C) adds the least zero m(a) of g(a, m) for every g of the class that has a zero for each a. primitive and recursive are the two inductively defined classes.")),
                Paragraph(Text("That the class recursive contains exactly the functions computed by Turing machines is not proved here.")),
                Paragraph(Text("A machine has a start and a step, which emits an item and hands over the next state or stops. Its readout at k is the item emitted at step k, and it is missing after the machine has stopped.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("least-closed-classes", "least_closed_classes", "The two classes are the least closed ones",
                    All(vf, And(Same(C("primitive", vf), All(vC, If(C("recursionClosed", vC),
                    C("in", vf, vC)))), Same(C("recursive", vf), All(vC, If(C("searchClosed", vC),
                    C("in", vf, vC)))))),
                    "The statement in(f, C) says that f belongs to the class C, where a class is a property of functions and functions are compared by their values.",
                    "These are Omega.Computability.primitiveRecursive_iff and recursive_iff."),
                Law("usual-definitions-agree", "usual_definitions_agree", "Agreement with the usual definitions",
                    And(All(vf, And(Same(C("primitive", vf), C("primitiveIn", D(1), C("unary",
                    vf))), Same(C("recursive", vf), C("recursiveIn", D(1), C("unary", vf))))),
                    All(Vars(vn, vf), And(Same(C("primitiveIn", vn, vf), And(C("primitive",
                    C("coded", vn, vf)), C("extensional", vf))), Same(C("recursiveIn", vn, vf),
                    And(C("recursive", C("coded", vn, vf)), C("extensional", vf)))))),
                    "primitiveIn(n) and recursiveIn(n) are the classes of functions of n variables given by zero, successor, projections, composition and primitive recursion, and for the second class by minimization of functions that have a zero for all arguments. unary(f) is f as a function of one variable. coded(n, f) sends a number c to the value of f at the first n entries of the list with the number c. extensional(f) says that f depends only on the values of its arguments.",
                    "These are Omega.Computability.primitiveRecursive_iff_one, recursive_iff_one, primitiveRecursiveIn_iff and recursiveIn_iff."),
                Law("evaluation-separates-classes", "evaluation_separates_classes", "Evaluation of programs is recursive and not primitive recursive",
                    And(All(vf, If(C("primitive", vf), C("recursive", vf))), All(vf,
                    Same(C("primitive", vf), Some(ve, All(vx, Eq(C("program", ve, vx), C("f",
                    vx)))))), C("recursive", vevaluation), Not(C("primitive", vevaluation))),
                    "program(e, x) is the value at x of the program with the number e. The programs are built from zero, successor, the two components of a pair, pairing, composition and recursion. The function evaluation takes the number of a pair (e, x) to program(e, x).",
                    "These are Omega.Computability.recursive_of_primitiveRecursive, Program.primitiveRecursive_iff_exists_program, Program.recursive_value and Program.not_primitiveRecursive_value."),
                Law("effective-readouts-iff", "effective_readouts_iff", "The readouts of effective machines",
                    All(Vars(vC, vr), If(C("recursionClosed", vC), Same(Some(vM, And(C("effective",
                    vC, vM), All(vk, Eq(C("readout", vM, vk), C("r", vk))))), And(C("computable",
                    vC, vr), Not(Eq(C("r", D(0)), vmissing)), All(vk, If(Eq(C("r", vk), vmissing),
                    Eq(C("r", Plus(vk, D(1))), vmissing))))))),
                    "The sequence r has items or the value missing. computable(C, r) says that a function of C computes the code of r(k) from k. effective(C, M) says that the states of M have a coding for which the step is computable in C.",
                    "This is Omega.Machine.exists_effective_readout_iff."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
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
