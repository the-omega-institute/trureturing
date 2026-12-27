using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class DeterminantErrorBoundsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/LinearAlgebra/Matrix/DeterminantErrorBounds";

    public DocumentDefinition Create()
    {
        Formula ve = F.Id("e");
        Formula vm = F.Id("m");
        Formula vs = F.Id("s");
        Formula vt = F.Id("t");
        return DocumentDefinition.Create(ScribeNode.Create(
            "An error matrix changes an integer determinant by at most the product of the column bounds with errors minus the product without them.",
            H("The change of a determinant under errors in all entries"),
            Blocks(
                Paragraph(Text("Let m and e be n by n arrays of integers. col(m, j) is the sum of the absolute values of the entries in column j of m, det(m) is the determinant, and prod(f) is the product of f(j) over j < n. columns(m, s) says that col(m, j) is at most s(j) for every j.")),
                Paragraph(Text("Both sides of the bound have the same degree in the entries, so a rational matrix is covered after clearing a common denominator. The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("determinant-error-bound", "determinant_error_bound", "A bound with all mixed terms",
                    All(Vars(vm, ve, vs, vt), If(And(C("columns", vm, vs), C("columns", ve, vt)),
                        And(Le(Abs(C("det", vm)), C("prod", vs)), Le(Abs(Minus(C("det", Plus(vm, ve)),
                        C("det", vm))), Minus(C("prod", Plus(vs, vt)), C("prod", vs)))))),
                    "The difference of the two products contains all mixed terms of the errors.",
                    "This is Omega.Determinant.det_perturbation_of_le."),
                Law("determinant-nonzero-of-error-bound", "determinant_nonzero_of_error_bound", "A certificate that a determinant is not zero",
                    All(Vars(vm, ve, vs, vt), If(And(C("columns", vm, vs), C("columns", ve, vt),
                        Lt(Minus(C("prod", Plus(vs, vt)), C("prod", vs)), Abs(C("det", vm)))),
                        Ne(C("det", Plus(vm, ve)), D(0)))),
                    "The statement holds for every error array within the bounds.",
                    "This is Omega.Determinant.det_ne_zero_of_perturbation."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Ne(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.NotEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Minus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Abs(Formula body) => new Formula.Absolute(body);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
