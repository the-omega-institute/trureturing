using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.RationalSpectra;

internal sealed class RealEigenvaluesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/LinearAlgebra/RationalSpectra/RealEigenvalues";

    public DocumentDefinition Create()
    {
        Formula vd = F.Id("d");
        Formula ve = F.Id("e");
        Formula vi = F.Id("i");
        Formula vj = F.Id("j");
        Formula vk = F.Id("k");
        Formula vl = F.Id("l");
        Formula vm = F.Id("m");
        Formula vn = F.Id("n");
        Formula vt = F.Id("t");
        Formula vw = F.Id("w");
        Formula vx = F.Id("x");
        Formula vy = F.Id("y");
        Formula vA = F.Id("A");
        Formula vI = F.Id("I");
        Formula vJ = F.Id("J");
        Formula vK = F.Id("K");
        Formula vR = F.Id("R");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Rational matrices of every size: coefficients of the characteristic polynomial, the theorem of Cayley and Hamilton, a computed list of intervals for all real eigenvalues, eigenvectors, trace and determinant.",
            H("Real eigenvalues of rational matrices"),
            Blocks(
                Paragraph(Text("A matrix m of size n has the entries m(i, j) for indices below n. char(n, m) is its characteristic polynomial, the determinant of X - m, as the list of its coefficients. coeff(p, k) is the coefficient of degree k.")),
                Paragraph(Text("A real number is a sequence of rational intervals x(k) that are ordered, nested and at most 2^-k wide. Two real numbers are equal when x(k) and y(k) meet at every level k, and x = y is used in this sense. A rational number stands for the constant sequence. The statement eigenvalue(n, m, x) says that the real number x is a root of the characteristic polynomial of the rational matrix m.")),
                Paragraph(Text("The module on eigenvalue enclosures treats matrices of size three with given isolating intervals.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("characteristic-coefficients", "characteristic_coefficients", "The coefficients of the characteristic polynomial",
                    All(Vars(vR, vm), If(C("commutativeRing", vR), And(All(vn, Eq(C("coeff",
                    C("char", vn, vm), vn), D(1))), All(Vars(vl, vk), Eq(C("coeff", C("char",
                    Plus(vl, vk), vm), vk), Times(Pow(Neg(D(1)), vl), C("minors", Plus(vl, vk), vk,
                    vm))))))),
                    "The entries of m belong to R, which has any equivalence relation as its equality. minors(n, k, m) is the sum of the determinants of all matrices that remain when k indices are removed from a matrix of size n, each with its row and its column.",
                    "These are Omega.Determinant.coeff_charpoly_size and coeff_charpoly_eq_removedSum."),
                Law("cayley-hamilton", "cayley_hamilton", "The theorem of Cayley and Hamilton",
                    All(Vars(vR, vn, vm, vi, vj), If(And(C("commutativeRing", vR), Lt(vi, vn),
                    Lt(vj, vn)), Eq(C("entry", C("val", C("char", vn, vm), vm), vi, vj), D(0)))),
                    "val(p, m) is the sum of coeff(p, k) m^k for k from 0 to n, where m^0 is the identity matrix of size n.",
                    "This is Omega.Determinant.cayley_hamilton."),
                Law("all-real-eigenvalues-isolated", "all_real_eigenvalues_isolated", "All real eigenvalues of a rational matrix",
                    All(Vars(vn, vm), And(Le(C("length", C("list", vn, vm)), vn), C("ascending",
                    C("list", vn, vm)), All(vI, If(C("in", vI, C("list", vn, vm)),
                    And(Lt(C("lower", vI), C("upper", vI)), C("strictChange", C("sep", C("char",
                    vn, vm)), vI), C("eigenvalue", vn, vm, C("found", vn, vm, vI)), C("within",
                    C("found", vn, vm, vI), vI), All(vx, If(And(C("eigenvalue", vn, vm, vx),
                    C("meets", vx, vI)), Eq(vx, C("found", vn, vm, vI))))))), All(vx,
                    If(C("eigenvalue", vn, vm, vx), Some(vI, And(C("in", vI, C("list", vn, vm)),
                    Eq(vx, C("found", vn, vm, vI)), All(vJ, If(And(C("in", vJ, C("list", vn, vm)),
                    Eq(vx, C("found", vn, vm, vJ))), Eq(vJ, vI))))))))),
                    "list(n, m) is a list of rational intervals computed from the entries, and found(n, m, I) is the real number found by bisection in I. The matrix need not be symmetric. ascending says that each interval lies strictly to the left of all later ones, strictChange that the separable part sep of the characteristic polynomial has nonzero values of opposite signs at the ends, and meets(x, I) that every interval of x meets I.",
                    "This is Omega.RationalMatrix.eigenvalueIntervals_spec."),
                Law("eigenvalue-iff-eigenvector", "eigenvalue_iff_eigenvector", "Eigenvalues and eigenvectors",
                    All(Vars(vn, vm, vx), If(C("real", vx), And(Same(C("eigenvalue", vn, vm, vx),
                    Some(vw, C("eigenvector", vn, vm, vx, vw))), All(vy, If(Eq(vx, vy),
                    Same(C("eigenvalue", vn, vm, vx), Some(vw, C("rationalEigenvector", vn, vm, vy,
                    vw)))))))),
                    "real(x) says that x is a real number. eigenvector(n, m, x, w) says that the vector w is different from zero and m w = x w, where the entries of w are values at x of polynomials with rational coefficients. y is a rational number, and the entries of a rational eigenvector are rational.",
                    "These are Omega.RationalMatrix.isEigenvalue_iff_eigenvector and isEigenvalue_iff_of_overlap."),
                Law("eigenvalue-iff-approximate-eigenvectors", "eigenvalue_iff_approximate_eigenvectors", "Eigenvalues by approximate eigenvectors",
                    All(Vars(vn, vm, vx), If(C("real", vx), Same(C("eigenvalue", vn, vm, vx),
                    All(Vars(ve, vk), If(Lt(D(0), ve), Some(Vars(vy, vw), And(C("mem", vy, C("x",
                    vk)), Some(vj, And(Lt(vj, vn), Le(D(1), C("abs", C("w", vj))))), All(vi,
                    If(Lt(vi, vn), Le(C("abs", C("entry", Minus(Times(vm, vw), Times(vy, vw)),
                    vi)), ve)))))))))),
                    "The number y and the entries of w are rational.",
                    "This is Omega.RationalMatrix.isEigenvalue_iff_approximate."),
                Law("trace-and-determinant", "trace_and_determinant", "Trace and determinant",
                    All(Vars(vn, vm), If(Eq(C("total", C("char", vn, vm)), vn), And(If(Le(D(1),
                    vn), Eq(C("sumOfRoots", C("char", vn, vm)), C("trace", vn, vm))),
                    Eq(C("productOfRoots", C("char", vn, vm)), C("det", vn, vm))))),
                    "total(p) is the sum of the multiplicities of the computed real roots of p. Each root enters the sum and the product as often as its multiplicity. The hypothesis says that all eigenvalues are real.",
                    "These are Omega.RationalMatrix.weightedSum_eigenvalues and memberProduct_eigenvalues."),
                Law("three-isolating-intervals-found", "three_isolating_intervals_found", "Three isolating intervals are found whenever they exist",
                    And(All(Vars(vt, ve, vd), Same(Eq(C("length", C("list", C("cubic", vt, ve,
                    vd))), D(3)), Some(Vars(vI, vJ, vK), C("triple", vt, ve, vd, vI, vJ, vK)))),
                    All(Vars(vA, vI, vJ, vK), If(Eq(C("list", C("char", D(3), vA)), C("three", vI,
                    vJ, vK)), C("isolates", vA, vI, vJ, vK)))),
                    "cubic(t, e, d) is x^3 - t x^2 + e x - d, and triple says that the three intervals follow each other strictly and that the cubic rises, falls and rises through zero across them. isolates(A, I, J, K) says this for the characteristic polynomial of a rational matrix A of size three.",
                    "These are Omega.RatioPolynomial.length_realRoots_eq_three_iff and Omega.RationalMat3.isolates_of_realRoots."))));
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
    private static Formula Neg(Formula value) => new Formula.Negate(value);
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Minus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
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
