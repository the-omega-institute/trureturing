using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class RationalEigenvalueEnclosuresDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/LinearAlgebra/Matrix/RationalEigenvalueEnclosures";

    public DocumentDefinition Create()
    {
        Formula vA = F.Id("A");
        Formula vI = F.Id("I");
        Formula vJ = F.Id("J");
        Formula vK = F.Id("K");
        Formula vi = F.Id("i");
        Formula vj = F.Id("j");
        Formula vk = F.Id("k");
        Formula vm = F.Id("m");
        Formula vs = F.Id("s");
        Formula vv = F.Id("v");
        Formula vw = F.Id("w");
        Formula vx = F.Id("x");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Halving encloses the two eigenvalues of a rational matrix of size two with nonnegative discriminant, and the three eigenvalues of a matrix of size three with supplied isolating intervals, and the sums and products overlap the trace and the determinant.",
            H("Enclosures of the eigenvalues of small rational matrices"),
            Blocks(
                Paragraph(Text("A matrix A of size two has the rational entries a(A), b(A) in the first and c(A), d(A) in the second row, the trace tr(A), the determinant det(A), the characteristic polynomial char(A) and its discriminant disc(A). changes(p, I) says that the polynomial p changes sign across the interval I.")),
                Paragraph(Text("low(A, k) and high(A, k) are the intervals of level k that halving gives for the two eigenvalues. pair(t, d, S, U) says that S and U are ordered intervals at or below and at or above t/2, and that x^2 - t x + d falls through zero across S and rises through zero across U. For a symmetric matrix symLow(A, k) and symHigh(A, k) are the halvings of [min(a, d) - |b|, min(a, d)] and [max(a, d), max(a, d) + |b|] for the entries a, b and d of A. later(s, I) reads I from level s on, and dyadic(I) says that the intervals I(k) are ordered, nested and at most 2^-k wide.")),
                Paragraph(Text("For a matrix of size three the isolating intervals are supplied. No real number is constructed. The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("eigenvalue-criteria", "eigenvalue_criteria", "Rational eigenvalues and the discriminant",
                    All(vA, And(All(vx, Same(Some(Vars(vv, vw), C("eigenvector", vA, vx, vv, vw)),
                        Eq(C("val", C("char", vA), vx), D(0)))), Same(Le(D(0), C("disc", vA)), Some(vI,
                        C("changes", C("char", vA), vI))), If(C("symmetric", vA), Le(D(0), C("disc",
                        vA))))),
                    "eigenvector(A, x, v, w) says that the rational vector (v, w) is not zero and that A sends it to x times itself.",
                    "These are Omega.RationalMat2.eigenvalue_iff, disc_nonneg_iff and disc_nonneg_of_symmetric."),
                Law("eigenvalue-enclosures", "eigenvalue_enclosures", "Two enclosures for matrices of size two",
                    All(vA, If(Le(D(0), C("disc", vA)), All(Vars(vk, vm), And(C("mem", D(0),
                        C("horner", C("char", vA), C("low", vA, vk))), C("mem", D(0), C("horner",
                        C("char", vA), C("high", vA, vm))), C("overlap", Plus(C("low", vA, vk),
                        C("high", vA, vm)), C("tr", vA)), C("overlap", Times(C("low", vA, vk),
                        C("high", vA, vm)), C("det", vA)), C("pair", C("tr", vA), C("det", vA),
                        C("low", vA, vk), C("high", vA, vm)), Eq(C("width", C("low", vA, vk)),
                        Frac(Plus(D(1), C("disc", vA)), Pow(D(2), Plus(vk, D(1))))), Eq(C("width",
                        C("high", vA, vm)), Frac(Plus(D(1), C("disc", vA)), Pow(D(2), Plus(vm,
                        D(1))))))))),
                    "For symmetric matrices the condition on the discriminant always holds.",
                    "These are Omega.RationalMat2.zero_mem_characteristic_roots, trace_det_overlap, Omega.RatioInterval.Quadratic.pair_roots and width_roots."),
                Law("approximate-eigenvectors", "approximate_eigenvectors", "Approximate eigenvectors with an error bound",
                    All(vA, And(All(Vars(vI, vK, vx), If(And(C("ordered", vI), C("inside", vI, vK),
                        C("changes", C("char", vA), vI), C("mem", vx, vI)), And(If(Ne(C("b", vA),
                        D(0)), And(Eq(C("residual", vA, vx, D(1), Frac(Minus(vx, C("a", vA)), C("b",
                        vA))), D(0)), Le(Abs(C("residual", vA, vx, D(2), Frac(Minus(vx, C("a", vA)),
                        C("b", vA)))), Frac(Times(C("slope", vA, vK), C("width", vI)), Abs(C("b",
                        vA)))))), If(Ne(C("c", vA), D(0)), And(Eq(C("residual", C("swap", vA), vx,
                        D(1), Frac(Minus(vx, C("d", vA)), C("c", vA))), D(0)), Le(Abs(C("residual",
                        C("swap", vA), vx, D(2), Frac(Minus(vx, C("d", vA)), C("c", vA)))),
                        Frac(Times(C("slope", C("swap", vA), vK), C("width", vI)), Abs(C("c",
                        vA))))))))), If(And(Eq(C("b", vA), D(0)), Eq(C("c", vA), D(0))),
                        And(C("eigenvector", vA, C("a", vA), D(1), D(0)), C("eigenvector", vA, C("d",
                        vA), D(0), D(1)))))),
                    "residual(A, x, i, y) is the entry i of A - x applied to the vector (1, y). swap(A) exchanges the two coordinates, and slope(A, K) bounds the slope of the characteristic polynomial on K. K contains the interval I. The last clause covers a diagonal matrix.",
                    "These are Omega.RationalMat2.approximate_eigenvector_first, approximate_eigenvector_second and eigenvectors_of_diagonal."),
                Law("symmetric-eigenvalue-enclosures", "symmetric_eigenvalue_enclosures", "Symmetric matrices of size two",
                    All(vA, If(C("symmetric", vA), And(All(Vars(vk, vm), And(C("pair", C("tr", vA),
                        C("det", vA), C("symLow", vA, vk), C("symHigh", vA, vm)), C("overlap",
                        Plus(C("symLow", vA, vk), C("symHigh", vA, vm)), C("tr", vA)), C("overlap",
                        Times(C("symLow", vA, vk), C("symHigh", vA, vm)), C("det", vA)))), All(vk,
                        And(Eq(C("width", C("symLow", vA, vk)), Frac(Abs(C("b", vA)), Pow(D(2), vk))),
                        Eq(C("width", C("symHigh", vA, vk)), Frac(Abs(C("b", vA)), Pow(D(2), vk))))),
                        All(vs, If(Le(Abs(C("b", vA)), Pow(D(2), vs)), And(C("dyadic", C("later", vs,
                        C("symLow", vA))), C("dyadic", C("later", vs, C("symHigh", vA)))))),
                        All(Vars(vk, vm), And(C("overlap", C("symLow", vA, vk), C("low", vA, vm)),
                        C("overlap", C("symHigh", vA, vk), C("high", vA, vm))))))),
                    "symmetric(A) says that b(A) and c(A) agree.",
                    "These are Omega.RationalMat2.symmetric_trace_det, width_eigenvalues, isDyadic_eigenvalues and symmetric_overlap_roots."),
                Law("symmetric-eigenvalue-gap", "symmetric_eigenvalue_gap", "The gap between the eigenvalues of a symmetric matrix",
                    All(vA, If(C("symmetric", vA), And(All(Vars(vk, vm), If(And(Le(D(1), vk),
                        Le(D(1), vm)), Le(C("max", Abs(Minus(C("a", vA), C("d", vA))), Abs(C("b",
                        vA))), Minus(C("lower", C("symHigh", vA, vm)), C("upper", C("symLow", vA,
                        vk)))))), Same(Ne(C("disc", vA), D(0)), All(Vars(vk, vm), If(And(Le(D(1), vk),
                        Le(D(1), vm)), Lt(C("upper", C("symLow", vA, vk)), C("lower", C("symHigh", vA,
                        vm))))))))),
                    "After the first halving the two enclosures keep at least this distance. For a multiple of the identity the discriminant is zero.",
                    "These are Omega.RationalMat2.symmetric_gap and symmetric_separated_iff."),
                Law("three-isolated-eigenvalues", "three_isolated_eigenvalues", "Matrices of size three with isolating intervals",
                    All(Vars(vA, vI, vJ, vK), If(C("isolates", vA, vI, vJ, vK), And(All(Vars(vi,
                        vj, vk), And(C("isolates", vA, C("up", vA, vI, vi), C("down", vA, vJ, vj),
                        C("up", vA, vK, vk)), C("overlap", Plus(Plus(C("up", vA, vI, vi), C("down", vA,
                        vJ, vj)), C("up", vA, vK, vk)), C("tr", vA)), C("overlap", Times(Times(C("up",
                        vA, vI, vi), C("down", vA, vJ, vj)), C("up", vA, vK, vk)), C("det", vA)),
                        C("overlap", Plus(Plus(Times(C("up", vA, vI, vi), C("down", vA, vJ, vj)),
                        Times(C("up", vA, vI, vi), C("up", vA, vK, vk))), Times(C("down", vA, vJ, vj),
                        C("up", vA, vK, vk))), C("minors", vA)))), All(vs, If(And(Le(C("width", vI),
                        Pow(D(2), vs)), Le(C("width", vJ), Pow(D(2), vs)), Le(C("width", vK), Pow(D(2),
                        vs))), And(C("dyadic", C("later", vs, C("up", vA, vI))), C("dyadic", C("later",
                        vs, C("down", vA, vJ))), C("dyadic", C("later", vs, C("up", vA, vK))))))))),
                    "isolates(A, I, J, K) says that the characteristic polynomial changes its sign upwards on I, downwards on J and upwards on K, and that these intervals follow each other. up and down are the halvings, and minors(A) is the sum of the three principal minors of size two.",
                    "These are Omega.RationalMat3.trace_det_overlap, minors_overlap and isDyadic_eigenvalues."))));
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
    private static Formula Minus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Pow(Formula left, Formula right) => new Formula.Power(left, right);
    private static Formula Abs(Formula body) => new Formula.Absolute(body);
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
