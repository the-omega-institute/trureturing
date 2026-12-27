using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RationalRotation;

internal sealed class QuaternionRayDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/RationalRotation/QuaternionRay";

    public DocumentDefinition Create()
    {
        Formula p = F.Id("p"), q = F.Id("q"), r = F.Id("R"), v = F.Id("v"), t = F.Id("t"), n = F.Id("n"), u = F.Id("u"), k = F.Id("k"), l = F.Id("l");
        Formula zero = D(0), flat = Eq(C("tr", r), Neg(D(1))), axis = C("axis", r);
        return DocumentDefinition.Create(ScribeNode.Create(
            "Every rational rotation of three-space is the rotation of integer quaternions on exactly one rational ray, is a Cayley matrix or a half-turn according to the scalar part, and has a rational unit quaternion on its ray exactly when the squared norm is a rational square.",
            H("Rational rotations and rational rays of integer quaternions"),
            Blocks(
                Paragraph(Text("For an integer quaternion p with squared norm |p|² different from zero, Ad(p) is the rational matrix of the map that sends v to p v conj(p)/|p|². Two nonzero integer quaternions a and b lie on one rational ray, written Ray(a, b), when k a = l b for some nonzero integers k and l.")),
                Paragraph(Text("The matrix Cay(s) is (I − X)⁻¹(I + X) with X v = s × v, and turn(n) is the half-turn 2 n nᵀ/(n·n) − I. A rational matrix R is special orthogonal, written SO(R), when its transpose is a left inverse and its determinant is one. A rational unit quaternion is written as an integer quaternion divided by a positive integer.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("rational-adjoint-matrix-conjugate", "adjoint_matrix_conj", "The matrix of a quaternion and of its conjugate",
                    All("IntegerQuaternions", ["p"], And(
                        All("RationalVectors", ["v"], Eq(Times(C("Ad", p), v), Over(Times(p, v, Bar(p)), Norm2(p)))),
                        Eq(C("Ad", Bar(p)), Pow(C("Ad", p), F.Id("T"))))),
                    "The exponent T stands for the transpose. The Lean statement contains the case p = 0 by the convention that the denominator 0 is replaced by 1. This case has no geometric meaning.",
                    "The clauses are Omega.Geometry.Cayley3D.adjointMatrix_apply and adjointMatrix_conj."),
                Law("rational-adjoint-matrix-cases", "adjoint_matrix_scalar_cases", "Nonzero and zero scalar part",
                    All("IntegerVectors", ["v"], And(
                        All("Z", ["t"], If(Ne(t, zero), Eq(C("Cay", Over(v, t)), C("Ad", Plus(t, v))))),
                        Eq(C("turn", v), C("Ad", v)))),
                    "Here t + v is the quaternion with scalar part t and vector part v, and v alone has scalar part zero. For v = 0 the second clause holds by the same convention about the denominator 0 on both sides.",
                    "The clauses are Omega.Geometry.Cayley3D.cayley_divide and halfTurn_eq_adjointMatrix."),
                Law("rational-rotation-unique-ray", "special_orthogonal_iff_unique_ray", "Every rational rotation comes from exactly one ray",
                    All("RationalMatrices", ["R"], Same(C("SO", r), Some("IntegerQuaternions", ["p"], And(Ne(p, zero), Eq(C("Ad", p), r),
                        All("IntegerQuaternions", ["q"], If(Ne(q, zero), Same(Eq(C("Ad", q), r), C("Ray", q, p)))))))),
                    "The theorem covers all rational rotations, those of trace minus one included.",
                    "The two directions are Omega.Geometry.Cayley3D.existsUnique_ray and specialOrthogonal_iff_exists_adjointMatrix."),
                Law("rational-half-turn-trace", "trace_neg_one_iff_half_turn", "Trace minus one means half-turn",
                    All("RationalMatrices", ["R"], If(C("SO", r), And(
                        Same(flat, Some("IntegerVectors", ["n"], And(Ne(n, zero), Eq(r, C("turn", n))))),
                        If(flat, And(Ne(axis, zero), Eq(r, C("turn", axis))))))),
                    "The integer vector axis(R) is computed from R. It is the first row of R + I, multiplied by the denominator of R, that has a nonzero entry on the diagonal, and the third row if the first two have none.",
                    "The clauses are Omega.Geometry.Cayley3D.trace_neg_one_iff_halfTurn and halfTurnAxis_spec."),
                Law("unit-quaternion-on-ray", "unit_on_ray_iff", "Rational unit quaternions on a ray",
                    All("IntegerQuaternions", ["p"], If(Ne(p, zero), Same(
                        Some("N", ["k", "l"], And(Ne(l, zero), Eq(Times(Norm2(p), Pow(l, D(2))), Pow(k, D(2))))),
                        Some("RationalUnitQuaternions", ["u"], And(C("Ray", u, p), Ne(u, Neg(u)),
                            All("RationalUnitQuaternions", ["v"], Same(C("Ray", v, p), Or(Eq(v, u), Eq(v, Neg(u)))))))))),
                    "The left side says that |p|² is the square of the rational number k/l. For example 1 + i has squared norm 2, so its ray contains no rational unit quaternion.",
                    "This is Omega.PythSpinor.exists_unit_on_ray_iff."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Rel(Formula left, FormulaRelationOperator relation, Formula right) =>
        new Formula.Relation(left, relation, right);
    private static Formula Eq(Formula left, Formula right) => Rel(left, FormulaRelationOperator.Equal, right);
    private static Formula Ne(Formula left, Formula right) => Rel(left, FormulaRelationOperator.NotEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Or(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Or, right);
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Times(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right));
    private static Formula Plus(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right));
    private static Formula Neg(Formula body) => new Formula.Negate(body);
    private static Formula Over(Formula above, Formula below) => new Formula.Fraction(above, below);
    private static Formula Pow(Formula body, Formula exponent) => new Formula.Power(body, exponent);
    private static Formula Norm2(Formula body) => new Formula.Power(new Formula.Absolute(body), D(2));
    private static Formula Bar(Formula body) => Grp(Seq(Overline, Grp(body)));
    private static Formula All(string domain, string[] names, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll,
            [.. names.Select(name => new Formula.BoundVariable(FormulaIdentifier.Create(name), Domain(domain)))], body);
    private static Formula Some(string domain, string[] names, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.Exists,
            [.. names.Select(name => new Formula.BoundVariable(FormulaIdentifier.Create(name), Domain(domain)))], body);
    private static Formula Domain(string name) => name.Length == 1 ? Seq(Mathbb, Grp(F.Id(name))) : F.Id(name);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
