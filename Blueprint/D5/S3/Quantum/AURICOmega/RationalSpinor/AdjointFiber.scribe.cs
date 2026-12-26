using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RationalSpinor;

internal sealed class AdjointFiberDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/RationalSpinor/AdjointFiber";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("a"), b = F.Id("b"), e = F.Id("e"), f = F.Id("f"), k = F.Id("k"), l = F.Id("l");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Two nonzero integer quaternions rotate the first two axes identically exactly when they span the same rational ray.",
            H("Fibers of the rational adjoint action"),
            Blocks(
                Paragraph(Text("Let a be a quaternion with integer coordinates, not all zero. Its adjoint rotation Ad(a) sends a rational vector v, read as a quaternion with real part zero, to a v conj(a) divided by the squared norm of a. The vectors of the first two axes are e = (1, 0, 0) and f = (0, 1, 0). Rational vectors are compared after clearing their positive denominators.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorem below applies its proof. The module D5/S3/Quantum/AURICOmega/OmegaCayleyRotation states that a nonzero integer factor leaves the rotation unchanged. The theorem here contains the converse, and two axes suffice for it.")),
                Law("adjoint-two-axes-ray", "adjoint_two_axes_iff_ray_equiv", "Two axes determine an integer quaternion up to its rational ray",
                    All("IntegerQuaternions", ["a", "b"], If(And(Ne(a, D(0)), Ne(b, D(0))), Same(
                        Paren(And(Eq(C("Ad", a, e), C("Ad", b, e)), Eq(C("Ad", a, f), C("Ad", b, f)))),
                        Some("Z", ["k", "l"], And(Ne(k, D(0)), Ne(l, D(0)), Eq(Times(k, a), Times(l, b))))))),
                    "The right side is the relation RayEquiv of OmegaMath. The integers k and l may have either sign, so a and its negative give the same rotation. Neither quaternion has to have norm one or a square norm.",
                    "This is Omega.Geometry.Cayley3D.ad_two_axes_iff_ray_equiv. If the two images agree, the product conj(a) b commutes with both axes, so its three imaginary coordinates vanish and it is a nonzero integer. The converse holds because a nonzero integer factor cancels in the rotation."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Paren(Formula body) => Grp(Seq(Open, body, Close));
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Ne(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.NotEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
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
