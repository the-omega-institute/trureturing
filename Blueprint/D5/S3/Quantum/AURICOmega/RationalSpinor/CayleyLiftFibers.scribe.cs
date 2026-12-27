using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RationalSpinor;

internal sealed class CayleyLiftFibersDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/RationalSpinor/CayleyLiftFibers";

    public DocumentDefinition Create()
    {
        Formula p = F.Id("p"), q = F.Id("q"), u = F.Id("u"), zero = D(0), one = D(1), south = Neg(one);
        return DocumentDefinition.Create(ScribeNode.Create(
            "The homogeneous Cayley lift from nonzero integer quaternions to rational unit quaternions is surjective, sends every input with first coordinate zero to minus one, and otherwise separates rational rays.",
            H("Image and fibers of the homogeneous Cayley lift"),
            Blocks(
                Paragraph(Text("For an integer quaternion q = (a, b, c, d) different from zero let s = b² + c² + d². The lift Phi(q) is the rational unit quaternion (a² − s, 2ab, 2ac, 2ad)/(a² + s). The first coordinate of q is written re(q).")),
                Paragraph(Text("A rational unit quaternion u is an integer quaternion (w, x, y, z) divided by a positive integer r with r² = w² + x² + y² + z². It need not be in lowest terms. Two nonzero integer quaternions a and b lie on one rational ray, written Ray(a, b), when k a = l b for some nonzero integers k and l.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("cayley-lift-surjective", "cayley_lift_surjective", "Every rational unit quaternion is a lift",
                    All("RationalUnitQuaternions", ["u"], Some("IntegerQuaternions", ["q"], And(Ne(q, zero), Eq(C("Phi", q), u),
                        Or(Paren(And(Ne(Plus(C("r", u), C("w", u)), zero), Eq(q, Plus(C("num", u), C("r", u))))),
                            Paren(And(Eq(u, south), Eq(q, F.Id("i")))))))),
                    "Here num(u) = (w, x, y, z), and num(u) + r(u) is the quaternion (r + w, x, y, z). The unit i is (0, 1, 0, 0).",
                    "This is Omega.PythSpinor.phi_surjective."),
                Law("cayley-lift-fibers", "cayley_lift_fibers", "The fibers of the lift",
                    All("NonzeroIntegerQuaternions", ["p"], And(
                        If(Eq(C("re", p), zero), Eq(C("Phi", p), south)),
                        All("NonzeroIntegerQuaternions", ["q"], Same(Eq(C("Phi", p), C("Phi", q)),
                            Or(C("Ray", p, q), Paren(And(Eq(C("re", p), zero), Eq(C("re", q), zero)))))))),
                    "The inputs with first coordinate zero form one fiber, which consists of infinitely many rays. Every other fiber is a single ray.",
                    "The clauses are Omega.PythSpinor.phi_equator and phi_equivalent_iff."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Paren(Formula body) => Grp(Seq(Open, body, Close));
    private static Formula Rel(Formula left, FormulaRelationOperator relation, Formula right) =>
        new Formula.Relation(left, relation, right);
    private static Formula Eq(Formula left, Formula right) => Rel(left, FormulaRelationOperator.Equal, right);
    private static Formula Ne(Formula left, Formula right) => Rel(left, FormulaRelationOperator.NotEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Or(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Or, right);
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Plus(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right));
    private static Formula Neg(Formula body) => new Formula.Negate(body);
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
