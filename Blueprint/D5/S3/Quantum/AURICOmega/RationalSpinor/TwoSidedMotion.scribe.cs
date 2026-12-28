using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RationalSpinor;

internal sealed class TwoSidedMotionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/RationalSpinor/TwoSidedMotion";

    public DocumentDefinition Create()
    {
        Formula p = F.Id("p"), q = F.Id("q"), c = F.Id("c"), x = F.Id("x"), y = F.Id("y"), u = F.Id("u"), v = F.Id("v"), two = D(2);
        return DocumentDefinition.Create(ScribeNode.Create(
            "Two-sided multiplication by rational unit quaternions preserves the signed fidelity, and two pairs of rational unit quaternions have equal signed fidelity exactly when a two-sided multiplication by integer quaternions with square norm product carries one to the other after scaling.",
            H("Two-sided multiplications and the signed fidelity"),
            Blocks(
                Paragraph(Text("A rational unit quaternion is an integer quaternion divided by a positive integer whose square is its squared norm. The signed fidelity of two rational unit quaternions x and y is signed(x, y) = (1 + x·y)/2, where the dot is the Euclidean dot product of the four coordinates. The squared norm of an integer quaternion p is |p|².")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("signed-fidelity-two-sided", "kappa_spin_two_sided_invariant", "Two-sided multiplication preserves the signed fidelity",
                    All("RationalUnitQuaternions", ["p", "q", "x", "y"],
                        Eq(C("signed", Times(p, x, q), Times(p, y, q)), C("signed", x, y))),
                    "This is Omega.PythSpinor.kappa_spin_mul_mul."),
                Law("signed-fidelity-motion", "kappa_spin_eq_iff_motion", "Equal fidelity means that a two-sided multiplication exists",
                    All("RationalUnitQuaternions", ["x", "y", "u", "v"], Same(Eq(C("signed", x, y), C("signed", u, v)),
                        Some("IntegerQuaternions", ["p", "q"], Some("Z", ["c"], And(Ne(c, D(0)), Eq(Times(Norm2(p), Norm2(q)), Pow(c, two)),
                            Eq(Over(Times(p, x, q), c), u), Eq(Over(Times(p, y, q), c), v)))))),
                    "The product of the two squared norms is a square, and the single squared norms need not be squares. The theorem does not say that p and q can be chosen as rational unit quaternions.",
                    "This is Omega.PythSpinor.kappa_spin_equivalent_iff_exists_motion."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Rel(Formula left, FormulaRelationOperator relation, Formula right) =>
        new Formula.Relation(left, relation, right);
    private static Formula Eq(Formula left, Formula right) => Rel(left, FormulaRelationOperator.Equal, right);
    private static Formula Ne(Formula left, Formula right) => Rel(left, FormulaRelationOperator.NotEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Times(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right));
    private static Formula Over(Formula above, Formula below) => new Formula.Fraction(above, below);
    private static Formula Pow(Formula body, Formula exponent) => new Formula.Power(body, exponent);
    private static Formula Norm2(Formula body) => new Formula.Power(new Formula.Absolute(body), D(2));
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
