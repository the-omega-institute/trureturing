using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RationalSpinor;

internal sealed class CanonicalRayDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/RationalSpinor/CanonicalRay";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("a"), b = F.Id("b"), c = F.Id("c"), q = F.Id("q"), n = F.Id("n"), m = F.Id("m");
        Formula x = F.Id("x"), y = F.Id("y"), z = F.Id("z"), u = F.Id("u"), v = F.Id("v"), zero = D(0);
        return DocumentDefinition.Create(ScribeNode.Create(
            "Every rational ray of integer quaternions contains exactly one primitive quaternion whose first nonzero coordinate is positive, and with these representatives the laws of the ternary product hold as equalities of coordinates.",
            H("Canonical representatives of rational rays"),
            Blocks(
                Paragraph(Text("Two nonzero integer quaternions a and b lie on one rational ray, written Ray(a, b), when k a = l b for some nonzero integers k and l. An integer quaternion is canonical when its four coordinates have greatest common divisor one and its first nonzero coordinate is positive.")),
                Paragraph(Text("The quaternion can(q) is q divided by the greatest common divisor of its coordinates, with the sign chosen so that the first nonzero coordinate is positive. The reduced ternary product [a, b, c] is can(a conj(b) c). The equalities below are equalities of all four integer coordinates.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("canonical-representative", "canonical_representative_unique", "Each ray has exactly one canonical representative",
                    All("IntegerQuaternions", ["q"], If(Ne(q, zero), Some("CanonicalQuaternions", ["n"], And(C("Ray", n, q),
                        All("CanonicalQuaternions", ["m"], If(C("Ray", m, q), Eq(m, n))))))),
                    "This is Omega.Ternion.existsUnique_canonical."),
                Law("canonical-ray-equality", "ray_iff_canonical_eq", "Equality of rays is equality of coordinates",
                    All("IntegerQuaternions", ["a", "b"], If(And(Ne(a, zero), Ne(b, zero)),
                        Same(C("Ray", a, b), Eq(C("can", a), C("can", b))))),
                    "This is Omega.Ternion.rayEquiv_iff_canonical_eq."),
                Law("canonical-ternary-reduction", "canonical_triad_reduction", "The arguments may be reduced first",
                    All("IntegerQuaternions", ["a", "b", "c"], If(And(Ne(a, zero), Ne(b, zero), Ne(c, zero)),
                        Eq(Triad(C("can", a), C("can", b), C("can", c)), Triad(a, b, c)))),
                    "This is Omega.Ternion.canonicalTriad_canonical."),
                Law("canonical-ternary-laws", "canonical_triad_laws", "The laws of the ternary product hold for the representatives",
                    All("CanonicalQuaternions", ["x", "y", "z", "u", "v"], And(C("Canonical", Triad(x, y, z)),
                        Eq(Triad(x, x, y), y), Eq(Triad(x, y, y), x),
                        Eq(Triad(Triad(x, y, z), u, v), Triad(x, y, Triad(z, u, v))))),
                    "No equivalence of rays occurs in these equations, because both sides are canonical.",
                    "The clauses are Omega.Ternion.canonicalTriad_isCanonical, canonicalTriad_left_absorption, canonicalTriad_right_absorption and canonicalTriad_assoc."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Rel(Formula left, FormulaRelationOperator relation, Formula right) =>
        new Formula.Relation(left, relation, right);
    private static Formula Eq(Formula left, Formula right) => Rel(left, FormulaRelationOperator.Equal, right);
    private static Formula Ne(Formula left, Formula right) => Rel(left, FormulaRelationOperator.NotEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula All(string domain, string[] names, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll,
            [.. names.Select(name => new Formula.BoundVariable(FormulaIdentifier.Create(name), Domain(domain)))], body);
    private static Formula Some(string domain, string[] names, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.Exists,
            [.. names.Select(name => new Formula.BoundVariable(FormulaIdentifier.Create(name), Domain(domain)))], body);
    private static Formula Domain(string name) => name.Length == 1 ? Seq(Mathbb, Grp(F.Id(name))) : F.Id(name);
    private static Formula Triad(Formula first, Formula second, Formula third) =>
        Grp(Seq(OpenBracket, first, Comma, Sp, second, Comma, Sp, third, CloseBracket));

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
