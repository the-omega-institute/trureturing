using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry;

internal sealed class SphericalSimplexPolarDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/FiniteGeometry/SphericalSimplexPolar.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Point-set self-duality for a spherical simplex with unit vertices and inward facet normals.",
        H("Inward Polar Duality for a Spherical Simplex"),
        Blocks(
            Paragraph(Text("Work in a real inner product space. A finite basis of unit "
                + "vertices b is indexed by I. The unit inward normal n at index i is orthogonal "
                + "to every other basis vector and pairs positively with the vertex at i.")),
            Node("simplex", "The spherical simplex", SimplexFormula(),
                "Intersect the unit sphere with all the closed inward half-spaces.", DescribeRole.Definition),
            Node("polar", "The inward polar", PolarFormula(),
                "Intersect the unit sphere with the inner dual cone of the set.", DescribeRole.Definition),
            Node("self_polar_iff", "The self-polar criterion", CriterionFormula(),
                "Under self-duality every inward normal lies in the simplex. The facet inequalities "
                + "make its basis coefficients nonnegative. Pairing with the other vertices forces "
                + "those coefficients to vanish, since the vertex pairings are nonnegative. Unit norm "
                + "fixes the remaining coefficient at one. The vertex basis is therefore "
                + "orthonormal. Conversely, when the normals equal the "
                + "vertices, expanding a point in the vertex basis gives the inward polar inequalities.",
                DescribeRole.Theorem))));

    private static DocumentBlock.Describe Node(string name, string title, Formula statement,
        string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create("spherical-simplex-" + name.Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(Disp(statement)),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), role);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula ApplyAt(Formula f, Formula i) => new Formula.Subscript(f, i);
    private static Formula EqTo(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula In(Formula a, Formula b) => Seq(a, Sp, InMacro, Sp, b);
    private static Formula Nonnegative(Formula a) =>
        new Formula.Relation(D(0), FormulaRelationOperator.LessThanOrEqual, a);
    private static Formula Inner(Formula x, Formula y) => Call("inner", x, y);
    private static Formula Unit(Formula x) => EqTo(Call("norm", x), D(1));
    private static Formula And(Formula x, Formula y) => new Formula.Logic(x, FormulaLogicOperator.And, y);
    private static Formula Iff(Formula x, Formula y) => new Formula.Logic(x, FormulaLogicOperator.Iff, y);
    private static Formula Par(Formula x) => Seq(Open, x, Close);
    private static Formula Simplex(Formula n) => Call("simplex", n);
    private static Formula Polar(Formula s) => Call("polar", s);
    private static Formula ForEvery(Formula binding, Formula body) =>
        Seq(Forall, Sp, binding, Comma, Sp, body);

    private static Formula SimplexFormula()
    {
        Formula x = F.Id("x"), n = F.Id("n"), i = F.Id("i");
        return Iff(In(x, Simplex(n)), And(Unit(x),
            ForEvery(In(i, F.Id("I")), Nonnegative(Inner(ApplyAt(n, i), x)))));
    }

    private static Formula PolarFormula()
    {
        Formula x = F.Id("x"), y = F.Id("y"), s = F.Id("S");
        return Iff(In(y, Polar(s)),
            And(Unit(y), ForEvery(In(x, s), Nonnegative(Inner(x, y)))));
    }

    private static Formula CriterionFormula()
    {
        Formula n = F.Id("n"), b = F.Id("b"), i = F.Id("i");
        Formula t = Simplex(n);
        return Iff(EqTo(Polar(t), t), And(
            Par(ForEvery(In(i, F.Id("I")), EqTo(ApplyAt(n, i), ApplyAt(b, i)))),
            Call("Orthonormal", b)));
    }
}
