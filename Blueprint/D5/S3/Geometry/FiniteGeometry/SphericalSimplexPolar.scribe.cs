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
            Paragraph(Text("Let E be a real inner product space and I a finite index type. A basis of unit "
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
    private static Formula Implies(Formula x, Formula y) =>
        new Formula.Logic(x, FormulaLogicOperator.Implies, y);
    private static Formula Par(Formula x) => Seq(Open, x, Close);
    private static Formula Simplex(Formula n) => Call("simplex", n);
    private static Formula Polar(Formula s) => Call("polar", s);
    private static Formula ForEvery(Formula binding, Formula body) =>
        Seq(Forall, Sp, binding, Comma, Sp, body);
    private static Formula All(Formula x, Formula type, Formula body) =>
        ForEvery(Par(Seq(x, Sp, Colon, Sp, type)), body);
    private static Formula Index => F.Id("I");
    private static Formula Space => F.Id("E");
    private static Formula Normals => new Formula.Power(Space, Index);

    private static Formula SimplexFormula()
    {
        Formula x = F.Id("x"), n = F.Id("n"), i = F.Id("i");
        return All(n, Normals, All(x, Space, Iff(In(x, Simplex(n)), And(Unit(x),
            Par(All(i, Index, Nonnegative(Inner(ApplyAt(n, i), x))))))));
    }

    private static Formula PolarFormula()
    {
        Formula x = F.Id("x"), y = F.Id("y"), s = F.Id("S");
        return All(s, Call("Set", Space), All(y, Space, Iff(In(y, Polar(s)),
            And(Unit(y), Par(ForEvery(In(x, s), Nonnegative(Inner(x, y))))))));
    }

    private static Formula CriterionFormula()
    {
        Formula n = F.Id("n"), b = F.Id("b"), i = F.Id("i"), j = F.Id("j");
        Formula t = Simplex(n);
        Formula units = And(Par(All(i, Index, Unit(ApplyAt(b, i)))),
            Par(All(i, Index, Unit(ApplyAt(n, i)))));
        Formula different = new Formula.Relation(j, FormulaRelationOperator.NotEqual, i);
        Formula offDiagonal = All(i, Index, All(j, Index,
            Implies(different, EqTo(Inner(ApplyAt(n, i), ApplyAt(b, j)), D(0)))));
        Formula diagonal = All(i, Index, new Formula.Relation(D(0), FormulaRelationOperator.LessThan,
            Inner(ApplyAt(n, i), ApplyAt(b, i))));
        Formula assumptions = And(units, And(Par(offDiagonal), Par(diagonal)));
        Formula result = Iff(EqTo(Polar(t), t), And(
            Par(All(i, Index, EqTo(ApplyAt(n, i), ApplyAt(b, i)))), Call("Orthonormal", b)));
        return All(b, Call("Basis", Index, Seq(Mathbb, Grp(F.Id("R"))), Space), All(n, Normals,
            Implies(Par(assumptions), Par(result))));
    }
}
