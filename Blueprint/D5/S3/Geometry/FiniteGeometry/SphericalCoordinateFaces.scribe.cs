using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry;

internal sealed class SphericalCoordinateFacesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/FiniteGeometry/SphericalCoordinateFaces.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Incidence of closed spherical coordinate chambers and their walls.",
        H("Spherical Coordinate Chambers"),
        Blocks(
            Paragraph(Text("Let I be a finite index type with decidable equality, E the real Euclidean "
                + "space with coordinates I, and B the two Boolean signs. The notation B^I denotes "
                + "functions from I to B. For i in I, write I_i for the other coordinates. "
                + "The expression extend(i, a, b) assigns b at i and retains a on I_i.")),
            Node("signed", "Oriented coordinate", SignFormula(),
                "A positive sign keeps the coordinate and a negative sign reverses it.", DescribeRole.Definition),
            Node("chamber", "Closed chamber", ChamberFormula(),
                "Intersect the unit sphere with all of the chosen coordinate half-spaces.", DescribeRole.Definition),
            Node("wall", "Closed wall", WallFormula(),
                "Set coordinate i to zero and impose the chosen signs on the other coordinates.", DescribeRole.Definition),
            Node("wall_sub_chamber_iff", "Geometric wall incidence", IncidenceFormula(),
                "A unit coordinate vector in the orientation of the wall tests each retained sign. "
                + "Agreement on those signs suffices because the omitted coordinate vanishes on the wall.",
                DescribeRole.Theorem),
            Node("wall_chambers", "The two incident chamber point sets", ChambersFormula(),
                "A containing chamber has the specified signs away from the omitted coordinate. "
                + "The omitted coordinate has either sign. A positive unit vector on that axis "
                + "belongs to just one of the two sets. The two opposite inequalities force this "
                + "coordinate to vanish in their intersection.", DescribeRole.Theorem))));

    private static DocumentBlock.Describe Node(string name, string title, Formula statement,
        string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create("spherical-coordinate-" + name.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(Disp(statement)),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), role);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula EqTo(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Ne(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.NotEqual, b);
    private static Formula Nonnegative(Formula a) =>
        new Formula.Relation(D(0), FormulaRelationOperator.LessThanOrEqual, a);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Iff, b);
    private static Formula Implies(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Par(Formula f) => Seq(Open, f, Close);
    private static Formula At(Formula a, Formula i) => new Formula.Subscript(a, i);
    private static Formula All(Formula a, Formula type, Formula body) =>
        Seq(Forall, Sp, Par(Seq(a, Sp, Colon, Sp, type)), Comma, Sp, body);
    private static Formula Mem(Formula a, Formula s) => Seq(a, Sp, InMacro, Sp, s);
    private static Formula Subset(Formula a, Formula b) => Call("Subset", a, b);
    private static Formula BoolSigns => F.Id("B");
    private static Formula Index => F.Id("I");
    private static Formula Space => F.Id("E");
    private static Formula Real => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula Signs(Formula i) => new Formula.Power(BoolSigns, i);
    private static Formula NormOne(Formula x) => EqTo(Call("norm", x), D(1));
    private static Formula Signed(Formula b, Formula x) => Call("signed", b, x);
    private static Formula Chamber(Formula s) => Call("chamber", s);
    private static Formula Wall(Formula i, Formula a) => Call("wall", i, a);

    private static Formula SignFormula()
    {
        Formula b = F.Id("b"), x = F.Id("x");
        return All(b, BoolSigns, All(x, Real, EqTo(Signed(b, x), Call("if", b, x, Seq(Minus, x)))));
    }

    private static Formula ChamberFormula()
    {
        Formula s = F.Id("s"), x = F.Id("x"), j = F.Id("j");
        return All(s, Signs(Index), All(x, Space, Iff(Mem(x, Chamber(s)),
            Par(And(NormOne(x), Par(All(j, Index, Nonnegative(Signed(At(s, j), At(x, j))))))))));
    }

    private static Formula WallFormula()
    {
        Formula i = F.Id("i"), a = F.Id("a"), x = F.Id("x"), j = F.Id("j");
        Formula signCondition = All(j, At(Index, i), Nonnegative(Signed(At(a, j), At(x, j))));
        Formula wallCondition = And(NormOne(x), And(EqTo(At(x, i), D(0)), Par(signCondition)));
        return All(i, Index, All(a, Signs(At(Index, i)), All(x, Space,
            Iff(Mem(x, Wall(i, a)), Par(wallCondition)))));
    }

    private static Formula IncidenceFormula()
    {
        Formula i = F.Id("i"), a = F.Id("a"), s = F.Id("s"), j = F.Id("j");
        return All(i, Index, All(a, Signs(At(Index, i)), All(s, Signs(Index),
            Iff(Subset(Wall(i, a), Chamber(s)), Par(All(j, At(Index, i), EqTo(At(a, j), At(s, j))))))));
    }

    private static Formula ChambersFormula()
    {
        Formula i = F.Id("i"), a = F.Id("a"), b = F.Id("b"), c = F.Id("C");
        Formula wall = Wall(i, a);
        Formula positive = Chamber(Call("extend", i, a, F.Id("true")));
        Formula negative = Chamber(Call("extend", i, a, F.Id("false")));
        Formula condition = And(EqTo(c, Chamber(b)), Subset(wall, c));
        Formula exists = Seq(Exists, Sp, Par(Seq(b, Sp, Colon, Sp, Signs(Index))),
            Comma, Sp, Par(condition));
        Formula incident = Seq(OpenBrace, c, Sp, InMacro, Sp, Call("Set", Space),
            Sp, Mid, Sp, exists, CloseBrace);
        Formula two = Seq(OpenBrace, positive, Comma, Sp, negative, CloseBrace);
        Formula intersection = EqTo(Call("Inter", positive, negative), wall);
        return All(i, Index, All(a, Signs(At(Index, i)),
            And(Par(EqTo(incident, two)), And(Par(Ne(positive, negative)), Par(intersection)))));
    }
}
