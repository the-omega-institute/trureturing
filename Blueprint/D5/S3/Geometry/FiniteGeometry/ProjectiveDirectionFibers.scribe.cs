using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry;

internal sealed class ProjectiveDirectionFibersDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The vector and projective actions over a field of order four.",
        H("Projective Directions Over a Field of Order Four"),
        Blocks(Describe.Lean(DescribeId.Create("projective-direction-fibers-quaternary"),
            DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/ProjectiveDirectionFibers.rank_three_quaternary"),
            H("Rank-three projective directions and their fibers"),
            StatementSource.FromAuthor(Disp(Statement())), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Let K be a finite field of order four, V the space of three coordinates "
                    + "over K, and P its projectivization. The map pi sends a nonzero vector to its "
                    + "one-dimensional span.")),
                Paragraph(Text("Each fiber is in bijection with the units of K by scaling a chosen "
                    + "nonzero representative. To move one nonzero vector to another, identify their "
                    + "one-dimensional spans by the map carrying one generator to the other and extend "
                    + "that map to the full space. This also acts transitively on directions. The space, "
                    + "projective direction and group orders use the standard finite-field counts."))),
            DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula Par(Formula formula) => Seq(Open, formula, Close);
    private static Formula EqTo(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula Quant(Formula quantifier, Formula name, Formula type, Formula body) =>
        Seq(quantifier, Sp, Par(Seq(name, Sp, Colon, Sp, type)), Comma, Sp, body);
    private static Formula Card(Formula type, params byte[] digits) => EqTo(Call("card", type), D(digits));
    private static Formula App(Formula fn, params Formula[] args) =>
        new Formula.Apply(fn, [.. args]);

    private static Formula Statement()
    {
        Formula k = F.Id("K"), v = F.Id("v"), w = F.Id("w"), e = F.Id("e");
        Formula p = F.Id("p"), q = F.Id("q"), g = F.Id("g");
        Formula vectors = new Formula.Power(k, D(3)), projective = Call("P", vectors);
        Formula nonzero = Seq(vectors, Sp, Setminus, Sp, OpenBrace, D(0), CloseBrace);
        Formula generalLinear = Call("GL", D(3), k);
        Formula fiber = Seq(OpenBrace, v, Sp, InMacro, Sp, nonzero, Sp, Mid, Sp,
            EqTo(App(Pi, v), p), CloseBrace);
        Formula vectorTransitive = Quant(Forall, v, nonzero, Quant(Forall, w, nonzero,
            Quant(Exists, e, generalLinear, EqTo(App(e, v), w))));
        Formula directionTransitive = Quant(Forall, p, projective, Quant(Forall, q, projective,
            Quant(Exists, g, generalLinear, EqTo(Seq(g, Sp, Cdot, Sp, p), q))));
        return And(Card(vectors, 6, 4), And(Card(projective, 2, 1),
            And(Par(Quant(Forall, p, projective, Card(fiber, 3))),
                And(Par(vectorTransitive), And(Par(directionTransitive), Card(generalLinear, 1, 8, 1, 4, 4, 0))))));
    }
}
