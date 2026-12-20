using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry;

internal sealed class SphericalOctantAreaDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/FiniteGeometry/SphericalOctantArea.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Surface area of the closed positive octant in the unit two-sphere.",
        H("Spherical Octant Area"),
        Blocks(
            Paragraph(Text("Write S for the unit sphere in the Euclidean space of three real "
                + "coordinates. Surface is the measure on S induced from Euclidean volume by "
                + "Measure.toSphere. The subscript of a point denotes its real coordinate.")),
            Describe.Lean(DescribeId.Create("spherical-octant-area-positive-octant"),
                DeclarationHandle.Create(Prefix + "positiveOctant"), H("The closed positive octant"),
                StatementSource.FromAuthor(Disp(OctantFormula())), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The positive octant contains the unit points whose three "
                    + "coordinates are all nonnegative."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("spherical-octant-area-positive-octant-area"),
                DeclarationHandle.Create(Prefix + "positiveOctant_area"), H("Area of the octant"),
                StatementSource.FromAuthor(Disp(AreaFormula())), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Changing coordinate signs preserves Euclidean volume. "
                    + "The eight open octants partition the open unit ball off its null coordinate planes. "
                    + "Removing these planes preserves the radial cone volume. "
                    + "The sphere measure multiplies the cone volume by three."))), DescribeRole.Theorem))));

    private static Formula Octant => Call("positiveOctant");
    private static Formula S => F.Id("S");
    private static Formula Call(string name, params Formula[] args) =>
        args.Length == 0 ? Seq(Operatorname, Grp(F.Id(name))) :
            new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula All(Formula value, Formula type, Formula body) =>
        Seq(Forall, Sp, Open, value, Sp, Colon, Sp, type, Close, Comma, Sp, body);
    private static Formula In(Formula value, Formula set) => Seq(value, Sp, InMacro, Sp, set);

    private static Formula OctantFormula()
    {
        Formula x = F.Id("x"), i = F.Id("i");
        Formula nonnegative = new Formula.Relation(D(0), FormulaRelationOperator.LessThanOrEqual,
            new Formula.Subscript(x, i));
        return All(x, S, new Formula.Logic(In(x, Octant), FormulaLogicOperator.Iff,
            Seq(Open, All(i, Call("Fin", D(3)), nonnegative), Close)));
    }

    private static Formula AreaFormula() =>
        new Formula.Relation(Call("Surface", Octant), FormulaRelationOperator.Equal,
            Call("ofReal", new Formula.Fraction(Pi, D(2))));
}
