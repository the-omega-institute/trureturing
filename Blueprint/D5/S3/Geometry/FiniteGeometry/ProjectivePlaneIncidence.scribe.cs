using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry;

internal sealed class ProjectivePlaneIncidenceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/FiniteGeometry/ProjectivePlaneIncidence.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Point-line incidence defines a connected graph for every projective plane.",
        H("Projective-plane incidence graphs"),
        Blocks(
            Describe.Lean(DescribeId.Create("plane-coloring-incidencegraph"),
                DeclarationHandle.Create(Prefix + "incidenceGraph"), H("The incidence graph"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For point and line types with a membership relation, take their disjoint sum as vertices. A point and a line are adjacent exactly when incident. Each side is independent."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("plane-coloring-incidence-connected"),
                DeclarationHandle.Create(Prefix + "incidence_connected"), H("Connectivity of the incidence graph"),
                StatementSource.FromAuthor(Disp(Connected())), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Fix a point. Joining lines give a walk to every other point. Every line contains a point, using intersection with a fixed line from the plane's defining configuration when necessary."))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Connected()
    {
        Formula p = F.Id("P"), l = F.Id("L");
        return Seq(Forall, Sp, Open, p, Sp, l, Sp, Colon, Sp, F.Id("Type"), Close, Sp,
            OpenBracket, Call("Membership", p, l), CloseBracket, Sp,
            OpenBracket, Call("ProjectivePlane", p, l), CloseBracket, Comma, Sp,
            Call("Connected", Call("incidenceGraph", p, l)));
    }
}
