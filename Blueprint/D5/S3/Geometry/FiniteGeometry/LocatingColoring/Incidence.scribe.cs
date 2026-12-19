using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry.LocatingColoring;

internal sealed class IncidenceColoringDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/FiniteGeometry/LocatingColoring/Incidence.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphMetrics/araujo2026moorelocating");
    private static readonly LibraryNoteRef Prior =
        LibraryNoteRef.Create("D5/L/GraphMetrics/blazsiknagy2016partitionplanes");
    private static readonly Formula Vertex = V("V"), Color = V("C"), Label = V("A"), Graph = V("G");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A single proper coloring improves the two upper bounds from order 33 onwards.",
        H("Locating colorings of finite projective planes"),
        Blocks(
            Definition("incidenceGraph", "The incidence graph",
                "For point and line types with a membership relation, take their disjoint sum as vertices. A point and a line are adjacent exactly when incident. Each side is independent."),
            Definition("neighborColors", "Neighbor colors",
                "Given a proper coloring C and a vertex v, collect exactly the labels of vertices adjacent to v."),
            Definition("NeighborLocating", "Neighbor-locating predicate",
                "Every pair of distinct vertices in the same class of a proper coloring has distinct neighbor-color sets."),
            Definition("colorDistance", "Distance to an occupied class",
                "For a finite vertex type and an occupied color, take the minimum of the graph distances from the vertex to members of the color fiber."),
            Definition("Locating", "Locating predicate",
                "In a finite graph, every pair of distinct vertices of the same color has unequal distances to at least one occupied color class."),
            Theorem("locating_of_neighborLocating", "Neighbor colors distinguish distances",
                Transfer(),
                "In a finite connected graph a color present in just one neighbor profile is occupied. Properness excludes the common vertex color. The minimum distance is one on the side that sees the color and greater than one on the other."),
            Theorem("incidence_connected", "Connectivity of the incidence graph",
                Connected(),
                "Joining lines connect pairs of points and intersection points connect pairs of lines. One incidence edge joins the two sides."),
            Theorem("exists_locating_coloring", "The two bounds at an explicit order",
                BoundsStatement(),
                "Use the one-sided colorings on the plane and its dual. The two disjoint palettes give a proper coloring, and the incident color profiles distinguish pairs on each side. The distance test follows by connectivity. The count uses the nonempty color classes. At order 256 and above the final two inequalities give the registered bound and its strict improvement on 2q."))));

    private static DocumentBlock Definition(string name, string title, string description) =>
        Describe.Lean(DescribeId.Create("plane-coloring-" + name.ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text(description))), DescribeRole.Definition);

    private static DocumentBlock Theorem(string name, string title, Formula statement, string description) =>
        Describe.Lean(DescribeId.Create("plane-coloring-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(Disp(statement)),
            AssessedProvenance.FromRepo(Source, Prior), Blocks(Paragraph(Text(description))), DescribeRole.Theorem);

    private static Formula V(string name) => F.Id(name);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Bind(Formula v, Formula t) => Seq(Open, v, Sp, Colon, Sp, t, Close);
    private static Formula Instance(string name, params Formula[] args) =>
        Seq(OpenBracket, Call(name, args), CloseBracket, Sp);
    private static Formula AtMost(Formula a, Formula b) => Seq(a, Sp, Le, Sp, b);
    private static Formula Less(Formula a, Formula b) => Seq(a, Sp, Lt, Sp, b);
    private static Formula Add(Formula a, Formula b) => Seq(a, Sp, Plus, Sp, b);
    private static Formula Mul(Formula a, Formula b) => Seq(a, Sp, Cdot, Sp, b);
    private static Formula Group(Formula a) => Seq(Open, a, Close);
    private static Formula And(Formula a, Formula b) => Seq(a, Sp, Land, Sp, b);
    private static Formula Plane(Formula p, Formula l) =>
        Seq(Bind(Seq(p, Sp, l), V("Type")), Sp, Instance("Membership", p, l), Instance("ProjectivePlane", p, l));

    private static Formula Transfer() =>
        Seq(Forall, Sp, Bind(Seq(Vertex, Sp, Label), V("Type")), Sp, Instance("Fintype", Vertex),
            Bind(Graph, Call("SimpleGraph", Vertex)), Sp, Bind(Color, Call("Coloring", Graph, Label)), Comma, Sp,
            Call("Connected", Graph), Sp, Rightarrow, Sp, Call("NeighborLocating", Color), Sp, Rightarrow, Sp,
            Call("Locating", Color));

    private static Formula Connected()
    {
        Formula p = V("P"), l = V("L");
        return Seq(Forall, Sp, Plane(p, l), Comma, Sp, Call("Connected", Call("incidenceGraph", p, l)));
    }

    private static Formula BoundsStatement()
    {
        Formula p = V("P"), l = V("L"), q = V("q"), h = V("h"), a = V("A"), c = V("C");
        Formula palette = Call("Option", Call("Sum", Call("Fin", Add(Mul(D(4), h), D(1))), Call("Fin", h)));
        Formula graph = Call("incidenceGraph", p, l);
        Formula small = Mul(D(2), Group(Add(Mul(D(5), h), D(2))));
        Formula large = Mul(D(2), Group(Add(D(2), Mul(D(1, 6), h))));
        Formula twiceOrder = Mul(D(2), q);
        Formula classes = Call("card", Call("colorClasses", c));
        return new Formula.Aligned([
            Seq(Amp, Forall, Sp, Plane(p, l), Instance("Fintype", p), Instance("Fintype", l), Comma),
            Seq(Amp, Call("let", q, Call("order", p, l)), Comma, Sp,
                Call("let", h, Call("clog", D(2), Add(q, D(1)))), Comma, Sp, Call("let", a, palette), Comma),
            Seq(Amp, AtMost(D(3, 3), q), Sp, Rightarrow, Sp, Exists, Sp,
                Bind(c, Call("Coloring", graph, Call("Sum", a, a))), Comma, Sp,
                And(Call("Locating", c), Call("NeighborLocating", c)), Sp, Land),
            Seq(Amp, And(AtMost(classes, small), Less(small, twiceOrder)), Sp, Land),
            Seq(Amp, Group(Seq(AtMost(D(2, 5, 6), q), Sp, Rightarrow, Sp,
                And(AtMost(classes, large), Less(large, twiceOrder)))))
        ]);
    }
}
