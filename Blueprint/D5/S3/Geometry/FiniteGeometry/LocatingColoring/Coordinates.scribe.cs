using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry.LocatingColoring;

internal sealed class CoordinateColoringDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/FiniteGeometry/LocatingColoring/Coordinates.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphMetrics/araujo2026moorelocating");
    private static readonly LibraryNoteRef Prior =
        LibraryNoteRef.Create("D5/L/GraphMetrics/blazsiknagy2016partitionplanes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Both improved upper bounds for the graph on the paper's point and line labels.",
        H("The coordinate graph of Araujo-Pardo et al."),
        Blocks(
            Definition("CoordinateLabel", "Point and line labels",
                "Over a field K the affine labels are pairs of elements of K. The other labels are an indexed family with one index per element of K, and one infinity symbol. Points and lines use separate copies of this label type."),
            Definition("coordinateIncidence", "Coordinate incidence",
                "The affine point (x,y) lies on [m,b] exactly when y=mx+b, and on the vertical line L_i exactly when x=i. P_i lies on the lines of slope i and on the line at infinity. P_∞ lies on every vertical line and on the line at infinity. The line at infinity contains no affine points."),
            Definition("coordinateGraph", "The graph on the source labels",
                "The point and line label types form the disjoint sides of a simple graph. Its cross-side adjacency is precisely coordinate incidence."),
            Describe.Lean(DescribeId.Create("projective-coordinate-isomorphism"),
                DeclarationHandle.Create(Prefix + "coordinateGraphIso"), H("The homogeneous coordinate isomorphism"),
                StatementSource.FromAuthor(Disp(IsoStatement())), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Write R for the projectivization of triples over K. The point representatives are [x:y:1], [1:i:0], and [0:1:0]. The line representatives are [−m:1:−b], [1:0:−i], and [0:0:1].")),
                    Paragraph(Text("The representatives are pairwise distinct up to scaling on each side and the two finite counts agree. All cross-side incidences agree with orthogonality in Mathlib's Configuration.ofField."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("projective-coordinate-coloring-bounds"),
                DeclarationHandle.Create(Prefix + "exists_coordinate_locating_coloring"),
                H("Both locating bounds for the source graph"),
                StatementSource.FromAuthor(Disp(Statement())), AssessedProvenance.FromRepo(Source, Prior),
                Blocks(
                    Paragraph(Text("For every finite field of order q at least 33, the same proper coloring witnesses the locating and neighbor-locating bounds. The occupied color classes are counted. The graphs are connected, so the minimum uses ordinary shortest-path distance.")),
                    Paragraph(Text("Pull the coloring back through the coordinate isomorphism. The field size is the projective-plane order. The final two inequalities give the registered bound for q at least 256. Question 2 in §5 also asks about the prime powers from 6 through 32."))),
                DescribeRole.Theorem))));

    private static DocumentBlock Definition(string name, string title, string description) =>
        Describe.Lean(DescribeId.Create("projective-coordinates-" + name.ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text(description))), DescribeRole.Definition);

    private static Formula V(string name) => F.Id(name);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Bind(Formula v, Formula t) => Seq(Open, v, Sp, Colon, Sp, t, Close);
    private static Formula Instance(string name, Formula arg) =>
        Seq(OpenBracket, Call(name, arg), CloseBracket, Sp);
    private static Formula AtMost(Formula a, Formula b) => Seq(a, Sp, Le, Sp, b);
    private static Formula Less(Formula a, Formula b) => Seq(a, Sp, Lt, Sp, b);
    private static Formula Add(Formula a, Formula b) => Seq(a, Sp, Plus, Sp, b);
    private static Formula Mul(Formula a, Formula b) => Seq(a, Sp, Cdot, Sp, b);
    private static Formula Group(Formula a) => Seq(Open, a, Close);
    private static Formula And(Formula a, Formula b) => Seq(a, Sp, Land, Sp, b);
    private static Formula Field(Formula k) => Seq(Forall, Sp, Bind(k, V("Type")), Sp,
        Instance("Field", k), Instance("Fintype", k), Comma);

    private static Formula IsoStatement()
    {
        Formula k = V("K"), r = V("R");
        return Seq(Field(k), Sp,
            Call("let", r, Call("Projectivization", k, new Formula.TypeArrow(Call("Fin", D(3)), k))), Comma, Sp,
            Call("GraphIso", Call("coordinateGraph", k), Call("incidenceGraph", r, r)));
    }

    private static Formula Statement()
    {
        Formula k = V("K"), q = V("q"), h = V("h"), a = V("A"), c = V("C");
        Formula palette = Call("Option", Call("Sum", Call("Fin", Add(Mul(D(4), h), D(1))), Call("Fin", h)));
        Formula small = Mul(D(2), Group(Add(Mul(D(5), h), D(2))));
        Formula large = Mul(D(2), Group(Add(D(2), Mul(D(1, 6), h))));
        Formula twiceOrder = Mul(D(2), q);
        Formula classes = Call("card", Call("colorClasses", c));
        return new Formula.Aligned([
            Seq(Amp, Field(k), Sp, Call("let", q, Call("card", k)), Comma, Sp,
                Call("let", h, Call("clog", D(2), Add(q, D(1)))), Comma, Sp, Call("let", a, palette), Comma),
            Seq(Amp, AtMost(D(3, 3), q), Sp, Rightarrow, Sp, Exists, Sp,
                Bind(c, Call("Coloring", Call("coordinateGraph", k), Call("Sum", a, a))), Comma),
            Seq(Amp, And(Call("Locating", c), Call("NeighborLocating", c)), Sp, Land, Sp,
                And(AtMost(classes, small), Less(small, twiceOrder)), Sp, Land),
            Seq(Amp, Group(Seq(AtMost(D(2, 5, 6), q), Sp, Rightarrow, Sp,
                And(AtMost(classes, large), Less(large, twiceOrder)))))
        ]);
    }
}
