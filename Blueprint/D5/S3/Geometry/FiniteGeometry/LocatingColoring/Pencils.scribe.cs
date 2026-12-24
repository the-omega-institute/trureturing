using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry.LocatingColoring;

internal sealed class PencilsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/FiniteGeometry/LocatingColoring/Pencils.";
    private static readonly LibraryNoteRef Prior =
        LibraryNoteRef.Create("D5/L/GraphMetrics/blazsiknagy2016partitionplanes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite count and binary labels separate all points by their incident line colors.",
        H("Distinguishing point profiles by line colors"),
        Blocks(
            Describe.Lean(DescribeId.Create("projective-line-color-profile"),
                DeclarationHandle.Create(Prefix + "lineColorProfile"), H("Incident line colors"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For point and line types with a membership relation, the profile of a point x under a line coloring f is the set of labels f(l) for lines l incident with x."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("projective-injective-line-color-profile"),
                DeclarationHandle.Create(Prefix + "exists_injective_lineColorProfile"),
                H("Line colors distinguish all points"),
                StatementSource.FromAuthor(Disp(Statement())), AssessedProvenance.FromRepo(Prior),
                Blocks(
                    Paragraph(Text("The palette A has 4h+1 primary labels, h auxiliary labels, and one fallback. All points on a common base line are possible pencil centers. The non-base lines in different pencils are disjoint.")),
                    Paragraph(Text("Blázsik and Nagy use pencils on the two sides of a projective plane in Theorem 1.6 and §3. Here one side is colored by a separate finite count. For each pair whose first point is off the base, at least 4h selected pencil lines through it miss the second point. A colliding assignment is determined by its restriction to the complement of those lines. The second point sees no omitted line, so its profile determines the omitted bits. There are fewer than 2^(4h) ordered pairs and at most a 2^(-4h) fraction of assignments per pair.")),
                    Paragraph(Text("A base point seeing a primary label sees a private one. In every pencil without a primary label, reserve h distinct lines for that center's binary word. The center bound also implies h ≤ q, so each pencil has enough non-base lines. All primary observations survive and the auxiliary observations distinguish the remaining base points."))),
                DescribeRole.Theorem))));

    private static Formula V(string name) => F.Id(name);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Mul(Formula a, Formula b) => Seq(a, Sp, Cdot, Sp, b);
    private static Formula PlusOne(Formula a) => Seq(a, Sp, Plus, Sp, D(1));
    private static Formula AtMost(Formula a, Formula b) => Seq(a, Sp, Le, Sp, b);
    private static Formula Instance(string name, params Formula[] args) =>
        Seq(OpenBracket, Call(name, args), CloseBracket, Sp);
    private static Formula Bind(Formula v, Formula t) => Seq(Open, v, Sp, Colon, Sp, t, Close);

    private static Formula Statement()
    {
        Formula p = V("P"), l = V("L"), q = V("q"), h = V("h"), f = V("f"), a = V("A");
        Formula sum = Call("Sum", Call("Fin", PlusOne(Mul(D(4), h))), Call("Fin", h));
        return new Formula.Aligned([
            Seq(Amp, Forall, Sp, Bind(Seq(p, Sp, l), V("Type")), Sp,
                Instance("Membership", p, l), Instance("ProjectivePlane", p, l),
                Instance("Finite", p), Instance("Finite", l), Bind(h, V("Nat")), Comma),
            Seq(Amp, Call("let", q, Call("order", p, l)), Comma, Sp,
                Call("let", a, Call("Option", sum)), Comma),
            Seq(Amp, AtMost(PlusOne(Mul(D(4), h)), PlusOne(q)), Sp, Rightarrow, Sp,
                AtMost(PlusOne(q), new Formula.Power(D(2), h)),
                Sp, Rightarrow),
            Seq(Amp, Exists, Sp, Bind(f, new Formula.TypeArrow(l, a)), Comma, Sp,
                Call("Injective", Call("lineColorProfile", f)))
        ]);
    }
}
