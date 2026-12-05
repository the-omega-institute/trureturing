using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Polygons.ThinRings;

internal sealed class MinimumDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Polygons/ThinRings/Minimum.";
    private static Formula Id(string name) => FormulaDsl.Id(name);
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/mehrdad2026minimum");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp minimum for every positive radius.",
        H("The sharp minimum for every positive radius"),
        Blocks(
            Paragraph(Text("For the normalized real zonotope H_n, let R(n) be its lattice sites outside erosion by the closed "
                + "radius-(n+1) square. Write N(n,p) for the number of sites of R(n) in the closed radius-n box at p, "
                + "E(n) for the real extreme points of H_n, and Q(n)=2n²+2n+1. The center is included in its own count. "
                + "This is the ring in Mehrdad’s question in §7.2.")),
            Describe.Lean(DescribeId.Create("minimum-thin-ring-lower"),
                DeclarationHandle.Create(Module + "thin_ring_lower"),
                H("Every ring center meets the threshold"),
                StatementSource.FromAuthor(Disp(All("n", Natural,
                    ImpliesFrom(PositiveRadius, EveryCenter)))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At radii 1 through 6, the exact halfplanes and row checks transfer the finite count to H_n. At radii "
                      + "n≥7, symmetry moves each center to the lower-left sector while preserving its count. Integral "
                      + "representations give the hull count at each left endpoint, and the two-endpoint row argument gives "
                      + "the lower bound throughout the sector."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("minimum-thin-ring-minimum"),
                DeclarationHandle.Create(Module + "thin_ring_minimum"),
                H("An actual lattice vertex attains the threshold"),
                StatementSource.FromAuthor(Disp(All("n", Natural,
                    ImpliesFrom(PositiveRadius, Binary(EveryCenter, Land, Attains))))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The hull has a lattice extreme point. It belongs to R(n) and has closed count Q(n), so the ring is "
                      + "nonempty and its minimum equals Q(n)."))),
                DescribeRole.Theorem))));

    private static Formula N => Id("n");
    private static Formula Natural => Seq(Mathbb, Grp(Id("N")));

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Some(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Apply(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(Id(name))), [..arguments]);
    private static Formula Member(Formula value, Formula set) => Binary(value, InMacro, set);
    private static Formula ImpliesFrom(Formula premise, Formula body) => Binary(premise, Implies, body);
    private static Formula Binary(Formula left, Formula op, Formula right) =>
        Seq(Open, left, Sp, op, Sp, right, Close);

    private static Formula P => Id("p");
    private static Formula Lattice => Binary(new Formula.Integers(), Times, new Formula.Integers());
    private static Formula PositiveRadius => Binary(D(1), Leq, N);
    private static Formula Ring(Formula n) => Apply("R", n);
    private static Formula Threshold =>
        Seq(D(2), new Formula.Power(N, D(2)), Plus, D(2), N, Plus, D(1));
    private static Formula LowerAt(Formula p) => Binary(Threshold, Leq, Apply("N", N, p));
    private static Formula EveryCenter =>
        Group(All("p", Lattice, ImpliesFrom(Member(P, Ring(N)), LowerAt(P))));
    private static Formula Attains => Some("p", Lattice,
        Binary(Member(P, Ring(N)), Land, Binary(Member(Apply("embed", P), Apply("E", N)), Land,
            Binary(Apply("N", N, P), Eq, Threshold))));
    private static Formula Group(Formula formula) => Seq(Open, formula, Close);
}
