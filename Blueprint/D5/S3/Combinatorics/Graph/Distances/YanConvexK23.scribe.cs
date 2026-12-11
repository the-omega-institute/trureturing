using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances;

internal sealed class YanConvexK23Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Distances/YanConvexK23";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/yanxiehuangxu2026median");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Under the medico and induced K₂,₄ exclusion hypotheses, every induced K₂,₃ is closed under ambient shortest-path intervals.",
        H("Convexity of induced K₂,₃ copies"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("convex-range-of-induced-k23"),
                DeclarationHandle.Create(Module + ".convex_range_of_induced_k23"),
                H("Interval closure of an induced K₂,₃"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Let G be a finite connected simple graph with a medico vertex and no induced K₂,₄. "
                        + "For any induced embedding of K₂,₃, write S for its image. For all x and y in S, "
                        + "the shortest-path interval I_G(x,y) is contained in S. A vertex z lies in that interval "
                        + "exactly when "), Math(F.In(IntervalEquation())), Text(".")),
                    Paragraph(Text(
                        "Distinct vertices in one part of the copy are at distance two, so an interior vertex "
                        + "of their interval is a common neighbor. The two vertices in the smaller part must lie "
                        + "two layers apart in distance from the medico root. An extra common neighbor of that pair "
                        + "would extend the copy to an induced K₂,₄. For a pair in the larger part, the two vertices "
                        + "in the smaller part already supply the unique common neighbor at each possible rank."))),
                DescribeRole.Theorem)),
        []));

    private static Formula IntervalEquation()
    {
        var x = F.Id("x");
        var y = F.Id("y");
        var z = F.Id("z");
        return Equal(Add(Call("d", x, z), Call("d", z, y)), Call("d", x, y));
    }
}
