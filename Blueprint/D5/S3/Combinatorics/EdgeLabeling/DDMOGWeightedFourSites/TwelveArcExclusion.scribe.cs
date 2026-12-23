using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites;

internal sealed class DDMOGWeightedFourSitesTwelveArcExclusionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A four-site ornament in the original unshifted join has at least thirteen internal arcs.",
        H("Thirteen internal arcs for four occupied sites"),
        Blocks(Describe.Lean(
            DescribeId.Create("ddmog-four-site-thirteen-internal-arcs"),
            DeclarationHandle.Create(
                "D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/TwelveArcExclusion"
                + ".four_sites_thirteen_le"),
            H("The four-site lower bound"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/EdgeLabeling/aceskalortrippergerwilcher2026minimality")),
            Blocks(
                Paragraph(Text("The base and ornament are digraphs on arbitrary finite vertex "
                    + "types. The base has a consecutive DDM labeling. The attachment uses four "
                    + "occupied magnitudes and retains the original integer labels of the active "
                    + "vertices, including any gaps.")),
                Paragraph(Text("At twelve arcs the active successor has cycle lengths (12), "
                    + "(3, 9), or (5, 7). Taking two steps along the successor always gives two "
                    + "orbits. Each step changes the label by the negative weight of the intervening "
                    + "vertex. The weights read on each orbit sum to zero.")),
                Paragraph(Text("The four magnitudes are strictly increasing. Telescoping and the "
                    + "two-to-one multiplicity at each magnitude give two possible majority sign "
                    + "patterns up to reversing the cycles. The first magnitude and the two "
                    + "successive gaps determine the largest magnitude in each pattern.")),
                Paragraph(Text("The orbit equations express label differences as linear forms in "
                    + "these three positive integers. The checker generates the signed words from "
                    + "their multiplicities, fixes the starting positions using cycle rotations, "
                    + "and discards a word if two prefixes force a repeated label. The possible "
                    + "gaps satisfy the homogeneous orbit closure equation. Nonnegative combinations "
                    + "of the rays of this cone justify each linear inequality test.")),
                Paragraph(Text("At each site the two majority labels sum to the minority label. "
                    + "The resulting strict separations give contradictions within an orbit and "
                    + "between pairs directed oppositely across the two orbits. The checker also "
                    + "uses the exact balance and the label cutoff when the minority and one "
                    + "majority vertex share an orbit. These tests exclude every remaining signed "
                    + "word."))),
            DescribeRole.Theorem))));

    private static Formula Statement() => Disp(Seq(
        Call("IsDDMLabeling", F.Id("G"), F.Id("g")), Sp, Land, Sp,
        Call("UnshiftedAttachment", D(4), F.Id("G"), F.Id("g"), F.Id("H"), F.Id("h")),
        Sp, Implies, Sp, D(1, 3), Sp, Le, Sp, Call("edgeCount", F.Id("H"))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
}
