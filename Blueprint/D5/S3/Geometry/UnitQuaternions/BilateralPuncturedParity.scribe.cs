using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class BilateralPuncturedParityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which spin-page differences can disappear whenever even one exposure is omitted?",
        H("Parity is the full interaction invisible on every deletion"),
        Blocks(
            Paragraph(Text("Write w for the route masses of experiment e. A route selects one of the two native bilateral gates at each of m exposures. The physical letter retains the signed standard of each selected gate and all relative right rotations between selected gates. On either page the standards distinguish the bit pattern on the observed coordinates. Reversing the page gives the same letter as complementing that pattern.")),
            Describe.Lean(DescribeId.Create("bilateral-punctured-parity"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/BilateralPuncturedParity.bilateral_punctured_parity"),
                H("A nonzero invisible complete difference requires odd length and half the cube"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("cubeLaw"), Open, F.Id("w"), Comma, Sp, F.Id("experimentRead"), Open, F.Id("e"), Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("For a route S let D(S) be its mass minus its complement's mass. A one-coordinate deletion sums the two incident vertices on the corresponding cube edge. All such deletions have equal page laws exactly when D changes sign on every edge. Starting from the empty route identifies D(S) with its value there times minus one to the cardinality of S. Every further proper projection then has equal mass on both pages. Toggling a missing coordinate pairs the contributing routes in each projection. Applying the same toggle twice restores the original route, so this pairing is a bijection. The same map pairs even and odd vertices in the half-cube count.")),
                    Paragraph(Text("At even length the complete laws must agree. At positive odd length any nonnegative design with distinct complete laws and equal deletion laws occupies at least half of the cube. A uniform law on the even vertices attains that support size, has total mass one and gives disjoint complete laws. The conclusion holds for every finite length without any assumed temporal statistics."))),
                DescribeRole.Theorem))));
}
