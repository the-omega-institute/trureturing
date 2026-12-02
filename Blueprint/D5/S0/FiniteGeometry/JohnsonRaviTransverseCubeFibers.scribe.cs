using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry;

internal sealed class JohnsonRaviTransverseCubeFibersDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviTransverseCubeFibers";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Transverse cube-fiber accounting",
        H("Transverse cube-fiber accounting"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("johnson-ravi-transverse-cube-fibers"),
                DeclarationHandle.Create(Module + ".with_transverse_cube_fibers"),
                H("Deficits across affine four-dimensional fibers"),
                StatementSource.FromAuthor(Disp(F.Id("x"))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Identify a rank-three span with the ternary cube and adjoin an independent "
                    + "direction. A complementary subspace indexes the affine four-dimensional "
                    + "fibers. Horizontal shifts preserve each of the three cube slices, so "
                    + "their deficits sum across fibers and each directional deficit is bounded "
                    + "by the departing shift deficit. The departing shift cyclically permutes "
                    + "the slices. Its overlap is bounded by the sum of pairwise minima, which "
                    + "makes the slice spread a lower bound for its deficit."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("johnson-ravi-seven-cap-four-fiber"),
                DeclarationHandle.Create(Module + ".seven_exceptional_horizontal_deficit"),
                H("The exceptional seven-shift fiber"),
                StatementSource.FromAuthor(Disp(F.Id("x"))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The seven shifts are zero and three opposite coordinate pairs. At "
                    + "occupancies zero, three and three, saturation of the ordinary deficit "
                    + "bound would force both nonempty slices to attain their score bounds. "
                    + "Each saturated slice supports at most one direction, while the cap "
                    + "of four requires overlap in all three directions. Complementing "
                    + "the fiber handles occupancies twenty-four, twenty-four and twenty-seven."))),
                DescribeRole.Theorem))));
}
