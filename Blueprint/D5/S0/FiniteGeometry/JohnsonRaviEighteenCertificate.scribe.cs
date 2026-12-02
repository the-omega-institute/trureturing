using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry;

internal sealed class JohnsonRaviEighteenCertificateDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviEighteenCertificate";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Horizontal and transverse bounds for eighteen shifts",
        H("Horizontal and transverse bounds for eighteen shifts"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("johnson-ravi-eighteen-transverse-occupancy"),
                DeclarationHandle.Create(Module + ".strict_deficit_impossible"),
                H("The joint deficit and spread bound"),
                StatementSource.FromAuthor(Disp(F.Id("x"))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The occupancies of the three cube slices in each fiber lie between zero "
                    + "and twenty-seven. Their sum modulo twenty-seven supplies a residue, and "
                    + "their maximum minus their minimum supplies a spread. The local horizontal "
                    + "bound includes two additional units in the exceptional occupancy cases "
                    + "at the stated caps. Eight tables cover the six prefix sizes and the "
                    + "three cap ranges for seven shifts. Local inequalities give a potential "
                    + "by occupancy, residue and spread. The composition inequalities and "
                    + "induction bound the potential for a whole finite family of fibers. "
                    + "The terminal inequalities combine the two budgets to exclude any strict "
                    + "deficit below the eighteen-shift threshold."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("johnson-ravi-eighteen-strong-nine"),
                DeclarationHandle.Create(Module + ".nine_cube_strong_upper"),
                H("The strengthened nine-shift cube profile"),
                StatementSource.FromAuthor(Disp(F.Id("x"))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A symmetric spanning set of nine cube shifts consists of zero and four "
                    + "opposite pairs. If one triple of directions is dependent, normalize "
                    + "the three coplanar directions and split the cube into three planes. "
                    + "The seven plane shifts use the omitted-shift estimate, and the other pair "
                    + "contributes at least twice the spread to the deficit. If all four "
                    + "triples are independent, their bounds sum to three times the total "
                    + "directional deficit with the opposite pairs counted. The rounded average "
                    + "and the earlier nine-shift bound give the stated occupancy row."))),
                DescribeRole.Theorem))));
}
