using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class BilateralThreeShutterParityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Can all three two-exposure laws agree while a three-exposure record identifies the spin page?",
        H("Four routes through two native bilateral gates"),
        Blocks(
            Paragraph(Text("Use gate 2 for bit zero and gate 49 for bit one. Their outputs on the scalar unit are opposite nonzero quaternions. The normalized relative right rotor acts on the three imaginary axes by minus, plus and minus. Complementing two selected bits preserves the entire observed relative rotation. The instrument keeps the signed standards and every pairwise relative rotation in the chosen exposures.")),
            Describe.Lean(DescribeId.Create("bilateral-three-shutter-parity"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/BilateralThreeShutterParity.bilateral_three_shutter_parity"),
                H("Four positive routes are necessary and sufficient for the separation"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("shutterLaw"), Open, F.Id("w"), Comma, Sp, F.Id("pageRead"), Open, F.Id("w"), Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Give weight one quarter to each three-bit even-parity word. Each choice of two exposures has a uniform bit pair, so reversing the spin page leaves every probability on the actual pair letters unchanged. The complete signed standards identify the three bits, with all three relative right rotations retained. The two pages have disjoint supports on actual letters and total variation one.")),
                    Paragraph(Text("For any nonnegative weights on the same two-address routes, equality of the three two-exposure laws implies symmetry of each corresponding bit marginal. The difference between a word's mass and its complement's mass flips sign when any single bit changes. A nonzero difference for a three-exposure letter therefore gives the same nonzero discrepancy on all four even routes. Each complementary pair must contain a positive route. This proves the lower bound for all distinguishable complete laws, including partially overlapping ones."))),
                DescribeRole.Theorem))));
}
