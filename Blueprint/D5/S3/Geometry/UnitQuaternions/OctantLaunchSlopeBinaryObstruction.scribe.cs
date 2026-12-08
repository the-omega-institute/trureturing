using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class OctantLaunchSlopeBinaryObstructionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/OctantLaunchSlopeBinaryObstruction.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three native equal-clock mirror pairs obstruct every fixed Boolean encoding of the real launch slope.",
        H("A binary obstruction for the full launch slope"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("octant-launch-slope-binary-claim"),
                DeclarationHandle.Create(Module + "claim"),
                H("A fixed Boolean encoding of the scalar launch slope"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The launch slope is the real quotient of the third coordinate by the "
                    + "second coordinate of the first pivot. The claim asks for a single function "
                    + "from the reals to Bool whose values differ between each eligible schedule "
                    + "and its reflected reverse. The function is fixed across the catalogue and "
                    + "may depend on the full slope."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("octant-launch-slope-binary-refutation"),
                DeclarationHandle.Create(Module + "result"),
                H("Three conflicting scalar slopes require three values"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Use zero-based child addresses in the frozen order. The schedule "
                        + "(100,333) and its mirror (333,011) require different values at 1/7 and 1. "
                        + "The schedule (200,333) and its mirror (333,211) require different values "
                        + "at 7 and 1. The schedule (100,211) and its mirror (200,011) require "
                        + "different values at 1/7 and 7. The native pivot sums at 011, 100, 200, "
                        + "211 and 333 are (7,5,1), (5,7,1), (5,1,7), (1,5,7) and (8,8,8).")),
                    Paragraph(Text(
                        "Lean checks the three memberships in the eligible catalogue and verifies "
                        + "the real quotients. The three pairwise inequalities among Boolean values "
                        + "then give a contradiction. The witness rules out arbitrary Boolean "
                        + "colorings even when the encoder can use every observed scalar slope. "
                        + "The book records the three slope conflicts at "
                        + "https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7400389230."))),
                DescribeRole.Theorem))));
}
