using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chromatic.EaglesStar;

internal sealed class NonhookSignsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Chromatic/EaglesStar/NonhookSigns";
    private static readonly LibraryNoteRef Eagles = LibraryNoteRef.Create("D5/L/Algebra/eagles2022hchromatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An ordinary nonsingleton block cancels the alternating cutoff factor, giving the nonhook and edgeless signs.",
        H("Signs from ordinary blocks and edgeless sources"),
        Blocks(
            Describe.Lean(DescribeId.Create("graphnonhookcoefficient-corrected"),
                DeclarationHandle.Create(Owner + ".graphNonhookCoefficient_corrected"),
                H("Ordinary block cancellation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Eagles),
                Blocks(Paragraph(Text("An ordinary nonsingleton coarse block cancels the factor from the alternating cutoff. In the wide-star range these contributions vanish."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("starpowercoeff-no-edge-corrected"),
                DeclarationHandle.Create(Owner + ".starPowerCoeff_no_edge_corrected"),
                H("Edgeless sources"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Eagles),
                Blocks(Paragraph(Text("For an edgeless graph the sign correction is (−1)^max(0,N−L). The wide-star expansion is L! times p₁^N and includes the constant L! for the empty graph."))),
                DescribeRole.Theorem))));
}
