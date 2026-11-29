using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Walks.Q61Rotation;

internal sealed class Q61PartitionedRotationSlackDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Walks/Q61Rotation/PartitionedRotationSlack";
    private const string Digest = "Integrated Bellman slack and endpoint mismatch bounds for partitioned rotations.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, Digest, "evidence-not-specified-by-formal-manifest",
            Anchor.ParseCanonical("mathlib/module/Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic")),
        H("Integrated slack for a partitioned rotation"),
        Blocks(
            Paragraph(Text("A positive duration and center gain are constant within each cell. Two blocks of cells cover the lifted rotation interval. https://github.com/the-omega-institute/trureturing-source-theories/pull/65")),
            Describe.Lean(
                DescribeId.Create("nonnegative-slack-from-subsolution"),
                DeclarationHandle.Create(Module + ".nonnegativeSlack_of_subsolution"),
                H("Uncut min-plus steps induce cell slack"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A cell label supplies the duration and center gain. A lifted point "
                    + "in its zero-penalty guard with the specified translated successor converts the "
                    + "physical Bellman subsolution into nonnegative cell slack."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sum-integral-slack"),
                DeclarationHandle.Create(Module + ".sum_integral_slack"),
                H("The translated potential terms cancel"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two translations partition the same interval on the source and target sides. The net slack is the rate gap times the positive total duration mass."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("rotationrate-le"),
                DeclarationHandle.Create(Module + ".rotationRate_le"),
                H("The weighted rotation rate is a lower bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If every cell has nonnegative Bellman slack, the candidate coefficient is at least the total gain mass divided by the total duration mass."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("totalslacks-eq-zero-at-rotationrate"),
                DeclarationHandle.Create(Module + ".totalSlacks_eq_zero_at_rotationRate"),
                H("Equality forces both integrated slacks to vanish"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At the weighted rotation rate both blocks separately have zero integrated slack."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("adjacent-centered-eq"),
                DeclarationHandle.Create(Module + ".adjacent_centered_eq"),
                H("Adjacent centered gains agree at equality"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Continuity and vanishing integrated slack force pointwise equality on each closed cell, including its shared boundary with an adjacent cell."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cut-mismatch-bound"),
                DeclarationHandle.Create(Module + ".cut_mismatch_bound"),
                H("A mismatch at a cut forces positive slack area"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A half-Lipschitz potential makes each slack function one-Lipschitz. The cell with larger endpoint slack pays an area lower bound controlled by the gap and that cell's width."))),
                DescribeRole.Theorem))));
}
