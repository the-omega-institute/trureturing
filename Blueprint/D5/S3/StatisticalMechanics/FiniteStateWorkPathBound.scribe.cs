using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics;

internal sealed class FiniteStateWorkPathBoundDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/StatisticalMechanics/FiniteStateWorkPathBound";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Entropy/merhav2026individualwork");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Gibbs diagonal floor yields a strict coefficient in the finite cascade work bound.",
        H("Finite path bounds for information engines"),
        Blocks(
            Describe.Lean(DescribeId.Create("excluded-diagonal-mass"),
                DeclarationHandle.Create(Module + ".blockRestriction_colSum_le"),
                H("Restricting the input block loses diagonal mass"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For a finite column-stochastic matrix on block and memory pairs, fix the incoming "
                    + "block and the outgoing memory. The sum over the incoming memories and outgoing blocks "
                    + "is at most M minus (M minus one) times delta, where M is the number of blocks and "
                    + "delta is a nonnegative uniform lower bound on the diagonal. Each other block excludes "
                    + "its own diagonal entry from the associated column."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("segment-first-physical-path-sum"),
                DeclarationHandle.Create(Module + ".physical_pathSum"),
                H("The physical path sum contracts to memory transfers"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For a deterministic block list and any joint initial memory weights, the finite sum "
                    + "of the path probabilities times exp of the real tilt times the extracted work equals "
                    + "the initial row times the ordered product of block-restricted transfer matrices times "
                    + "the all-ones column. Each cycle contributes its endpoint energy increment in units "
                    + "of kT. The deterministic switch at the start of each segment loads the input block, "
                    + "retains memory and contributes zero work. This is the segment-first ordering of "
                    + "Merhav, arXiv:2611.33984v1, Section 3 and Appendix D."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("path-probability-mass"),
                DeclarationHandle.Create(Module + ".tapePathProbability_sum"),
                H("The finite path law preserves the initial mass"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Summing the probability products over the initial memory and all successive states "
                    + "gives the sum of the initial memory weights. The zero tilt reduces each cycle to "
                    + "its row-stochastic kernel."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("finite-mean-work-upper-bound"),
                DeclarationHandle.Create(Module + ".meanWork_le"),
                H("The finite mean-work bound has a strict per-block coefficient"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Fix any finite cascade of Gibbs-balanced endpoint kernels with strictly positive "
                    + "diagonal floors and a normalized joint initial memory law. With M greater than one "
                    + "blocks, S memory states and J input blocks, the mean extracted work in units of kT "
                    + "is at most log S plus J times log lambda. Here delta is the product of the stage "
                    + "floors and lambda equals M minus (M minus one) times delta, so one is at most lambda "
                    + "and lambda is strictly below M. The bound holds for every deterministic block list."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("singleton-memory-mean-work"),
                DeclarationHandle.Create(Module + ".oneStage_meanWork"),
                H("Repeating an input block with singleton memory"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For one stage with singleton memory, a normalized initial law, and J repetitions "
                    + "of the same incoming block, the mean work is J times the mean endpoint energy "
                    + "increment for that block. The deterministic load resets the incoming block at each "
                    + "segment, and the unique memory state carries no information between segments."))),
                DescribeRole.Theorem))));
}
