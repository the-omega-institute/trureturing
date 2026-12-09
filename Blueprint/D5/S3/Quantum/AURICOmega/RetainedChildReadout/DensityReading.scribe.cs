using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RetainedChildReadout;

internal sealed class DensityReadingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rank-bounded Gram factors characterize the physical tables",
        H("Rank-bounded Gram factors characterize the physical tables"),
        Blocks(Describe.Lean(
            DescribeId.Create("density-retained-gram-equivalence"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RetainedChildReadout/DensityReading.attainable_iff_rank_bounded_gram"),
            H("Rank-bounded Gram factors characterize the physical tables"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Splitting a square-root factor gives Gram matrices with the child rank bound. Stacking rectangular factors and normalizing by the trace gives the converse. The common Gram size is the product of the parent and child sizes."))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("retained-gram-mixtures"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RetainedChildReadout/DensityReading.mix_density_tables"),
            H("Orthogonal direct sums mix two tables"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Scaling each Gram by the square root of its mixture weight gives the desired mixture. The two child dimensions add."))),
            DescribeRole.Theorem))));
}
