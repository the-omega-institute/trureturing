using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling;

internal sealed class WeightedToleranceShareDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Allocation of a small tolerance at scale one",
        H("Moving tolerance from the inner reading to the anchor"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-anchor-transfer-at-one"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceShare"
                    + ".weighted_anchor_transfer_at_one"),
                H("Scale-one comparison under anchor transfer"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix positive outer tolerance γ and total tolerance ρ = γη³ with "
                        + "0 < η ≤ 1/168. At scale one, compare the optimal three-reading "
                        + "design with inner tolerance ρ and anchor tolerance zero to the "
                        + "design with these two tolerances interchanged. For any such pair of "
                        + "optimizers, the inner ratio and the original inverse cost both strictly decrease.")),
                    Paragraph(Text(
                        "Both optimizers reach the outer endpoint. Transferring the tolerance "
                        + "to the anchor subtracts ρ times a positive function of the inner "
                        + "ratio. The two optimality inequalities compare its values at the "
                        + "two optima. Its strict decrease through inner ratio 1/3, together "
                        + "with the localization of the anchor-only inner ratio, orders the two ratios. "
                        + "A common interior ratio would give two vanishing derivatives. "
                        + "The subtracted function has a nonzero derivative there."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedOuter")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedVanishingAnchor"))
        ]));
}
