using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Matroids.Spikes;

internal sealed class MoralesCommonTipDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Matroids/Spikes/MoralesCommonTip";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Span dimensions locate a shared line and allow endpoint rescaling in any ambient vector space.",
        H("Recovering the common tip from leg ranks"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("shared-tip-line"),
                DeclarationHandle.Create(Module + ".exists_common_tip"),
                H("A shared nonzero direction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Assume each leg span has dimension two. Fix two distinct anchor legs. The sum of two distinct "
                            + "leg spans has dimension three whenever one leg is an anchor. The sum of three leg spans has "
                            + "dimension four whenever the triple contains both anchors. The one-dimensional intersection of "
                            + "the anchor spans supplies a nonzero vector in every leg span."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("normalized-leg-representatives"),
                DeclarationHandle.Create(Module + ".exists_common_tip_rescaling"),
                H("Normalize the endpoint differences"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Assume also that adjoining an endpoint from a different leg to a full leg raises the dimension "
                            + "to three. Each endpoint line avoids the common tip. Rescale the endpoints by nonzero factors so "
                            + "that the first endpoint is the second plus a multiple of the common direction."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("leg-rank-characteristic"),
                DeclarationHandle.Create(Module + ".ringChar_eq_two_of_leg_ranks"),
                H("The leg and transversal obstruction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The all-second family is independent and spans the first endpoint of the first anchor leg. "
                            + "With the leg ranks and the four dependent transversals, normalization makes the rank-one "
                            + "equations applicable over any field. Their characteristic consequence is "),
                        Ref("D5/S3/Combinatorics/Matroids/Spikes/MoralesCharacteristic.ringChar_eq_two_of_allB_switches"),
                        Text("."))),
                DescribeRole.Theorem))));
}
