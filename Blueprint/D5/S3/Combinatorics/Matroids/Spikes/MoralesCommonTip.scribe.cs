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
                    Paragraph(Text("Adjoining either endpoint of the first anchor to the second anchor span gives dimension three. "
                            + "For endpoints of every other leg, use the first anchor span. These ranks exclude each endpoint "
                            + "from the common tip line. Rescale each first endpoint by a nonzero factor to express it as the "
                            + "second endpoint plus a nonzero multiple of the common direction."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("leg-rank-characteristic"),
                DeclarationHandle.Create(Module + ".ringChar_eq_two_of_leg_ranks"),
                H("The leg and transversal obstruction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The all-second family is independent. A nontrivial relation on the normalized all-first "
                            + "family expresses a scalar multiple of the common tip as a combination of second endpoints. "
                            + "The scalar is nonzero by independence, so the common tip lies in their span. The four dependent "
                            + "transversals give the characteristic consequence in "),
                        Ref("D5/S3/Combinatorics/Matroids/Spikes/MoralesCharacteristic.ringChar_eq_two_of_allB_switches"),
                        Text("."))),
                DescribeRole.Theorem))));
}
