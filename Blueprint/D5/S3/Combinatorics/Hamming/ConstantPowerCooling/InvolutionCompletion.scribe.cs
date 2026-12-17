using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class InvolutionCompletionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/InvolutionCompletion.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Unique completion of large linear packings under a free involution.",
        H("Completing a packing by orbits"),
        Blocks(
            Describe.Lean(DescribeId.Create("free-involution-completion"),
                DeclarationHandle.Create(Prefix + "free_involution_completion"),
                H("An invariant extension unique among all full extensions"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "On 112 points, take a linear family of 104 to 112 eleven-sets preserved "
                    + "by a fixed-point-free involution. Any two full extensions share at least "
                    + "104 blocks, so rigidity forces equality even without symmetry. Below 112 "
                    + "blocks the pair lemma gives two new disjoint blocks exchanged by the "
                    + "involution. At 111 blocks each would separately complete the packing, "
                    + "contradicting uniqueness. Otherwise insert both and induct on the deficit."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ReplicationTen")),
         DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CompletionRigidity"))]));
}
