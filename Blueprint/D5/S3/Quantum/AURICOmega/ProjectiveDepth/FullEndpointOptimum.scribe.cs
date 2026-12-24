using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.ProjectiveDepth;

internal sealed class FullEndpointOptimumDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/ProjectiveDepth/FullEndpointOptimum";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Optimal depth decisions from two projective preparations.", H("Optimal depth decisions from two projective preparations"), Blocks(
            Describe.Lean(DescribeId.Create("hurwitz-word-full-endpoint-optimum"),
                DeclarationHandle.Create(Owner + ".shared_word_full_endpoint_optimum"),
                H("The identity and a half turn attain the complete-endpoint optimum"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026projectivedepth")),
                Blocks(Paragraph(Text("Loning’s endpoint derivation gives mass (1-p)^2 to the same pairs of nonzero residues that support the short law. The standard equal-prior likelihood comparison gives the upper bound. No endpoint experiment exceeds 1-(1-p)^2/2 with equal priors. Projective readings at the identity and one axial quaternion attain this value for every compared depth d at least two. An optimal decision predicts the longer route exactly on pairs with at least one axial side. [Source argument](https://github.com/the-omega-institute/trureturing-experiments/blob/448cc098bee4cd2d0d6b2b617d548f8f70d6e5c1/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/projective-depth.md)."))),
                DescribeRole.Theorem))));
}
