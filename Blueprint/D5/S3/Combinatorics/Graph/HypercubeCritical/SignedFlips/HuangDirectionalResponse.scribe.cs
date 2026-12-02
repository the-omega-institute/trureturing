using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.SignedFlips;

internal sealed class HuangDirectionalResponseDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/Graph/HypercubeCritical/SignedFlips/HuangDirectionalResponse.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exterior defect determines the directional response Gram deficit.",
        H("Directional responses of the Huang operator"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("huang-directional-response-shifted"),
                DeclarationHandle.Create(Prefix + "shifted"),
                H("Shifted Huang operator"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On the critical cube Q_(d²), the shifted operator is M = dI − H, "
                    + "where H is the ambient signed Huang adjacency."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("huang-directional-response-exterior-gram"),
                DeclarationHandle.Create(Prefix + "exterior_response_gram"),
                H("The exterior response Gram identity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let H f = d f and let a = d Γᵢ f − f and b = d Γⱼ f − f. "
                        + "Suppose u and v are supported on C and M u and M v agree with a and b "
                        + "on C. Then ⟨M u − a, M v − b⟩ = ⟨a,b⟩ − 2d ⟨u,b⟩.")),
                    Paragraph(Text("The operator M is symmetric, M² = 2d M, and the coordinate "
                        + "anticommutators give M a = 2d a and M b = 2d b. Support of u and v "
                        + "reduces the internal pairings to the prescribed responses.")),
                    Paragraph(Text("For a balanced regular support, switching identifies the "
                        + "compression of M with its graph Laplacian. The identity expresses "
                        + "the Gram deficit of Laplacian responses by vectors on the exterior."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/Graph/HypercubeCritical/BalancedCriticalSpectrum"))
        ]));
}
