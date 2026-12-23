using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class CyclicCandidatesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CyclicCandidates.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Complete candidate generation for cyclic rows.",
        H("Joining partial rows"),
        Blocks(
            Describe.Lean(DescribeId.Create("cyclic-candidates"),
                DeclarationHandle.Create(Prefix + "candidates_complete"),
                H("No compatible row is lost"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Split the six translations into two triples. The fixed zero column belongs to the first half. For each allowed step triple, the dot product test forces the right residue to equal the complement of the left residue. Equal keys follow the same twelve binary partitions and survive the full equality check at the leaf. Thus every compatible row appears in the joined list."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CyclicCorrelation"))]));
}
