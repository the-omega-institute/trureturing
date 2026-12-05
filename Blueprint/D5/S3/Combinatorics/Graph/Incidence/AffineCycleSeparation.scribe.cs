using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Incidence;
internal sealed class AffineCycleSeparationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A uniform affine cycle law has a zero-or-signed character readout; its separating masks are explicit parity witnesses.",
        H("Affine cycle separation by even parity probes"), Blocks(
            Describe.Lean(DescribeId.Create("affine-character-moment"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Incidence/AffineCycleSeparation.affineMoment"),
                H("Exact affine character moment"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "Translation by a word on which the character is nontrivial negates the whole sum. For a trivial character the shift's sign survives the uniform average."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("affine-character-disagreement"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Incidence/AffineCycleSeparation.disagree"),
                H("Three witness families for a differing moment"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "Only one side need be tested in the signed-shift family: if that cut is absent on the other side, this is already a discrepancy."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("affine-character-two-parities"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Incidence/AffineCycleSeparation.witness_iff_parities"),
                H("Transpose a pair of edge constraints to vertex parities"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "In a labeled multigraph a cut has even size exactly when its vertex side meets the odd-degree set evenly. Its comparison-mask pairing is the parity against the boundary of that mask. Loops cancel at both ends."))), DescribeRole.Theorem),
            Paragraph(Text("Written application: for two uniform affine cycle laws on shared edge labels, a least-cost even differing moment is a least-cost unanchored absolute-row probe; break cost ties by size and use the nonzero top coefficient on that support. Fundamental cycles of each opposite graph and one shift mask give separate two-parity cut problems. This is not an executable min-cut or a physical CFC claim.")))));
}
