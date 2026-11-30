using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.DDVV;

internal sealed class HermitianCommutatorEnergyDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/DDVV/HermitianCommutatorEnergy.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Local Hermitian matrix-unit commutator energies", H("Local Hermitian matrix-unit commutator energies"), Blocks(
            Describe.Lean(
                DescribeId.Create("ddvv-hermitian-commutator-energy-edgeunit"), DeclarationHandle.Create(Owner + "edgeUnit"),
                H("Normalized edge unit"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("For a finite decidable vertex index and a scalar q in a real normed division algebra with norm-preserving star, edgeUnit i j q is the sum of the matrix unit at (i,j) with entry q and that at (j,i) with entry star q, multiplied by the inverse square root of two."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ddvv-hermitian-commutator-energy-frobenius-sq"), DeclarationHandle.Create(Owner + "frobenius_sq"),
                H("Raw Frobenius norm"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("For every square matrix over a normed division ring, the squared scoped Frobenius norm is the double sum of squared norms of its entries."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ddvv-hermitian-commutator-energy-edgeunit-sq"), DeclarationHandle.Create(Owner + "edgeUnit_sq"),
                H("Edge-unit norm"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("For distinct vertices i and j and any scalar q, the squared Frobenius norm of edgeUnit i j q equals the squared scalar norm of q."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ddvv-hermitian-commutator-energy-edgeunit-reverse"), DeclarationHandle.Create(Owner + "edgeUnit_reverse"),
                H("Orientation reversal"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("For every i, j and q, edgeUnit j i (star q) equals edgeUnit i j q."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ddvv-hermitian-commutator-energy-diagonal-edge-energy"), DeclarationHandle.Create(Owner + "diagonal_edge_energy"),
                H("Incident diagonal"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("For distinct i and j, the squared norm of the commutator of the diagonal unit at i and edgeUnit i j q is the squared norm of q."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ddvv-hermitian-commutator-energy-diagonal-disjoint-energy"), DeclarationHandle.Create(Owner + "diagonal_disjoint_energy"),
                H("Disjoint diagonal"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("If i differs from both j and k, the diagonal unit at i commutes with edgeUnit j k q in squared Frobenius energy."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ddvv-hermitian-commutator-energy-same-edge-energy"), DeclarationHandle.Create(Owner + "same_edge_energy"),
                H("Two entries on one edge"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("For i distinct from j and any q and p, the squared commutator norm of edgeUnit i j q and edgeUnit i j p equals one quarter of the sum of the squared norms of q star(p) − p star(q) and star(q) p − star(p) q. The multiplication order is literal also for quaternions."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ddvv-hermitian-commutator-energy-incident-edge-energy"), DeclarationHandle.Create(Owner + "incident_edge_energy"),
                H("Incident edges"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("For three pairwise distinct vertices i, j and k, the squared commutator norm of edgeUnit i j q and edgeUnit i k p is half the product of squared scalar norms."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ddvv-hermitian-commutator-energy-disjoint-edge-energy"), DeclarationHandle.Create(Owner + "disjoint_edge_energy"),
                H("Disjoint edges"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("If i and j each differ from k and l, the squared commutator norm of edgeUnit i j q and edgeUnit k l p is zero."))),
                DescribeRole.Theorem))));
}
