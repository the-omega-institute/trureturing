using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.DDVV;

internal sealed class HermitianCommutatorCountDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/DDVV/HermitianCommutatorCount.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Explicit Hermitian commutator tensor count", H("Explicit Hermitian commutator tensor count"), Blocks(
            Describe.Lean(
                DescribeId.Create("ddvv-hermitian-commutator-count-edgeunit"), DeclarationHandle.Create(Owner + "edgeUnit"),
                H("Normalized edge unit"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("For a finite decidable vertex index and a scalar q in a real normed division algebra with norm-preserving star, edgeUnit i j q is the sum of the matrix unit at (i,j) with entry q and that at (j,i) with entry star q, multiplied by the inverse square root of two."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ddvv-hermitian-commutator-count-frobenius-sq"), DeclarationHandle.Create(Owner + "frobenius_sq"),
                H("Raw Frobenius norm"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("For every square matrix over a normed division ring, the squared scoped Frobenius norm is the double sum of squared norms of its entries."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ddvv-hermitian-commutator-count-edgeunit-reverse"), DeclarationHandle.Create(Owner + "edgeUnit_reverse"),
                H("Orientation reversal"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("For every i, j and q, edgeUnit j i (star q) equals edgeUnit i j q."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ddvv-hermitian-commutator-count-diagonal-edge-energy"), DeclarationHandle.Create(Owner + "diagonal_edge_energy"),
                H("Incident diagonal"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("For distinct i and j, the squared norm of the commutator of the diagonal unit at i and edgeUnit i j q is the squared norm of q."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ddvv-hermitian-commutator-count-diagonal-disjoint-energy"), DeclarationHandle.Create(Owner + "diagonal_disjoint_energy"),
                H("Disjoint diagonal"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("If i differs from both j and k, the diagonal unit at i commutes with edgeUnit j k q in squared Frobenius energy."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ddvv-hermitian-commutator-count-same-edge-energy"), DeclarationHandle.Create(Owner + "same_edge_energy"),
                H("Two entries on one edge"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("For i distinct from j and any q and p, the squared commutator norm of edgeUnit i j q and edgeUnit i j p equals one quarter of the sum of the squared norms of q star(p) − p star(q) and star(q) p − star(p) q. The multiplication order is literal also for quaternions."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ddvv-hermitian-commutator-count-incident-edge-energy"), DeclarationHandle.Create(Owner + "incident_edge_energy"),
                H("Incident edges"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("For three pairwise distinct vertices i, j and k, the squared commutator norm of edgeUnit i j q and edgeUnit i k p is half the product of squared scalar norms."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ddvv-hermitian-commutator-count-disjoint-edge-energy"), DeclarationHandle.Create(Owner + "disjoint_edge_energy"),
                H("Disjoint edges"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("If i and j each differ from k and l, the squared commutator norm of edgeUnit i j q and edgeUnit k l p is zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ddvv-hermitian-commutator-count-edge"), DeclarationHandle.Create(Owner + "Edge"),
                H("Strict upper triangle"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("For any linearly ordered index type A, Edge A consists of the pairs (i,j) with i strictly less than j."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ddvv-hermitian-commutator-count-unitindex"), DeclarationHandle.Create(Owner + "UnitIndex"),
                H("Matrix-unit coordinates"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("For linearly ordered A and scalar coordinate type K, UnitIndex A K is the disjoint sum of A and Edge A × K."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ddvv-hermitian-commutator-count-matrixunit"), DeclarationHandle.Create(Owner + "matrixUnit"),
                H("Indexed Hermitian units"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("For a scalar family q indexed by K, matrixUnit q assigns a diagonal matrix unit with entry one to the first summand and edgeUnit with the given endpoints and scalar q k to the second."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ddvv-hermitian-commutator-count-card-unitindex"), DeclarationHandle.Create(Owner + "card_unitIndex"),
                H("Number of coordinates"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("For finite linearly ordered A and finite K, the cardinality of UnitIndex A K is card A plus choose(card A,2) times card K."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ddvv-hermitian-commutator-count-tensor-energy"), DeclarationHandle.Create(Owner + "tensor_energy"),
                H("Ordered commutator tensor energy"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("For a finite linearly ordered vertex type A, finite scalar index K with decidable equality, a real normed division algebra with norm-preserving star and a scalar family q of norm-one elements, assume for distinct u and v the sum of squared norms of q(u) star(q(v)) − q(v) star(q(u)) and star(q(u)) q(v) − star(q(v)) q(u) equals eight. Then the sum of squared commutator norms over all ordered pairs of matrixUnit q is beta n(d−1), where beta=card K, n=card A, d=card(UnitIndex A K). Each diagonal row sums to beta(n−1). Each edge-unit row sums to beta n, by counting the edges at each endpoint and correcting the double incidence of the same edge."))),
                DescribeRole.Theorem))));
}
