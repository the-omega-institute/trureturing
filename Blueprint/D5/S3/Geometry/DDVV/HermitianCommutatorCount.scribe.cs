using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.DDVV;

internal sealed class HermitianCommutatorCountDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/DDVV/HermitianCommutatorCount.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Explicit Hermitian commutator tensor count", H("Explicit Hermitian commutator tensor count"), Blocks(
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
