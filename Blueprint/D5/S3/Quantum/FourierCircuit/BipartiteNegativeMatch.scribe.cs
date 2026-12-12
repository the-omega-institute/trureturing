using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;
internal sealed class BipartiteNegativeMatchDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A negative shared within-sector profile obstructs physical two-plus-two transport",
        H("A negative shared within-sector profile obstructs physical two-plus-two transport"), Blocks(
            Describe.Lean(DescribeId.Create("mub-opposed-physical-triples-conjugate"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/BipartiteNegativeMatch.opposed_trip_conjugate"),
                H("Opposite physical Bloch triangles are conjugates"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two Bloch-pair sums are proportional, so the opposite triangle determinants are negatives. The real parts stay equal. Individual sector triples need not be real."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-physical-negative-match-impossible"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/BipartiteNegativeMatch.pauli_negative_match_impossible"),
                H("One matched sector below half excludes the strict physical block"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With both within-block probabilities equal in a sector whose cross probability is below one half, its nonzero oriented triangle is purely imaginary. Conjugate matching of the three cyclic transports then forces cube-real-part constraints in the other sectors. Exact Born norms, three-dimensional Gram rank and flatness contradict both possible positive-shift patterns. The hypotheses retain the signed-plus paired transport condition."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-literal-overlap-internal-degeneracy"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/BipartiteNegativeMatch.ActualBipartiteClosure.literal_cross_overlaps_force_internal_degeneracy"),
                H("The literal oriented overlaps force the within-pair edge to be degenerate"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two crossed Born profiles and class-flipped triangle equations force the crossed factors to agree in orientation. Opposite Pauli triangles conjugate each other, hence the internal edge has zero imaginary part. The common-C3 Galois chart input remains explicit; there is no unrestricted MUB6 claim."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-literal-odd-cross-orientation"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/BipartiteNegativeMatch.OddCrossSigns.actual_odd_orientation_excludes"),
                H("An odd product of crossing orientations is impossible"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For equal ordered crossing Born data, exact physical rank, and the four unflipped opposed triangle equations, a negative product of actual imaginary crossing factors cannot occur. No sector field or externally assumed Galois flip is used."))), DescribeRole.Theorem))));
}
