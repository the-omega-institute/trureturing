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
            Describe.Lean(DescribeId.Create("mub-real-loops-exclude-residual"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/BipartiteNegativeMatch.ResidualElimination.real_loops_exclude_strict_residual"),
                H("Exact complex loops exclude all residual sign and phase cases"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Integer Bezout identities close all eight sign-and-phase branches after the physical scaled profiles are reduced. The global common-C3 supplier that imposes these loop inputs is written, and other support charts remain open."))), DescribeRole.Theorem))));
}
