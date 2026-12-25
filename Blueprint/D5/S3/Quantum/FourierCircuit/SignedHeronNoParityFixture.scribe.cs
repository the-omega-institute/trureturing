using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;
internal sealed class SignedHeronNoParityFixtureDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact Born-sector countermodel to edge-local parity",
        H("Exact Born-sector countermodel to edge-local parity"), Blocks(
            Describe.Lean(DescribeId.Create("mub-born-sector-heron-no-parity"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/SignedHeronNoParityFixture.allStrictSigned"),
                H("All signed edge-local slacks are strict in the exact fixture"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The original strict signed slack theorem is preserved exactly and consumed by the joint rational Gram countermodel."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-fixture-local-not-matched"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/SignedHeronNoParityFixture.actual_fixture_local_not_matched"),
                H("Actual local rational Gram constraints do not imply matched null-line parity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal matrices have unit diagonal, sum three times identity, symmetry, nonnegative quadratic forms, nonzero null axes and unequal squared coordinates on every nonzero null vector. All six local signed slacks are strict simultaneously. The proof consumes exact orthogonality, positive Schur complements and finite coordinate separation; it is not a complex physical quartet witness."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("local-match-claim"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/SignedHeronNoParityFixture.localMatchClaim"),
                H("Local signed Gram tests would force some matched null parity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The historical implication is stated on rational symmetric matrices with nonnegative quadratic forms, unit diagonal, sum three times identity, literal one-dimensional nullspaces and strict signed edge slacks. Its conclusion asks for a nonzero null vector with two matching squared coordinates."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("local-match-refuted"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/SignedHeronNoParityFixture.localMatchRefuted"),
                H("The exact rational Gram fixture refutes the local-to-matched implication"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The explicit fixture satisfies the exact antecedents, including a one-dimensional nullspace in every sector, while every nonzero null line fails every matching pair. No full complex MU phase completion is asserted."))), DescribeRole.Theorem))));
}
