using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;

internal sealed class PhysicalSchurGuardDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A root-free physical qubit Gram guard for raw RT tables",
        H("A root-free physical qubit Gram guard for raw RT tables"), Blocks(
            Describe.Lean(DescribeId.Create("rt-physical-schur-raw-positive-anchor"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalSchurGuard.raw_physical_iff_guard"),
                H("A positive raw minor and the cleared residual exactly certify actual complex spinors"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Start with raw entries and real diagonals a,c at two anchors. The first diagonal a and the raw principal minor a c minus the squared modulus of the cross entry must both be positive. The cleared Schur identity is necessary by the literal two-column Lagrange identity and sufficient by explicitly rebuilding a pair of complex coordinates for each ray. The test itself has neither division nor roots. Only the realizing witness uses square roots. Orthogonal anchors are allowed."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-physical-schur-complement-only"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalSchurGuard.raw_physical_iff_complement"),
                H("The complementary residual block decides physical realization"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The polynomial residual already vanishes along the selected anchor rows and columns once their real diagonals and Hermitian symmetry are fixed. A positive first diagonal and positive anchor minor suffice to reduce the realization test to the complementary residual. For four records and two distinct anchors this is a two-by-two Hermitian block."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-physical-schur-singular-fallback"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalSchurGuard.raw_physical_iff_pivot_or_rankOne"),
                H("One positive diagonal gives an exhaustive raw two-spinor test"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Choose the first anchor on any positive diagonal. Physical data have either a second anchor with positive minor and a vanishing cleared residual, or a literal one-row factorization. For actual spinors the minors are squared wedges; when none is positive, all wedges to that anchor vanish, so there is no singular inverse."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-physical-schur-normalize-witness"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalSchurGuard.normalize_raw_physical"),
                H("Positive diagonals lift raw realizations to normalized physical qubits"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Dividing reconstructed spinors by the square roots of their actual positive diagonal masses realizes precisely the normalized table. This supplies the normalized spinors used in the one-oriented-triangle readout."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-physical-schur-cycles-from-raw-readouts"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalSchurGuard.normalized_cycles_eq_of_raw_readouts"),
                H("A maximal oriented triangle determines the normalized cycles of positive raw tables"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Both raw tables must admit a two-spinor realization and have positive diagonals. Compute the principal minor from the entries two times the squared normalized overlap minus one. Equality of all normalized squared overlaps and of the imaginary part at a common maximal pivot then gives equality of every normalized complex cycle. The proof uses the zero-volume branch when that minor vanishes."))), DescribeRole.Theorem))));
}
