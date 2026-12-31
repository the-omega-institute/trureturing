using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Matrix.Schur;
internal sealed class SparseSchurPhaseFiberDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "SparseSchurPhaseFiber", H("Sparse Schur phase fiber: canonical channel and exact atom locking"), Blocks(
            Paragraph(Text("Consumes protected FiniteKrausChannel and QuantumChannel. Exact phase pinning generalizes the credited AFTD anchored scalar mechanism. The sparse full graph fiber, tracial Clifford classification and ancilla minima remain written and exactly replayed.")),
            Describe.Lean(DescribeId.Create("projector-entry"),
                DeclarationHandle.Create("D5/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber.projector_entry"),
                H("Projector diagonal is a nonnegative Kraus sum"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Projector diagonal is a nonnegative Kraus sum."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diagonal-of-fixed-projectors"),
                DeclarationHandle.Create("D5/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber.diagonal_of_fixed_projectors"),
                H("Fixed basis projectors eliminate every off-diagonal Kraus entry"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Fixed basis projectors eliminate every off-diagonal Kraus entry."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("kraus-schur-action"),
                DeclarationHandle.Create("D5/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber.kraus_schur_action"),
                H("Diagonal Kraus families act by the actual Schur coefficient"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Diagonal Kraus families act by the actual Schur coefficient."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("fixed-projector-channel-schur"),
                DeclarationHandle.Create("D5/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber.fixed_projector_channel_schur"),
                H("Canonical finite Kraus quantum channel is Schur on fixed basis projectors"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Canonical finite Kraus quantum channel is Schur on fixed basis projectors."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("phase-pin"),
                DeclarationHandle.Create("D5/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber.phase_pin"),
                H("Nonzero exact normalized anchor arcs force the two imaginary phases"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Nonzero exact normalized anchor arcs force the two imaginary phases."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("zero-residual-of-mixture"),
                DeclarationHandle.Create("D5/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber.zero_residual_of_mixture"),
                H("Positive-weight Gram residual transfers to every phase atom"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Positive-weight Gram residual transfers to every phase atom."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("locked-phase-atoms"),
                DeclarationHandle.Create("D5/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber.locked_phase_atoms"),
                H("Every phase atom obeys the exact binary lock"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every phase atom obeys the exact binary lock."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("locked-pair-real"),
                DeclarationHandle.Create("D5/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber.locked_pair_real"),
                H("Locked phase pairs give signed real products"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Locked phase pairs give signed real products."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("locked-mixture-real"),
                DeclarationHandle.Create("D5/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber.locked_mixture_real"),
                H("All phase-pinned mixture pair moments are real"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("All phase-pinned mixture pair moments are real."))), DescribeRole.Theorem)
        )));
}
