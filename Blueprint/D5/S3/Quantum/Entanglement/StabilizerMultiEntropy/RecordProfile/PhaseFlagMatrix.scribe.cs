using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.RecordProfile;
internal sealed class PhaseFlagMatrixDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact CFC trace norm of the physical flagged phase-Bell matrix and its two-record readout.",
        H("Phase-Bell record matrices and Fourier readout"),
        Blocks(
            Describe.Lean(DescribeId.Create("physical-phase-bell-outer-product"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/PhaseFlagMatrix.phaseBellDensity_outer"),
                H("Normalize the actual phase-Bell outer products"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The unnormalized phase vectors live on equal-coordinate basis states. Multiplicativity of real phase characters rewrites the resulting weighted outer products as an additive phase expectation."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("full-flag-phase-bell-trace"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/PhaseFlagMatrix.phaseFlagBlockPT_traceNorm"),
                H("Read the trace norm of the full flagged partial transpose"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The partial transpose is a weighted swap on each flag block, so its actual Gram is diagonal. The fibre count cancels the Bell normalization exactly. This calculation uses the existing CFC trace norm and permits any finite flag set, including zero-mass flags."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("phase-bell-two-record-max"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/PhaseFlagMatrix.phaseTwoRecord_traceNorm"),
                H("Two records give a maximum of two Fourier amplitudes"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two flag masses are the half-sum and half-difference of a prior and its signed version. Summing their absolute Fourier amplitudes gives the larger of the two magnitudes at every frequency."))),
                DescribeRole.Theorem))));
}
