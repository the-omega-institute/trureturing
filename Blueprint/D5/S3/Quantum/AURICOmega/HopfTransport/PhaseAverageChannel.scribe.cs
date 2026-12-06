using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.HopfTransport;

internal sealed class PhaseAverageChannelDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/HopfTransport/PhaseAverageChannel.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform right-phase averaging induces a qubit depolarizing map, with a sharp complete-positivity threshold.",
        H("The Hopf phase average and its Choi threshold"),
        Blocks(
            Describe.Lean(DescribeId.Create("transported-mean"), DeclarationHandle.Create(Prefix + "transportedMean"),
                H("Uniform right-phase preparation"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For unit quaternions L, R and q, average the fixed-axis Hopf readout of "
                    + "L q e^(it) R⁻¹ over t from 0 to 2π, with the measure dt/(2π)."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("phase-average-map"), DeclarationHandle.Create(Prefix + "phaseAverageMap"),
                H("The linear map in the frame before the output rotation"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The depolarizing coefficient c is the i-coordinate of R⁻¹ i R. For every complex "
                    + "two-by-two matrix X, the map sends X to cX + (1-c) Tr(X) I/2."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("phase-average-spec"), DeclarationHandle.Create(Prefix + "phase_average_spec"),
                H("Pair averaging, Bloch action, and complete positivity"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The full-turn mean is c L h(q) L⁻¹, where h(q) = q i q⁻¹. The transported outputs "
                    + "from q and qi have the same equal-weight mean and squared separation 4(1-c²). "
                    + "Before the left rotation, the mean matches the Bloch readout of the "
                    + "depolarizer on the input spinor projector, in the order (k, j, i). "
                    + "The matrix map preserves trace. The normalized Choi matrix has four nonzero Bell "
                    + "eigenvectors whose outer products sum to 2I. The eigenvalues are (1+3c)/4 "
                    + "and three copies of (1-c)/4, counting multiplicity. "
                    + "Complete positivity holds exactly for c at least -1/3."))),
                DescribeRole.Theorem)),
        []));
}
