using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout;

internal sealed class Klein64HellingerPhaseGaugeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/PhaseGauge.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Diagonal phase reduction.",
        H("Diagonal phase reduction"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("klein64-hellinger-spanning-forest"),
                DeclarationHandle.Create(Module + "phase_forest_reduction"),
                H("Spanning forest of the nonzero entries"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use a shortest walk to a root in each component of the nonzero support. A diagonal unitary makes the selected parent edges real and nonnegative while preserving the Frobenius norm of the positive spectral part."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("klein64-hellinger-eight-phase-bound"),
                DeclarationHandle.Create(Module + "eight_label_phase_bound"),
                H("Twenty-one possible remaining phases"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For eight labels fix the phases of the seven edges from the first label, allowing zero entries on those edges. There are twenty-one upper-triangular positions left."))),
                DescribeRole.Theorem))));
}
