using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.LabelledQubit;

internal sealed class PhysicalLimitsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Under the critical conditional row law, the real matrix orbit has unit trace and the three single-sheet purity limits on one event for all six families.",
        H("Almost-sure trace purity of the real matrix orbit"),
        Blocks(
            Paragraph(Text("The matrix orbit starts at the prepared density. At each step it dephases in the selected vertex frame at critical retention, squares the resulting four-by-four matrix, and divides by the trace of that square. Induction with the matrix beat identifies each iterate with the density of the signed Bloch orbit.")),
            Describe.Lean(
                DescribeId.Create("critical-trace-purity"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalLimits.critical_trace_purity"),
                H("Joint almost-sure limits for all six families"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Fix any previous row and any nonzero real signed amplitude vector whose squared radius is at most one. Almost every row stream under the conditional law of that previous row satisfies the following jointly for every row and column family. The matrix has trace one at every natural time. With purity defined as the trace of the square, its lower limit is one quarter, its upper limit is one half, and the average of the first n purities tends to one quarter as n tends to infinity.")),
                    Paragraph(Text("The probability-one event comes from the scalar critical radius and purity theorem. At each iterate the matrix trace of the square equals the scalar population purity, so the same event serves each matrix family."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("center-matrix-orbit"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalLimits.center_matrix_orbit"),
                H("The matrix center is fixed at every time"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every row stream, family and natural time, the matrix trajectory from zero signed amplitude stays at the initial density, one quarter of the identity. The trace of its square is always one quarter."))),
                DescribeRole.Theorem))));
}
