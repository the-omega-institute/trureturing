using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Dephasing;

internal sealed class FixedPinchingBoostDefectDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A normalized spin boost gives a state-independent lower bound on the trace-norm defect under fixed pinching.",
        H("Fixed-basis pinching under a normalized spin boost"),
        Blocks(
            Paragraph(Text("Yadin, Ma, Girolami, Gu and Vedral, Phys. Rev. X 6, 041028 (2016), equations (1) to (3), use commutation with dephasing to characterize strictly incoherent Kraus operators. Here a particular invertible normalized filtering action gives a quantitative failure of commutation.")),
            Describe.Lean(
                DescribeId.Create("fixed-pinching-boost-trace-norm-defect"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Dephasing/FixedPinchingBoostDefect.boost_pinching_trace_norm_lower"),
                H("A spin flip witnesses a trace-norm defect on every input state"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let X be a self-adjoint involution with zero diagonal and let the input matrix be positive semidefinite with real trace one. Take real a and b with 0 ≤ b < a and a pinching strength eta in the closed unit interval. Use the normalized filter defined by a I+b X. The trace norm of filtering the pinched state minus pinching the filtered state is at least eta times 2ab/(a²+b²). The X expectation is a fractional linear function of the input expectation. Comparing the two orderings gives the stated lower bound using the trace-norm variational characterization."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("fixed-pinching-boost-trace-norm-attainment"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Dephasing/FixedPinchingBoostDefect.boost_pinching_trace_norm_attained"),
                H("A coordinate state attains the boost defect bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use the eight-dimensional spin flip with a four-dimensional spectator and the pure coordinate input at index zero. For 0 ≤ b < a and every nonnegative eta, the trace-norm defect equals eta times 2ab/(a²+b²). In the physical interval this realizes the all-state minimum from the lower bound. In particular a=5/3, b=4/3 and eta=1/2 give trace norm 20/41."))),
                DescribeRole.Theorem)
        ), []));
}
