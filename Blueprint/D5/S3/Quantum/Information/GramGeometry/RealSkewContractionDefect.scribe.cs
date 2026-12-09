using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.GramGeometry;

internal sealed class RealSkewContractionDefectDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Kernel dimensions give lower bounds on the squared Frobenius loss of real skew contractions.",
        H("Defect of a real skew contraction"),
        Blocks(Describe.Lean(
            DescribeId.Create("skew-trace-defect-lower"),
            DeclarationHandle.Create(
                "D5/S3/Quantum/Information/GramGeometry/RealSkewContractionDefect.skew_trace_defect_lower"),
            H("Odd order and singular even order impose different minimum losses"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let K be a real skew matrix of order n and assume I minus K transpose times K " +
                    "is positive semidefinite. The squared Frobenius loss n minus trace(K transpose " +
                    "times K) is at least one in odd order. In even order it is at least two when K is singular.")),
                Paragraph(Text(
                    "Every nonzero eigenvalue of K transpose times K lies in (0,1], so its trace " +
                    "is at most the rank. In odd order the determinant changes sign at minus K. " +
                    "For a singular matrix of even order, remove a coordinate where a first kernel vector " +
                    "is nonzero. A null vector of the resulting odd principal minor extends to a second " +
                    "independent kernel vector with a zero at that coordinate."))),
            DescribeRole.Theorem))));
}
