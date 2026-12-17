using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.GramGeometry;

internal sealed class RealFiveByFiveLeadingSpectrumDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Leading covariance eigenvalues of real five-by-five norm compositions.",
        H("Leading eigenvalues of real five-by-five norm compositions"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("first-covariance-eigenvalue"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveLeadingSpectrum.top_eigenvalue_le_five"),
                H("The first eigenvalue is at most five"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For two five-dimensional inputs and any nonempty finite output, " +
                    "norm composition makes every unit output slice a contraction. " +
                    "Its squared Frobenius norm is at most five, including the slice " +
                    "along the leading covariance eigenvector."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("second-covariance-eigenvalue"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveLeadingSpectrum.second_eigenvalue_le_four"),
                H("The second eigenvalue is at most four"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For output dimension at least two, the unit circle in the leading " +
                    "two-dimensional eigenspace contains a singular slice. Its determinant " +
                    "has opposite signs at antipodal points unless one is already zero. " +
                    "The singular contraction has squared Frobenius norm at most four."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("contracting-slice-covariance-trace"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveLeadingSpectrum.contraction_slice_covariance_trace_le"),
                H("Contracting slices give a covariance trace bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "If every unit direction gives a contracting five-by-five slice, the largest " +
                    "covariance eigenvalue is at most five and all others are at most four. " +
                    "In dimension m at least two, the trace is therefore at most 4m + 1. " +
                    "The rectangular Gram bound applies this estimate after output compression."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("fifth-covariance-eigenvalue"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveLeadingSpectrum.fifth_eigenvalue_bound"),
                H("The fifth eigenvalue is bounded by the first"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For output dimension at least five and leading covariance eigenvalue λ₁ ≥ 4, " +
                    "the fifth eigenvalue is at most 4 − 2√(λ₁ − 4). Orthogonal input changes " +
                    "diagonalize the leading slice. The second through fifth eigendirections " +
                    "supply a unit slice with alternating rank at most two, and Bessel's " +
                    "inequality bounds its symmetric part."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("fifth-covariance-squared-trace"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveLeadingSpectrum.fifth_eigenvalue_squared_trace_bound"),
                H("The squared trace sharpens the fifth eigenvalue bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For λ₁ ≥ 4, the fifth covariance eigenvalue is at most 7 − (4 + √(λ₁ − 4))²/5. " +
                    "Summing the squared Bessel inequalities in the symmetric slice eigenbasis " +
                    "retains the square of the leading slice trace by Cauchy–Schwarz."))),
                DescribeRole.Theorem))));
}
