using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover;

internal sealed class SixMassSpectralStabilityDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Spectral concentration from the six address readings",
        H("Spectral concentration from six address readings"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("six-readings-leading-eigenvalue"),
                DeclarationHandle.Create(Owner + ".largest_eigenvalue_from_six_readings"),
                H("Leading eigenvalue from a six-reading residual"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take a trace-one positive semidefinite matrix on the eight addresses with positive first-side, second-side and cross-side masses. The equal-corner shares and the coarse cosine determine the residual for a parameter strictly between zero and one. That residual is nonnegative. When the resulting tail error is below one, it gives a lower bound on the largest eigenvalue.")),
                    Paragraph(Text("In an eight-column Gram factorization, sum and normalize the four row outer products on each side. Their squared and paired Frobenius products reproduce the measured masses and shares. Centering the two families controls a rank-one comparison at some corner. Ordered spectral perturbation and the trace-one condition turn the tail estimate into the claimed leading eigenvalue bound."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("six-readings-interchanged-sides"),
                DeclarationHandle.Create(Owner + ".largest_eigenvalue_from_six_readings_swapped"),
                H("The spectral bound with the two address sides interchanged"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Interchanging the two sides exchanges their measured masses and equal-corner shares and fixes the cross-side entries. The basis permutation preserves positivity, trace and the ordered eigenvalues of the original density, so the same residual test applies in the reverse order."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("six-readings-ninety-seven-percent"),
                DeclarationHandle.Create(Owner + ".half_parameter_certificate"),
                H("A leading eigenvalue above ninety-seven percent"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At parameter one half, a coarse cosine at least one minus one millionth and a residual at most one millionth imply that the largest eigenvalue is strictly above ninety-seven hundredths. The calculation uses positive measured group masses and the fact that their sum is one."))),
                DescribeRole.Theorem))));
}
