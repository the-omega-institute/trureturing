using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability;

internal sealed class FrameBoundDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/FrameBound";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Leading eigenvalue of a normalized pair of four-row frames",
        H("Leading eigenvalue of a normalized pair of four-row frames"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("four-row-frame-leading-eigenvalue"),
                DeclarationHandle.Create(Owner + ".normalized_frame_bound"),
                H("Residual estimate for the normalized frame spectrum"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let A and B be the sums of two families of four positive semidefinite eight-dimensional matrices. The terms in the second family have rank at most one. The Frobenius norms of A, B and H = √x A + √y B are one, where x and y are nonnegative. Let α and β be the sums of squared term norms. Write c for the trace pairing of A and B and cγ for the sum of the paired term trace pairings.")),
                    Paragraph(Text("For 0 ≤ t < 1, set D = β − 1/4 + t²(α − 1/4) − 2tc(γ − 1/4), d = √(2(1 − c)), and e = (√x + √y)(2√D + d)/(1 − t) + √y d. Then H is positive semidefinite and D ≥ 0. When e < 1, the ratio of the largest eigenvalue of H to its trace is at least √(1 − e²)/(√(1 − e²) + √7 e)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ordered-spectrum-nonnegative-scale"),
                DeclarationHandle.Create(Owner + ".sortedEigen_smul_at"),
                H("Nonnegative scaling of the ordered eigenvalues"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At each index of a finite Hermitian complex matrix, the corresponding ordered eigenvalue of its nonnegative real scalar multiple equals the original ordered eigenvalue times the scalar."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exact-coarse-common-frame"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/FrameBound.exact_coarse_boundary_frame_bound"),
                H("Equal normalized side frames at coarse saturation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two normalized four-row frames with cross trace one have the same sum. The oriented matching share residual is nonnegative and controls the trace-normalized spectral deficit by 1536 times its value. The rank-four bound also covers the larger residual regime."))),
                DescribeRole.Theorem))));
}
