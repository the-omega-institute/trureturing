using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Tomography;

internal sealed class HermitianMedianPerturbationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Observer/Tomography/HermitianMedianPerturbation";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Hermitian median perturbation with a low-rank shift",
        H("Hermitian median perturbation with a low-rank shift"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("median-noise-of-rank-shift"),
                DeclarationHandle.Create(Owner + ".median_noise_of_rank_shift"),
                H("Entrywise noise bounds the middle eigenvalue"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let A and E be Hermitian matrices of size 2q+1. Suppose A minus "
                        + "a scalar c times the identity has rank at most q. The noise E has "
                        + "diagonal zero and all off-diagonal entries have norm at most ε. "
                        + "The middle eigenvalue of A+E lies between c−2qε and c+2qε.")),
                    Paragraph(Text(
                        "Gershgorin's theorem bounds the noise eigenvalues in absolute value "
                        + "by the largest row sum. Apply the thresholded Weyl inequality to "
                        + "the shifted matrix and its negative. At most q eigenvalues can "
                        + "cross either boundary. The middle eigenvalue has at least q+1 "
                        + "eigenvalues on each of its two closed sides."))),
                DescribeRole.Theorem))));
}
