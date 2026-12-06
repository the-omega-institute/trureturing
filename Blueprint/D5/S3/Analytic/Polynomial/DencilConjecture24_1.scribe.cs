using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Polynomial;

internal sealed class DencilConjecture24_1Document : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Asymptotics/dencil2026boundarymodulus");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The odd-degree endpoint minimum of Dencil's sign polynomial.",
        H("Dencil Conjecture 24.1"), Blocks(
            Describe.Lean(
                DescribeId.Create("dencil-conjecture-24-one"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Polynomial/DencilConjecture24_1.dencil_conjecture_24_1"),
                H("The endpoint minimum for all odd degrees"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For every odd natural number n ≥ 3 and every real α with 1 < α ≤ 2, "
                    + "the second-kind Chebyshev sign polynomial satisfies Q(α,n)(−1) ≤ Q(α,n)(x) "
                    + "for every real x with −1 ≤ x ≤ 1. This is Conjecture 24.1 in "
                    + "arXiv:2612.04540v1, §24, p. 42.")),
                    Paragraph(Text(
                        "The finite range through degree 23 and the analytic theorem for odd degrees "
                        + "at least 77 leave precisely the 26 odd degrees from 25 to 75. "
                        + "For each of these degrees, the integer checker verifies the "
                        + "2n−1 parameter rows of the cleared polynomial margin, with dyadic "
                        + "subdivision depth at most eight. Signed integer radix identities "
                        + "and coefficient bounds verify the convolution rows. A shared Bernstein "
                        + "transform and contiguous row batches recover the original checker. "
                        + "For the largest degrees, four batches share the same verified tables "
                        + "and compute each subdivision from the edges of a shrinking triangle. "
                        + "Checker soundness supplies the endpoint comparison on the full real intervals.")),
                    Paragraph(Text(
                        "The odd-degree partition is exhaustive. The certificate soundness and "
                        + "the two boundary theorems include α = 2 and both comparison endpoints."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("dencil-2026-odd-degree-endpoint-minimum"),
                    ResolutionKind.Proved)))));
}
