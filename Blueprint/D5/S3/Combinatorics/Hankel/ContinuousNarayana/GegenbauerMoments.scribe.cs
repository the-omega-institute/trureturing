using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hankel.ContinuousNarayana;

internal sealed class GegenbauerMomentsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Hankel/ContinuousNarayana/GegenbauerMoments";
    private static readonly LibraryNoteRef Zeng = LibraryNoteRef.Create("D5/L/Algebra/zeng2026continuous");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The unshifted Jacobi moments equal Zeng's continuous Narayana row polynomials.",
        H("Continuous Narayana rows from finite Jacobi powers"),
        Blocks(
            Describe.Lean(DescribeId.Create("continuous-narayana-zeng-row"),
                DeclarationHandle.Create(Module + ".zengRow"),
                H("The explicit row polynomial"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Zeng),
                Blocks(Paragraph(Text("For real θ and natural n, zengRow(θ,n) is the polynomial in ℝ[X] given by summing binom(n,k) · (θ + 1)ₙ / ((θ + 1)ₖ · (θ + 1)ₙ₋ₖ) times Xᵏ over k = 0,…,n. The notation (a)ⱼ means the ascending factorial a(a + 1)⋯(a + j − 1), with (a)₀ = 1. The definition uses Lean's real division for every θ. This is the expression in Zeng's equation (3.2), with the paper's t represented by X."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("continuous-narayana-hankel-moment-equals-zeng-row"),
                DeclarationHandle.Create(Module + ".hankelMoment_eq_zengRow"),
                H("The moment identity at tail zero"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Zeng),
                Blocks(
                    Paragraph(Text("For every real θ ≥ 0 and natural n, hankelMoment(narayanaTailWeights(θ,0),n) = zengRow(θ,n) in ℝ[X]. The moment is the (0,0) entry of the nth power of the Jacobi matrix on vertices 0,…,⌊n/2⌋ with the original edge weights. Together with the row definition this gives Zeng's equations (3.2) and (3.3).")),
                    Paragraph(Text("The proof works with a larger finite truncation and follows each coefficient in row zero of the matrix power. At each height the coefficient recurrence receives one term from the lower column index, two from the diagonal 1 + X, and one from the higher column index. A factorial and rising-factorial expression satisfies this recurrence and its initial values. At height zero it simplifies to the coefficient of the explicit row, including zero outside the degree range."))),
                DescribeRole.Theorem))));
}
