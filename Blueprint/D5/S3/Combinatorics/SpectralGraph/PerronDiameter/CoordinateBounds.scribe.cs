using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.PerronDiameter;

internal sealed class CoordinateBoundsDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/dudarov2023image");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Entry bounds and the triangle inequality control the coordinate sum of a nonnegative unit eigenvector.",
        H("Coordinate bounds for a finite distance kernel"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("distance-kernel-squared-coordinate-sum"),
                DeclarationHandle.Create(
                    "D5/S3/Combinatorics/SpectralGraph/PerronDiameter/CoordinateBounds.sq_sum_lower_bound"),
                H("Lower bound for the squared coordinate sum"),
                StatementSource.FromAuthor(Disp(SquaredBound())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Let D be a symmetric real kernel on n ≥ 2 indices with zero diagonal, "
                        + "the triangle inequality and off-diagonal entries in [1, d]. "
                        + "There is a pair of distinct indices, so the entry bounds give d ≥ 1. "
                        + "Let v be a nonnegative unit eigenvector with eigenvalue λ and coordinate sum S. "
                        + "The unit norm and nonnegativity imply S > 0. Summing the eigenvector equations "
                        + "by columns gives λS ≥ (n − 1)S, so λ ≥ n − 1 > 0.")),
                    Paragraph(Text(
                        "For a fixed index i, sum the triangle inequality through i with weights vⱼvₖ. "
                        + "Symmetry and the eigenvector equation give λ = vᵀDv ≤ 2Sλvᵢ, hence 2Svᵢ ≥ 1. "
                        + "The zero diagonal and the upper entry bound give λvᵢ ≤ d(S − vᵢ), "
                        + "so Bvᵢ ≤ dS with B = n − 1 + d.")),
                    Paragraph(Text(
                        "Each product (2Svᵢ − 1)(dS − Bvᵢ) is nonnegative. Its sum is "
                        + "S(2dS² − ((d + 1)n + d − 1)), using Σᵢvᵢ = S and Σᵢvᵢ² = 1. "
                        + "Cancel S to obtain 2dS² ≥ (d + 1)n + d − 1."))),
                DescribeRole.Theorem))));

    private static Formula SquaredBound()
    {
        Formula d = F.Id("d"), n = F.Id("n"), s = F.Id("S");
        return Seq(D(2), Sp, d, Sp, new Formula.Power(s, D(2)), Sp, Geq, Sp,
            Open, d, Sp, Plus, Sp, D(1), Close, n, Sp, Plus, Sp, d, Sp, Minus, Sp, D(1));
    }
}
