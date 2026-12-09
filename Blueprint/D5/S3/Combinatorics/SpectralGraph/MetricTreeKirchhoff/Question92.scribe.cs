using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff;

internal sealed class Question92Document : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Question92.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/pinedaetal2026spinalfiedler");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every opposite extremum pair of a first positive real Kirchhoff eigenfunction realizes the diameter of a finite metric tree admitting a diametral spine.",
        H("Kirchhoff eigenfunction extrema on finite metric trees"),
        Blocks(
            Node("operator", "The real L² Kirchhoff Laplacian", "kirchhoffLaplacian",
                "Take a finite simple tree with positive lengths on its unoriented edges. The space has one real Lebesgue L² factor on each closed edge interval. A domain representative has a common vertex value, absolutely continuous edge values and first derivatives, square-integrable second derivatives, and zero sum of outward first derivatives at every vertex. The operator takes the negative second derivative on each edge. The representative independence follows from the edgewise almost-everywhere equality and continuity of the value and derivative.",
                DescribeRole.Definition),
            Node("spectrum", "Positive operator eigenvalues", "l2PositiveSpectrum_eq_operator",
                "The positive spectrum predicate is precisely the set of positive real scalars admitting a nonzero L² eigenvector in the given domain.",
                DescribeRole.Theorem),
            Node("existence", "Existence of a least positive eigenvalue", "diametral_tree_exists_first_l2_eigenvalue",
                "Assume an isometric copy of the closed interval [0,D], with D positive, bounds all graph-point distances by D and contains every vertex of degree at least three. The set of positive real L² Kirchhoff eigenvalues has a least element.",
                DescribeRole.Theorem),
            Node("extrema", "Question 9.2 for finite metric trees", "first_l2_kirchhoff_eigenfunction_all_extrema",
                "For every such finite tree and diametral interval, every nonzero real L² eigenfunction at the least positive eigenvalue and every pair of points attaining its global maximum and global minimum have distance equal to the diameter of the actual glued graph. Graph values are the continuous domain representative including all vertex traces. All pairs are quantified, including ties and every vector in a possibly multiple first eigenspace. "
                + "The metric is the least length of chains of closed edge segments. The proof identifies the positive operator eigenvalues with the classical spectrum using both directions of the mode correspondence. Off-spine components become separately indexed pendants of lengths at most the minimum of the two distances along the spine to its ends. "
                + "Below π/D the shooting transfer alternates rotations and pendant shears, and endpoint comparison characterizes equality at tied extrema. The attachment-free interval and the resonant midpoint star at π/D are handled by their own trace and coefficient calculations. The pointwise and distance-preserving maps transfer the result back to the original graph, retaining arbitrary subdivisions and orientations. "
                + "The domain is the one-dimensional absolutely continuous representative characterization of the Sobolev domain. The checked theorem uses the least positive real eigenvalue. A separate distributional H² characterization and a spectral-theoretic proof of nonnegativity or self-adjointness are outside the checked claims.",
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("pineda-etal-2026-question-9-2-metric-tree-kirchhoff"),
                    ResolutionKind.Proved))),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("metric-kirchhoff-" + id),
            DeclarationHandle.Create(Owner + declaration), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role, resolution);
}
