using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph;

internal sealed class CommonAnchorSignAngleGridDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/SpectralGraph/CommonAnchorSignAngleGrid.";

    private static readonly LibraryNoteRef MichelODonnchaBasu =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/michelodonnchabasu2026spectralangles");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Constancy of the signed common-anchor angle criterion on the complement of a rational π grid.",
        H("The signed common-anchor angle grid"),
        Blocks(
            Node("grid", "The angle grid", "angleGrid", DescribeRole.Definition,
                "For each natural number N, the grid is the set of all real angles kπ/d "
                + "with natural numbers d and k satisfying 0 < d ≤ N and 0 ≤ k ≤ d. "
                + "It includes both endpoints when N > 0 and is empty when N = 0."),
            Node("criterion", "The signed angle criterion", "signedAngleCriterion",
                DescribeRole.Definition,
                "For any index type, take s and c real and take b and a to be real-valued "
                + "functions on that type. The criterion requires both an imaginary sign "
                + "condition and at least one of four real-cap alternatives.",
                "If s ≠ 0, some j must satisfy b_j s > 0. If s = 0, either every b_j is zero "
                + "or a positive b_j and a negative b_k both occur.",
                "The real-cap alternatives are (1) s = 0 and c > 0, (2) some j has "
                + "b_j s > 0 and b_j(c b_j − a_j s) > 0, (3) some j has b_j = 0 and "
                + "a_j < 0, or (4) some j and k have b_j > 0 > b_k and −a_j b_k + a_k b_j < 0."),
            Node("constancy", "Constancy on a grid cell", "signed_angle_criterion_iff_on_grid_cell",
                DescribeRole.Theorem,
                "Fix any natural N, any index type and natural frequencies q_j ≤ N. "
                + "Fix a real coefficient σ_N and one real coefficient σ_j for each index. "
                + "At angle θ set s = sin(Nθ), c = σ_N cos(Nθ), b_j = σ_j sin(q_j θ) and "
                + "a_j = σ_N σ_j cos(q_j θ). For any preconnected subset U of (0,π) "
                + "disjoint from the grid, and any x and y in U, the criterion at x holds "
                + "if and only if it holds at y. This covers arbitrary real coefficients, "
                + "including zero, and allows the index type to be empty.",
                "For each positive d ≤ N, a zero of sin(dθ) in (0,π) gives θ = kπ/d "
                + "with an integer k between 0 and d. This is a grid point. On U the "
                + "intermediate value theorem therefore keeps the sign of sin(dθ) constant. "
                + "Sine subtraction reduces c b_j − a_j s and −a_j b_k + a_k b_j to fixed "
                + "multiples of sines with frequencies q_j − N and q_j − q_k. The same "
                + "argument applies to their absolute frequencies, using oddness for negative "
                + "frequencies and the identically zero sine at frequency zero.",
                "For a test that compares a cosine when the corresponding sine factor vanishes, "
                + "positive frequency and a nonzero multiplier make the sine equality false "
                + "throughout U. At zero frequency the cosine is one, and at a zero sine "
                + "multiplier the tested cosine term is zero. These cases preserve every test "
                + "in the criterion. The equivalence applies within each open cell, with "
                + "interior grid points evaluated individually by the criterion."))));

    private static DocumentBlock Node(string id, string title, string declaration,
        DescribeRole role, params string[] paragraphs) =>
        Describe.Lean(DescribeId.Create("signed-common-anchor-" + id),
            DeclarationHandle.Create(Module + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(MichelODonnchaBasu),
            Blocks(paragraphs.Select(paragraph => Paragraph(Text(paragraph))).ToArray()), role);
}
