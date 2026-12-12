using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph;

internal sealed class CommonAnchorPrescribedSignAnglesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/SpectralGraph/CommonAnchorPrescribedSignAngles.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/michelodonnchabasu2026spectralangles");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Spectral angles with prescribed common-anchor signs",
        H("Spectral angles with prescribed common-anchor signs"),
        Blocks(
            Node("IsEdgeSign", "Edge signs", DescribeRole.Definition,
                "A real u is an edge sign exactly when u = 1 or u = −1."),
            Node("SignedSupport", "Prescribed signs on native matrices", DescribeRole.Definition,
                "For every n, return set T and real shift and return sign families, a real (n+1)-square matrix has SignedSupport when it has ExactSupport T, every shift entry A[dst,src] with src+1=dst has positive product with shift[src], and every permitted return to vertex zero has positive product with ret[src]."),
            Node("cycleSign", "Cycle signs", DescribeRole.Definition,
                "For a return from j, multiply ret[j] by the product of shift[k] for k < j. The empty product at the anchor loop is one."),
            Node("signed_spectrum_iff_cycle_products", "Independent positive cycle magnitudes", DescribeRole.Theorem,
                "For every n, return set T omitting Fin.last n, shift and return families with every coordinate an edge sign, and complex z, there exists a real matrix of SignedSupport T with z in its complexified spectrum exactly when there are positive x_j for j in T and positive y with z^(n+1) = Σ_j σ_j x_j z^(n−j) + σ_n y. Here σ is cycleSign.",
                "The native determinant separates all return cycle products. Reading their magnitudes under prescribed signs gives positive x and y. Conversely set every shift to its prescribed sign, every optional return to its sign times x_j, the spanning return to its sign times y, and all forbidden returns to zero. The native determinant then vanishes at z."),
            Node("AngleCriterion", "Scalar criterion at an angle", DescribeRole.Definition,
                "For N=n+1 and q_j=n−j, put s=sin(Nθ), c=σ_n cos(Nθ), b_j=σ_j sin(q_jθ) and a_j=σ_n σ_j cos(q_jθ). AngleCriterion is signedAngleCriterion(s,c,b,a). Its attainable-sum test requires a b_j with b_j s > 0 for s ≠ 0. For s=0 all b_j vanish or both signs occur. The four additional alternatives are s=0 and c>0, some j with b_j s>0 and b_j(c b_j−a_j s)>0, some j with b_j=0 and a_j<0, or some j,k with b_j>0>b_k and −a_j b_k+a_k b_j<0."),
            Node("signed_spectral_angle", "Exact prescribed-sign spectral angle criterion", DescribeRole.Theorem,
                "For every n, T omitting Fin.last n, edge sign families shift and ret, every real θ and each real r>0, there exists an actual real matrix of SignedSupport T shift ret with r exp(iθ) in its complexified spectrum exactly when AngleCriterion T shift ret θ holds. The criterion applies also at grid points and with the empty T.",
                "Positive scaling preserves signed support and multiplies the spectrum by the same radius. At unit radius use the independent cycle products. Real and imaginary parts give b · x = s and c − a · x = y, where y is the positive magnitude of the spanning cycle product. Thus the exact scalar equation and strict cap are equivalent to the existence of x and y, and the scalar equivalence supplies the criterion.",
                resolution: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("michel-odonncha-basu-2026-common-anchor-prescribed-signs"),
                    ResolutionKind.Proved,
                    [DeclarationHandle.Create(Module + "signed_spectral_angle_iff_on_grid_cell")])),
            Node("signed_spectral_angle_iff_on_grid_cell", "Native spectrum on an open grid cell", DescribeRole.Theorem,
                "For every n, T omitting Fin.last n and prescribed shift and return edge signs, take any preconnected U contained in (0,π) and disjoint from angleGrid(n+1), any θ and φ in U, and any positive real radii r and t. Existence of a real matrix with these prescribed signs and eigenvalue r exp(iθ) is equivalent to existence of a real matrix with the same prescribed signs and eigenvalue t exp(iφ).",
                "Apply signed_spectral_angle separately at the two positive radii. The bounded frequencies q_j ≤ N ensure that signed_angle_criterion_iff_on_grid_cell identifies the two criteria. Sine differences have frequencies of absolute value at most N, so all possible sign changes occur at grid points."))));

    private static DocumentBlock Node(string declaration, string title, DescribeRole role,
        string statement, string? proof = null, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("common-anchor-signed-" + declaration.Replace("_", "-").ToLowerInvariant()),
            DeclarationHandle.Create(Module + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            proof is null ? Blocks(Paragraph(Text(statement))) :
                Blocks(Paragraph(Text(statement)), Paragraph(Text(proof))), role,
            openProblemResolutionClaim: resolution);
}
