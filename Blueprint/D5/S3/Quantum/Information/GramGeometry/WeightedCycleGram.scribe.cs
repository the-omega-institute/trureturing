using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.GramGeometry;

internal sealed class WeightedCycleGramDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Positive adjacent weights and a unit closing phase determine feasibility and complex rank on a chordless cycle with prescribed zero nonedges.",
        H("Feasibility and rank of weighted chordless Gram cycles"),
        Blocks(
            Node("cycleGram", "The fixed-zero cycle",
                "Use n = m + 4 labels. In block order, the m + 2 consecutive interior vertices come first and the two endpoints come last. The diagonal is one. Successive interior edges have real weights b, the two path attachments have weights a and c, and the oriented edge from the last endpoint back to the first has entry dz. The reverse entry is d conjugate(z). Every nonedge entry is zero.",
                DescribeRole.Definition),
            Node("interior_posDef", "Positive definiteness of the interior",
                "Suppose the full matrix is positive semidefinite, the first attachment weight is nonzero, and every interior edge weight is nonzero. An interior kernel vector extended by zero at the endpoints has full quadratic form zero, hence is in the full kernel. The first endpoint equation and the successive interior row equations force every coordinate to vanish."),
            Node("posSemidef_iff_residual", "Schur reduction",
                "Under the same nonzero weight hypotheses, the full matrix is positive semidefinite exactly when the interior B is positive definite and the two-endpoint Schur complement is positive semidefinite. For invertible B and attachment columns E, the residual is A − E* B⁻¹ E, with A the endpoint block."),
            Node("rank_eq_add_residual", "Rank under elimination",
                "If B is positive definite, the two invertible block triangular factors reduce the rank to n − 2 plus the rank of the residual."),
            Node("inverse_entries", "The three inverse entries",
                "Let D be the determinant of the interior, L its leading minor of order n − 3, R its trailing minor of the same order, and C its edge product. The first and last diagonal inverse entries are R/D and L/D. The upper corner is σC/D with σ = (−1)^(n−1), since the cofactor minor is lower triangular with the interior weights on its diagonal. This is the endpoint case of Usmani's tridiagonal inverse formula."),
            Node("feasible_iff", "Feasibility at a unit phase",
                "For positive interior weights, positive a and a unit phase z, feasibility requires B positive definite, s and t nonnegative, and st at least d² + ρ² − 2σdρ Re(z). These conditions suffice. Here s = 1 − a²R/D, t = 1 − c²L/D, and ρ = acC/D. The quantity on the right is the squared modulus of d conjugate(z) − σρ."),
            Node("rank_cases", "Exact rank on the feasible set",
                "The rank is n for strict inequality. At equality it is n − 1 if s or t is positive. It is n − 2 exactly when both residual diagonals vanish. These cases exhaust the feasible set."))));

    private static DocumentBlock Node(string name, string title, string prose,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create("weighted-cycle-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), role);
}
