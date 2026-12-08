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
                "Let D be the determinant of the interior, L its leading minor of order n − 3, R its trailing minor of the same order, and C its edge product. When D ≠ 0, the ordinary inverse has first and last diagonal entries R/D and L/D and upper corner σC/D with σ = (−1)^(n−1). The corner cofactor minor is lower triangular with the interior weights on its diagonal. These ordinary inverse entries specialize the theorem on p. 413 of R. A. Usmani, Inversion of a Tridiagonal Jacobi Matrix, Linear Algebra and its Applications 212–213 (1994), 413–414, doi:10.1016/0024-3795(94)90414-6. The Lean theorem is the totalized identity. When D = 0, Lean's matrix inverse is the zero matrix and its divisions by D evaluate to zero."),
            Node("feasible_iff", "Feasibility at a unit phase",
                "For positive interior weights, positive a and a unit phase z, feasibility requires B positive definite, s and t nonnegative, and st at least d² + ρ² − 2σdρ Re(z). These conditions suffice. Here s = 1 − a²R/D, t = 1 − c²L/D, and ρ = acC/D. The quantity on the right is the squared modulus of d conjugate(z) − σρ."),
            Node("rank_cases", "Exact rank on the feasible set",
                "The rank is n for strict inequality. At equality it is n − 1 if s or t is positive. It is n − 2 exactly when both residual diagonals vanish. These cases exhaust the feasible set."),
            Node("realization_iff", "Least complex realization dimension",
                "A family of unit vectors in complex dimension k has the prescribed Gram matrix exactly when that matrix is positive semidefinite and has rank at most k. A Gram factor has the same rank as its Gram matrix. Choosing an orthonormal basis of the span of its columns attains the lower bound, and adding zero coordinates gives the larger dimensions."),
            Node("phase_at_zero_diagonal", "A vanishing residual diagonal",
                "For positive weights and a feasible unit phase, either zero residual diagonal forces the closing modulus to equal ρ and the phase to equal σ. The determinant inequality forces the off-diagonal to vanish."),
            Node("corank_two_iff", "All corank-two cycles",
                "For positive weights and a unit phase, the matrix is positive semidefinite of rank n − 2 exactly when B is positive definite, a = √(D/R), c = √(D/L), d = C/√(LR), and z = σ. The diagonal equations determine the positive square roots and the off-diagonal equation determines the closing modulus and phase."),
            Node("complete_corank_two", "Completion of a positive definite interior",
                "Every positive definite unit-diagonal interior with positive adjacent weights gives positive completed weights. At these weights the only feasible phase is σ and its rank is n − 2."),
            Node("unequal_five_state", "Five distinct moduli",
                "Take the two interior weights to be 1/3 and 1/2. Then D = 23/36, L = 8/9, and R = 3/4. The squared moduli around the cycle are 23/27, 1/9, 1/4, 23/32, and 1/24. The corresponding Gram matrix is realized by unit vectors exactly at phase +1 in dimensions at least three. Arroyo, Castro, and Fillman, Theorem 1.9(b), classify the related five-site closed-gap family up to scaling and cyclic shift."),
            Node("normalized_product", "The oriented product in path gauge",
                "Multiplying the oriented entries around the cycle gives aCcd times z. The modulus of the product is aCcd for positive weights and a unit phase. Division by that modulus recovers z."),
            Node("gauge_raw", "Diagonal unitary normalization",
                "Start with arbitrary nonzero complex entries on the oriented edges, their conjugates on reverse edges, ones on the diagonal, and zeros on every nonedge. Diagonal phases given by conjugates of successive normalized prefix products make all path entries positive. The closing phase is the original oriented product divided by its modulus."),
            Node("raw_cycle_invariants", "Positivity and rank in any gauge",
                "The diagonal unitary congruence preserves positive semidefiniteness and rank, so the path-gauge criterion applies to the original labelled cycle."),
            Node("phase_exists_and_tight", "Existence and a singleton phase",
                "Assume every interior edge weight b(i) is positive, a > 0, c > 0, and d > 0. There exists a feasible unit phase exactly when B is positive definite, both residual diagonals are nonnegative, and st is at least (d − ρ)². With these positive weights, a positive definite B and nonnegative residual diagonals, equality gives exactly the phase σ, including when both diagonals are positive."),
            Paragraph(Text("Chien and Waldron (arXiv:1312.5393, Example 2.5 and Sections 3–4) give an equal-modulus cycle family and spanning-tree normalization. Reff (arXiv:1110.4554, Theorem 5.1) gives the unit-gain cycle spectrum, which also treats the equal-modulus Gram spectrum by shifting and scaling. Samanta and Kannan (arXiv:2101.11558, Theorem 4.1) give the weighted gain Sachs formula and thus the characteristic-polynomial phase term. The Schur analysis here gives exact feasibility with prescribed zero nonedges at arbitrary labelled moduli and constructs the full rank n − 2 family at every length.")))));

    private static DocumentBlock Node(string name, string title, string prose,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create("weighted-cycle-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), role);
}
