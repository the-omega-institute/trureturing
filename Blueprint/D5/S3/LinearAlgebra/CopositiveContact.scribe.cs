using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra;

internal sealed class CopositiveContactDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/LinearAlgebra/CopositiveContact";
    private const string Digest = "Off-diagonal copositive contact, positive-entry minimization, and the order-four SPN theorem.";
    private static readonly LibraryNoteRef DickinsonDurGijbenHildebrand =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/dickinsondurgijbenhildebrand2013irreducible");
    private static readonly LibraryNoteRef ShakedMonderer =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/shakedmonderer2016spngraphs");

    private static DocumentBlock Node(string declaration, string heading, DescribeRole role, string prose,
        AssessedProvenance? provenance = null) =>
        Describe.Lean(
            DescribeId.Create(declaration.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Module + "." + declaration),
            H(heading),
            StatementSource.WithoutFormula(),
            provenance ?? AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))),
            role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Copositive contact and the order-four SPN theorem"),
        Blocks(
            Paragraph(Text("All matrices are real with a finite index type. Write q_A(z) for zᵀAz.")),
            Node("offDiagPair", "Symmetric coordinate-pair matrix", DescribeRole.Definition,
                "For indices i,j the matrix Fᵢⱼ is eᵢeⱼᵀ + eⱼeᵢᵀ, where eᵢ is a coordinate vector. At distinct indices its two indicated off-diagonal entries are one, as in the direction used in Theorem 2.6. The Lean definition gives the entry two at i = j.",
                AssessedProvenance.FromRepo(DickinsonDurGijbenHildebrand)),
            Node("quad_sub_offDiagPair", "Quadratic value under coordinate-pair subtraction", DescribeRole.Theorem,
                "For every real matrix A, real vector x, scalar ε, and pair i,j, the quadratic value for A − εFᵢⱼ is q_A(x) − 2εxᵢxⱼ."),
            Node("exists_contact_of_forall_not_cop_sub_offDiagPair", "Contact from relative irreducibility", DescribeRole.Theorem,
                "Let A be copositive and i,j distinct. If A − εFᵢⱼ fails copositivity for every ε > 0, there is a nonzero z ≥ 0 with q_A(z) = 0, zᵢ + zⱼ > 0, and (Az)ᵢ = (Az)ⱼ = 0. This is the forward direction of Theorem 2.6 for distinct indices. For perturbations tending to zero, minimize the quadratic form on the nonnegative unit sphere. The Rayleigh inequality gives the active-coordinate equations by applying the copositive zero-gradient lemma to the shifted matrix. A convergent subsequence gives a unit zero with both gradients zero. If both endpoint coordinates vanished, pairing the limiting zero with the active-coordinate equations would contradict its nonnegative gradient.",
                AssessedProvenance.FromLiterature(DickinsonDurGijbenHildebrand)),
            Node("forall_not_cop_sub_offDiagPair_iff", "Relative irreducibility and contact are equivalent", DescribeRole.Theorem,
                "For copositive A and distinct i,j, every ε > 0 makes A − εFᵢⱼ fail copositivity exactly when there exists a nonzero z ≥ 0 with q_A(z) = 0, zᵢ + zⱼ > 0, and both (Az)ᵢ and (Az)ⱼ zero. The contact can have one endpoint coordinate zero. In that case a copositive perturbation would have a negative gradient at that endpoint of its nonnegative zero, a contradiction. This is the distinct-index case of Theorem 2.6.",
                AssessedProvenance.FromLiterature(DickinsonDurGijbenHildebrand)),
            Node("exists_irreducible_offDiag_below", "A copositive minimum in the positive-entry box", DescribeRole.Theorem,
                "For every copositive C there is a copositive B with the same diagonal and the same nonpositive off-diagonal entries as C. Wherever Cᵢⱼ is positive off the diagonal, Bᵢⱼ lies in the closed interval from zero to Cᵢⱼ. For every distinct i,j with Bᵢⱼ > 0, all positive subtractions in direction Fᵢⱼ fail copositivity. Minimize the sum of off-diagonal entries on the closed copositive box. A feasible positive subtraction would also permit a smaller one inside the box, decreasing the sum. The directional irreducibility condition uses Definition 1.1.",
                AssessedProvenance.FromRepo(DickinsonDurGijbenHildebrand)),
            Node("posSemidef_of_offDiag_nonpos", "Copositive Z-matrices are positive semidefinite", DescribeRole.Theorem,
                "If A is copositive and Aᵢⱼ ≤ 0 for all distinct i,j, then A is positive semidefinite. This is the forward direction of Lemma 2.7. Taking coordinatewise absolute values of a real test vector leaves the diagonal terms unchanged and can only decrease the quadratic value. The Lean statement also permits the empty index type.",
                AssessedProvenance.FromLiterature(ShakedMonderer)),
            Node("spn_of_card_le_four", "Diananda's order-four theorem", DescribeRole.Theorem,
                "Every copositive matrix indexed by at most four elements is SPN. First consider the case of a strictly positive diagonal. The box minimum is PSD if all its off-diagonal entries are nonpositive. Otherwise the contact at a remaining positive entry either has large support or has support of size two with a further zero-gradient index. In the two-coordinate case, positive diagonals and the positive pair exclude both endpoints lying in the support. The support criteria give SPN, and entrywise dominance returns SPN for the original matrix. Diagonal regularization and SPN closedness handle a nonnegative diagonal. Shaked-Monderer's Theorem 5.1 restates Diananda's order-four result.",
                AssessedProvenance.FromLiterature(ShakedMonderer)))));
}
