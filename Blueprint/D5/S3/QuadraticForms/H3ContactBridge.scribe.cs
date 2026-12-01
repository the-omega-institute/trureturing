using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms;

internal sealed class H3ContactBridgeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/QuadraticForms/H3ContactBridge";
    private const string Digest = "Copositive contact and support reduction for the three-branch matrix.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Copositive contacts on three branches"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("spn-of-irreducible-branches"),
                DeclarationHandle.Create(Module + ".spn_of_irreducible_branches"),
                H("Contact reduction to an ordered positive semidefinite minorant"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The eight-vertex matrix has unit diagonal, hub edge −r, " +
                        "edges −cᵢ from u to xᵢ, edges −dᵢ from v to yᵢ, and matching entries tᵢ " +
                        "between xᵢ and yᵢ. The parameters r, cᵢ, dᵢ, tᵢ are positive. The matrix " +
                        "is copositive, each block on both hubs and one vertex per branch is " +
                        "positive definite, and every positive branch entry is irreducible under " +
                        "all positive decrements in its own symmetric off-diagonal direction.")),
                    Paragraph(Text("Assuming the matrix is non-SPN, each irreducible branch gives a " +
                        "nonnegative zero with both endpoint gradients vanishing and positive endpoint sum. " +
                        "The gradient identities imply positive hub coordinates. Transferring mass " +
                        "between the contacted branch coordinates changes the quadratic form by " +
                        "2(1 − tᵢ) times the square of the transfer. A value tᵢ > 1 violates copositivity. " +
                        "At tᵢ = 1 an equal-sum transfer yields a zero supported on the hub and both " +
                        "branch vertices. Their PSD block would annihilate the contrast of the two " +
                        "branch coordinates, contradicting the negative u–xᵢ entry.")),
                    Paragraph(Text("Normalize each zero to v = 1. Coordinate complementarity yields " +
                        "the three branch regimes. Every branch contains a positive coordinate. " +
                        "Positive definiteness of the five-vertex selection blocks forces at least " +
                        "one doubly positive branch. Two such branches give support at least seven, " +
                        "which implies SPN. One doubly positive branch and a different branch with " +
                        "two zero gradients give support at least six and at least seven zero gradients, " +
                        "also implying SPN. Thus the unique doubly positive branch is the contacted one, " +
                        "and all other branch ratios lie strictly outside their closed contact intervals.")),
                    Paragraph(Text("The three hub ratios are distinct. Sort them and simultaneously " +
                        "relabel the branches, so earlier branches have only their x coordinate positive " +
                        "and later branches only their y coordinate positive. The support restrictions " +
                        "are the six-vertex contact blocks of OrderedContactPsdCompletion. The actual " +
                        "contact values give its prescribed coefficients and zero quadratic forms. " +
                        "The sorted active and separated intervals imply the two adjacent inequalities " +
                        "c₂s₁ < t₂d₂ and c₃s₂ < t₃d₃ in one-based notation. " +
                        "The completion theorem supplies a PSD minorant, and its entrywise nonnegative residual " +
                        "gives an SPN decomposition. Relabeling back preserves SPN.")),
                    Paragraph(Text("The contact and support inputs are classical copositive facts. " +
                        "The directional contact theorem is Dickinson–Dür–Gijben–Hildebrand, " +
                        "Theorem 2.6, DOI 10.1016/j.laa.2012.10.014. " +
                        "The ordered three-branch reduction is used for the full T5 subdivision problem, " +
                        "https://github.com/the-omega-institute/trureturing/issues/37576."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spn-of-selection-blocks-and-zero-branch-spn"),
                DeclarationHandle.Create(Module + ".spn_of_selection_blocks_and_zero_branch_spn"),
                H("Reduction of the positive-entry box"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For the normalized matrix with positive parameters and positive " +
                        "definite selection blocks, assume that every copositive point of the branch-entry " +
                        "box with a vanishing branch entry is SPN. The off-diagonal box minimum fixes " +
                        "the diagonal and nonpositive entries, and retains the five-vertex selection " +
                        "blocks because no such block contains a matching branch pair.")),
                    Paragraph(Text("If a branch entry vanishes, the assumed proper-subgraph result applies. " +
                        "If all three remain positive, each is relatively irreducible and the preceding " +
                        "contact theorem applies. Entrywise domination transfers SPN from the minimum " +
                        "to the initial matrix. The vanishing-branch hypothesis and the positive definite " +
                        "selection blocks are the remaining inputs to obtain this normalized core from " +
                        "the arbitrary finite subdivision setting."))),
                DescribeRole.Theorem))));
}
