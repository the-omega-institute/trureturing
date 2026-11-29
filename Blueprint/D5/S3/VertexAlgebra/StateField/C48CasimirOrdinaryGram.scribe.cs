using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.StateField;

internal sealed class C48CasimirOrdinaryGramDocument : IScribeDocumentDefinition
{
    private const string Source = "D5/S3/VertexAlgebra/StateField/C48CasimirOrdinaryGram.";

    private static DocumentBlock DescribeDeclaration(
        string selector, string title, string statement, DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(
            DescribeId.Create("c48-casimir-ordinary-gram-" + selector.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Source + selector), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(statement))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ordinary Casimir crossing and the primary Gram identity at central charge 48",
        H("Ordinary Casimir crossing and the primary Gram identity at central charge 48"),
        Blocks(
            Paragraph(Text("The ordinary Gram and its lower-product consequence are due to lexa-ms, C48CasimirTrace.lean at 9799aa3c151cac0b3bf51e28dd852ad643a09bce.")),
            Paragraph(Text("The crossing calculation uses the indexed vacuum words, their spanning theorem and the Ward pairings from "),
                Ref("D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection"),
                Text(". The weight-eight vacuum membership premise can be supplied by "),
                Ref("D5/S3/VertexAlgebra/StateField/C48CasimirTrace.casimirEight_mem_vacuum"),
                Text(" or by the weight-eight case of "),
                Ref("D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.casimir_mem_vacuum_below_twelve"),
                Text(".")),
            DescribeDeclaration("crossingVacuumScalar", "The nine ordinary Casimir scalars",
                "For a complex external weight p, the table records the scalar polynomials for Casimir weights zero through eight in increasing order. The entries at weights zero and one are −42,987,519 and zero, respectively.",
                DescribeRole.Definition),
            DescribeDeclaration("crossing_vacuum_casimir_pair", "Casimir zero-mode pairings through weight eight",
                "Assume a primary basis of size 42,987,519 and that the weight-eight Casimir lies in its vacuum level. For each Casimir weight j from zero through eight, insert its mode j−1 on a highest-weight vector x with L₀x=px and pair with a highest-weight vector y. This gives crossingVacuumScalar p j times the pairing of x with y. The vacuum Gram rows certify each projection, and the vacuum-word zero-mode action evaluates its words."),
            Paragraph(Text("The extension to weight ten and the paired moment are due to lexa-ms, C48CasimirTrace.lean at 7f6ae0509112399e778a4d31e90b106e2aa3162d.")),
            DescribeDeclaration("crossingVacuumScalarThroughTen", "Vacuum Casimir scalars through weight ten",
                "Weights zero through eight use the original table. Weights nine and ten use the vacuum Gram rows at those weights and the same highest-weight Ward pairing.",
                DescribeRole.Definition),
            DescribeDeclaration("crossing_vacuum_casimir_pair_through_ten", "Casimir zero-mode pairings through weight ten",
                "Assume that the weight-ten Casimir belongs to its vacuum level and that the primary basis has 42,987,519 elements. For each weight j from zero through ten the corresponding Casimir zero mode on a highest-weight vector of weight p pairs with a highest-weight test vector by multiplication with the tabulated scalar. The positive Virasoro mode L₁ supplies the lower vacuum membership."),
            DescribeDeclaration("ordinary_crossing_gram", "The paired ordinary binomial moment",
                "For 4 ≤ h ≤ p, take x in grade p with all positive Virasoro modes killing x, and take y arbitrary. For each 3≤k≤p−h+3, pair the dual-basis mode of index p+2−k on x, which lands in grade k, with the basis mode of the same index on y. The Borcherds relation at indices (h, h−1, 5−2h) and the odd primary adjoint identify the binomial moment of these pairings with minus the hth binomial combination of the Casimir pairings."),
            DescribeDeclaration("fourthCrossingScalar", "The fourth crossing scalar",
                "The fourth scalar is −p(27737p³−249633p²+749611p−750810)/72.",
                DescribeRole.Definition),
            DescribeDeclaration("fourthCrossingScalar_ne_zero", "Nonvanishing of the fourth scalar",
                "At each integral external weight p≥4 the fourth scalar is nonzero. Writing p=4+n gives a cubic with positive coefficients and positive constant term inside the factor −p/72."),
            DescribeDeclaration("all_weight_ordinary_gram_pair", "The fourth ordinary Gram with an arbitrary test vector",
                "Assume the weight-eight vacuum membership and basis size hypotheses. Let x be a highest-weight vector in grade p≥4 with L₀x=px, and let y be any vector. Sum the pairings of the dual-basis and basis modes on x and y with coefficient (p−k)² for each index p+2−k, with 3≤k<p. The result is minus the fourth crossing scalar times the pairing of x with y."),
            DescribeDeclaration("all_weight_ordinary_gram", "The ordinary Gram at every integral weight at least four",
                "Under the same vacuum membership and basis size hypotheses, take x in grade p≥4 with L₀x=px and assume all positive Virasoro modes kill both x and y. For each 3≤k<p, pair the dual-basis mode of index p+2−k on x, which lands in grade k, with the basis mode of the same index on y. Sum these pairings with coefficient (p−k)². The result is minus the fourth crossing scalar times the pairing of x with y. The Borcherds relation at indices (4, 3, −3) gives the fourth moment, and the odd primary adjoint gives the minus sign."),
            DescribeDeclaration("all_weight_lower_product_orthogonal_eq_zero", "Lower products detect every primary in the tested subspace",
                "In a subspace of grade p≥4 on which L₀ acts by p, all positive Virasoro modes vanish, and the restricted form is nondegenerate, a vector orthogonal to all products of basis primaries with states in grades 3≤k<p is zero. The adjoint identifies these orthogonality tests with the summands of the ordinary Gram, and the fourth scalar is nonzero."),
            DescribeDeclaration("ordinary_generation_of_low_grades", "Ordinary-mode generation from grades zero through three",
                "Assume the fourth Gram hypotheses, finite-dimensional nondegenerate grades, the graded L₀ action and exhaustiveness. Any subspace U containing grades zero through three and closed under every ordinary mode of the conformal state and the embedded grade-three primaries is the whole space. Induct on the grade. The adjoints and nondegeneracy of the lower grades force vectors orthogonal to U in the current grade to be highest weight and to have zero lowering modes into grades 3 through p−1. The fourth Gram makes their pairing with the entire current grade zero. Double orthogonality gives containment, and exhaustiveness finishes the proof."),
            DescribeDeclaration("ordinary_generation_of_vacuum_conformal_primaries", "Ordinary-mode generation by the vacuum, conformal state and primaries",
                "Under the same hypotheses and mode closure, it suffices for U to contain the vacuum, the conformal state, and the range of the primary embedding. Grades zero and two are their respective lines, grade one vanishes, and the grade-three decomposition gives the primary range plus the line generated by L₋₃ acting on the vacuum."))));
}
