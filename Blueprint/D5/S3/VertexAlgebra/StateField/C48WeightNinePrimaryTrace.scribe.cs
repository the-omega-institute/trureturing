using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.StateField;

internal sealed class C48WeightNinePrimaryTraceDocument : IScribeDocumentDefinition
{
    private const string Source = "D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace.";

    private static DocumentBlock DescribeDeclaration(
        string selector, string title, string statement, DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(
            DescribeId.Create("c48-weight-nine-trace-" + selector.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Source + selector), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(statement))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The conditional cubic trace in the weight-nine channel at central charge 48",
        H("The conditional cubic trace in the weight-nine channel at central charge 48"),
        Blocks(
            Paragraph(Text("The Casimir reductions use the central-charge-48 Virasoro relations, the normalized symmetric bilinear form and lower-grade hypotheses, and zero grade one. The grade-three primary embedding iP is injective and pulls the ambient form back to the nondegenerate form on a primary space with a basis of size 42,987,519. Translation is L₋₁, the embedded primaries have L₀ eigenvalue three, and the form has the Virasoro and signed weight-three mode adjoints. The assembled identity assumes a grade-three conformal 11-design, finite-dimensional natural grades, and nondegenerate restricted forms in grades four through eleven.")),
            Paragraph(Text("Let K be the ordinary weight-twelve Casimir minus its vacuum projection, as defined in "),
                Ref("D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection"), Text(". The level-six calculation uses the eleven-by-eleven Gram system at highest weight three. Transferring each left word across the form gives its positive Virasoro word. The rational dual solves the Gram equations for the mode-five Ward functional, and its pairing with the weight-five Ward column gives 200616744/28165055675. This multiplies the derivative trace defect to give the level-six contribution to the cubic trace.")),
            DescribeDeclaration("cubicTrace", "The ordinary cubic trace",
                "For a grade-three state a and grade-five states s and r, take the trace on grade three of the ordered cubic expression a₂[s₄,r₄].",
                DescribeRole.Definition),
            DescribeDeclaration("lowerUnshifted", "The unshifted lower insertions",
                "For j from zero through four and i from zero through two, apply the supplied readout to a with mode i−1 acting on s with mode j acting on r, at insertion weight 12−j−i. Multiply by the binomial coefficients choosing j from four and i from two, and sum over pairs other than (0, 0).",
                DescribeRole.Definition),
            DescribeDeclaration("loweringCorrection", "The torus lowering correction",
                "Sum the signed torus corrections with insertion weights 11−j−k over the five commutator terms and the finite lowering ranges.",
                DescribeRole.Definition),
            DescribeDeclaration("cubicTrace_eq", "Cubic trace reduction",
                "For homogeneous inputs of grades three, five and five in finite-dimensional natural grades, the cubic trace equals the weight-twelve zero-mode trace of a₋₁(s₀r) plus the unshifted lower zero-mode traces minus the torus lowering correction. Borcherds commutation and the torus identity give coefficient one for the top insertion."),
            DescribeDeclaration("cubicTrace_eq_of_trace_design", "Cubic trace under the grade-three design",
                "The 11-design replaces each unshifted lower insertion trace by the trace of its vacuum projection. Split the top weight-twelve insertion into its projection and the difference from that projection. Both weight-twelve traces occur, and the torus correction is subtracted as before."),
            DescribeDeclaration("mixed_weightTwelve_trace_and_projection_zero", "Mixed trace and projection vanish",
                "For an embedded weight-three primary a and a grade-k state x with 4≤k≤8, assume L₀ eigenvalue k, positive-mode annihilation, and the signed adjoint pairing of mode n with mode 2k−2−n and sign (−1)ᵏ for x. Both the grade-three zero-mode trace at weight twelve and the design projection of a with mode k−10 acting on x are zero."),
            DescribeDeclaration("weightTwelve_derivative_defect", "The weight-twelve derivative trace defect",
                "For two embedded grade-three primaries a and p, take the insertion a₋₇p. Its grade-three zero-mode trace at weight twelve minus the trace of its vacuum projection is −392718750/83156711 times the pairing of a and p. This calculation needs finite-dimensional grade eleven with nondegenerate form there."),
            DescribeDeclaration("casimir_mode_five_eq_zero_on_mixed_level", "Mixed lower-family Casimir pairing vanishes",
                "Under the same grade, eigenvalue, highest-weight and signed adjunction hypotheses on x of weight k from four through eight, a₅K pairs to zero with the entire level-(9−k) Virasoro descendant subspace of x."),
            DescribeDeclaration("casimir_mode_five_eq_zero_on_vacuum_level", "Vacuum-level Casimir pairing vanishes",
                "The vector a₅K pairs to zero with the entire level-nine Virasoro descendant subspace of the vacuum. The creation mode gives a translation derivative, which pairs to zero with K by Virasoro adjunction."),
            DescribeDeclaration("levelSixWord", "The eleven level-six Virasoro words",
                "Index the eleven ordered positive Virasoro words whose entries sum to six, including the words with entries equal to one.",
                DescribeRole.Definition),
            DescribeDeclaration("cubicTrace_eq_of_weightNine_decomposition", "The conditional weight-nine cubic trace identity",
                "Take grade-five states s and r killed by every positive Virasoro mode, with L₀s=5s. Supply an equality expressing s₀r as the sum of a grade-nine primary q of L₀ eigenvalue nine, one embedded grade-three primary descendant for each of the eleven level-six words, a vacuum level-nine descendant, and a finite sum of level-(9−k) lower-family descendants with the mixed-primary hypotheses above. Supply orthogonality of every level-six test descendant of iP(a) to the combined vacuum and lower-family remainder. Positive-mode annihilation gives the test orthogonality to q. Supply the scalar vacuum readout equating the projected top trace plus the unshifted projected lower traces minus the torus lowering correction to −22836816/4376669 times form(iP(a), s₆r). Given these premises, the ordinary cubic trace equals −1412352/268943 times form(iP(a), s₆r) plus form(−K, a₋₁q), where a₋₁ denotes the mode of iP(a). Signed adjunction identifies this last term with form(a₅K, q)."))));
}
