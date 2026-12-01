using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.StateField;

internal sealed class C48CasimirSeventhGramDocument : IScribeDocumentDefinition
{
    private const string Source = "D5/S3/VertexAlgebra/StateField/C48CasimirSeventhGram.";

    private static DocumentBlock DescribeTheorem(
        string selector, string id, string title, params DocumentBlock[] body) =>
        Describe.Lean(DescribeId.Create("c48-casimir-seventh-gram-" + id),
            DeclarationHandle.Create(Source + selector), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(body), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weight-twelve self-coupling and the weight-nine mode contraction at central charge 48",
        H("Weight-twelve self-coupling and the weight-nine mode contraction at central charge 48"),
        Blocks(
            Paragraph(Text("Work over the complex numbers with the graded state-field, lower-grade, central-charge-48 Virasoro and signed adjoint hypotheses of the ordinary Casimir calculation. Grade one is zero, translation is L₋₁, and the embedded grade-three primaries have L₀ eigenvalue three. The embedding is injective and identifies the primary pairing with the supplied nondegenerate bilinear form. Use a basis aᵢ with 42,987,519 elements and its dual aⁱ. Assume finite-dimensional grades four through eleven with nondegenerate restricted form, and a grade-three conformal 11-design. Write R for C₁₂ minus its vacuum projection, put K = −R, and write B for the ambient bilinear form. The vacuum projection theorem puts K in the grade-twelve primary space P₁₂. See "),
                Ref("D5/S3/VertexAlgebra/StateField/C48CasimirOrdinaryGram"), Text(" and "),
                Ref("D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection"), Text(".")),
            DescribeTheorem("casimir_primary_twelve_self_coupling", "self-coupling",
                "The seventh moment fixes the weight-twelve self-coupling",
                Paragraph(Text("Assume C₁₃ = v₁₃ + (1/2)L₋₁R and C₁₄ = v₁₄ + (1/12)L₋₂R + (1/8)L₋₁²R, with v₁₃ and v₁₄ in the indicated vacuum descendant levels. Fix a primary y in P₁₂. Assume the seventh crossing sum of the actual products B(aⁱ₍₁₄₋ₖ₎K, aᵢ₍₁₄₋ₖ₎y), summed over the dual basis and weighted by crossingDropWeight at drop 12−k for grades k from three through eight, equals (334114116825/7559701)B(K,y). Assume the paired vacuum rows of that moment total (−18183069177/7559701)B(K,y). These rows use v₁₄, v₁₃, the weight-twelve vacuum projection and the actual Casimirs of weights eleven through seven, each in its zero mode and in descending order with binomial coefficients from row seven.")),
                Paragraph(Text("Translation and Virasoro adjunction reduce the three nonvacuum rows to a coefficient of 1/2 on the paired zero mode of R. The sign K = −R in the crossing then gives B(K₍₁₁₎K,y) = (631862095296/7559701)B(K,y)."))),
            DescribeTheorem("polarized_weight_nine_mode_contraction", "polarized-mode-contraction",
                "The sixth moment fixes the polarized weight-nine contraction",
                Paragraph(Text("Keep the seventh-moment hypotheses on y. Supply a complex linear map π₉ taking grade nine into its primary space, with ε(v) = v − π₉v orthogonal to every grade-nine primary for each grade-nine v. The sixth crossing sum of the actual products in grades three through eight, weighted by crossingDropWeight for the sixth moment, plus the sum of B(ε(aⁱ₍₅₎K), ε(aᵢ₍₅₎y)), is assumed to equal (852748489261095075/16265029328344)B(K,y). Assume the paired vacuum rows of the sixth moment total (−327512902967/7559701)B(K,y). These rows use the weight-twelve vacuum projection followed by the actual Casimirs of weights eleven through six, in their zero modes and with binomial coefficients from row six.")),
                Paragraph(Text("The grade-nine row has weight one. Orthogonality removes both mixed products in its primary and descendant decomposition. The Casimir side contains a single residual row, whose contribution is fixed by the seventh-moment self-coupling. Thus the sum over the dual basis of B(π₉(aⁱ₍₅₎K), π₉(aᵢ₍₅₎y)) equals (160242982097/2151544)B(K,y)."))))));
}
