using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.StateField;

internal sealed class C48WeightTenPrimaryTraceDocument : IScribeDocumentDefinition
{
    private const string Title = "Weight-ten primary pairings of the residual Casimir";
    private const string Theorem =
        "D5/S3/VertexAlgebra/StateField/C48WeightTenPrimaryTrace.casimir_mode_four_pair_primary_eq_zero";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Title, H(Title), Blocks(
            Describe.Lean(
                DescribeId.Create("c48-weight-ten-primary-pairing-zero"),
                DeclarationHandle.Create(Theorem), H("The weight-ten primary pairing vanishes"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Let F be a state-field vertex algebra on a complex vector space V, with grading G and conformal state ω. Write μ(j, u) for the state-field mode of u with index j and Lₘ = μ(m+1, ω). Assume the central-charge-48 Virasoro relations. Grades zero and two are the spans of the vacuum and ω, respectively, and grade one is zero. The ambient form is symmetric with vacuum norm 1 and conformal-state norm 24.")),
                    Paragraph(Text("Let iP embed the complex space P injectively with range equal to the image of the grade-three primary subspace in V. Take a basis b indexed by a finite type of size 42,987,519 with decidable equality and a nondegenerate bilinear form B on P equal to the pullback of the ambient form along iP. Translation is L₋₁, and L₀ acts by 3 on iP(P). Assume L₋ₘ is adjoint to Lₘ and that the adjoint of μ(j, iP(p)) is −μ(4−j, iP(p)) for every p and integer j. Assume a grade-three conformal 11-design.")),
                    Paragraph(Text("Let K be casimirResidualTwelve(F, ω, b, hB, iP), the weight-twelve Casimir with its vacuum projection subtracted, with hB the nondegeneracy proof for B. For every a in P and x in grade ten with Lₘx = 0 for every positive integer m, form(μ(4, iP(a))K, x) = 0."))),
                DescribeRole.Theorem),
            Paragraph(Text("The ordinary zero-mode commutator on grade three has trace zero. Its finite Borcherds expansion has coefficients 1, 2, 1 for μ(0, iP(a))x, μ(1, iP(a))x and μ(2, iP(a))x at weights 12, 11 and 10. All three vacuum projections vanish. The 11-design therefore kills the traces at weights 11 and 10, so the weight-twelve trace also vanishes. The weight-twelve trace defect identifies it with −form(K, μ(0, iP(a))x), which is the required pairing by signed adjunction.")),
            Paragraph(Text("If an orthogonal projection of μ(4, iP(a))K onto the weight-ten primary subspace exists and the form restricted to that subspace is nondegenerate, the projected vector is zero. Its pairing with every vector of the subspace equals the pairing in the theorem.")))));
}
