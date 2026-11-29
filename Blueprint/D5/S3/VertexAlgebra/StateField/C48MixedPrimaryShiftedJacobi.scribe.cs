using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.StateField;

internal sealed class C48MixedPrimaryShiftedJacobiDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The shifted Jacobi identity for the weight-five primary coupling at central charge 48",
        H("The shifted Jacobi identity for the weight-five primary coupling at central charge 48"),
        Blocks(
            Paragraph(Text("Use ordinary modes, so a_n is the coefficient of z^(-n-1). Let P, Q and R denote the spaces of primaries of weights 3, 4 and 5. Let π₄ fix the embedded Q and kill negative Virasoro descendants. The local self-OPE gives B and D on the exterior square of P, the symmetric product C on P × P, and the descendant coefficients. Translation is L₋₁, and positive Virasoro modes annihilate the embedded P.")),
            Describe.Lean(
                DescribeId.Create("c48-mixed-primary-shifted-jacobi"),
                DeclarationHandle.Create("D5/S3/VertexAlgebra/StateField/C48MixedPrimaryShiftedJacobi.shifted_jacobi"),
                H("The weight-five coupling on decomposable wedges"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Write A_a(q) = π₄(a₂q). The projected mixed mode π₄(D(a∧b)₃c) equals ½(A_a(C(b,c)) − A_b(C(a,c))) + C(a,B(b∧c)) − C(b,B(a∧c)) − (19/75) C(B(a∧b),c). The (2,1,0) Borcherds coefficient is antisymmetrized in a and b, cancelling the symmetric vacuum and C terms on the iterate side.")),
                    Paragraph(Text("The primary Virasoro commutator and vacuum creativity give 8∂a on both grade-four vacuum insertions and 5∂b on the grade-three insertion. Their projections vanish. In the normal product (L₋₂u)₃c, projection kills the negative Virasoro terms and the highest-weight law leaves only the translation and weight terms, which contribute 2C(u,c) and 3C(u,c). The translated state ∂²u contributes 6C(u,c). The iterate coefficient on C(B(a∧b),c) is therefore 5 · (8/75) + 6 · (3/25) − 1 = 19/75.")))),
            Describe.Lean(
                DescribeId.Create("c48-mixed-primary-shifted-factorization"),
                DeclarationHandle.Create("D5/S3/VertexAlgebra/StateField/C48MixedPrimaryShiftedJacobi.shifted_jacobi_factorization"),
                H("Factorization on the exterior square"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Extend the alternating lower-weight expression linearly to the full exterior square of P. The resulting map to Hom(P,Q) is D followed by the actual projected mode r ↦ (c ↦ π₄(r₃c)). Equality follows on decomposable wedges from the shifted Jacobi identity.")))),
            Describe.Lean(
                DescribeId.Create("c48-mixed-primary-shifted-kernel"),
                DeclarationHandle.Create("D5/S3/VertexAlgebra/StateField/C48MixedPrimaryShiftedJacobi.ker_le_ker_shiftedJacobiTensor"),
                H("Vanishing on the kernel of D"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every element of the exterior square annihilated by D also annihilates the explicit lower-weight tensor. This applies to arbitrary linear combinations of wedges.")))),
            Paragraph(Text("Tuite and Van give the ordinary-mode conventions and commutator identities in On Exceptional Vertex Operator (Super) Algebras (arXiv:1401.5229, §2). The shifted coefficient and its primary projection were derived by GPT Pro via the broker and independently checked by Codex.")))));
}
