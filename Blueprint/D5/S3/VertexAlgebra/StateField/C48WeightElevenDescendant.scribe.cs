using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.StateField;

internal sealed class C48WeightElevenDescendantDocument : IScribeDocumentDefinition
{
    private const string Source = "D5/S3/VertexAlgebra/StateField/C48WeightElevenDescendant.";

    private static DocumentBlock DescribeDeclaration(
        string selector, string id, string title, DescribeRole role, params DocumentBlock[] body) =>
        Describe.Lean(DescribeId.Create("c48-weight-eleven-descendant-" + id),
            DeclarationHandle.Create(Source + selector), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(body), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The weight-nine descendant subtraction at weight eleven",
        H("The weight-nine descendant subtraction at weight eleven"),
        Blocks(
            Paragraph(Text("Let Pₙ be the full weight-n Virasoro primary space of a graded complex state-field vertex algebra, consisting of grade-n vectors of L₀ eigenvalue n killed by every positive Virasoro mode. Write B for its ambient bilinear pairing and also for its restriction to P₉. Use the central-charge-48 Virasoro relations and the adjunction B(L₋ᵣx,y) = B(x,Lᵣy). Let K belong to P₁₂, let a and b belong to P₃, and write Kⱼ for the actual j-th mode of K.")),
            DescribeDeclaration("levelTwo", "level-two", "The two descendant families", DescribeRole.Definition,
                Paragraph(Text("The subspace is the range of (p,q) ↦ L₋₂p + L₋₁²q for p and q in P₉. The two positive partitions of two produce these two words."))),
            DescribeDeclaration("projectedModeFive", "fifth-mode", "The projected fifth mode", DescribeRole.Definition,
                Paragraph(Text("For a complex linear map π₉ from grade nine to P₉, define F(a) = π₉(K₅a). The grading puts K₅a in grade nine."))),
            DescribeDeclaration("descendantProjection", "component", "The descendant component", DescribeRole.Definition,
                Paragraph(Text("Set U(a) = (19/353)L₋₂F(a) + (175/353)L₋₁²F(a)."))),
            DescribeDeclaration("weight_eleven_ward", "ward", "The two local Ward equations", DescribeRole.Theorem,
                Paragraph(Text("Assume the state-field translation is L₋₁. Commuting L₂ past K₃ gives 30K₅ on a. Commuting L₁ twice, first past K₃ and then K₄, gives 19·18 K₅. Thus L₂K₃a = 30K₅a and L₁²K₃a = 342K₅a."))),
            DescribeDeclaration("level_two_gram", "gram", "The level-two bilinear Gram matrix", DescribeRole.Theorem,
                Paragraph(Text("For each p and q in P₉, pair the ordered words L₋₂ and L₋₁² acting on p and q. Their Gram matrix has rows (60,54) and (54,684), each multiplied by B(p,q). Virasoro commutation gives 4·9 + 24 in the first diagonal entry, 3·18 in the mixed entries, and 38·18 in the second diagonal entry."))),
            DescribeDeclaration("weight_eleven_projection", "projection", "Orthogonality to the descendant span", DescribeRole.Theorem,
                Paragraph(Text("Assume translation is L₋₁ and π₉ preserves B(π₉v,p) = B(v,p) for every v in grade nine and p in P₉. The two Gram rows applied to the coefficients of U(a) recover the Ward factors 30 and 342. Thus U(a) belongs to the descendant span, and B(K₃a − U(a),w) = 0 for every w in that span."))),
            DescribeDeclaration("descendant_projection_pair", "pair", "The polarized descendant contribution", DescribeRole.Theorem,
                Paragraph(Text("The Gram matrix gives B(U(a),U(b)) = (60420/353) B(F(a),F(b)). The same coefficient multiplies the weight-nine primary contribution in any finite bilinear contraction of these pairings."))),
            DescribeDeclaration("weight_eleven_primary_subtraction", "subtraction", "Subtraction in the symmetric pairing", DescribeRole.Theorem,
                Paragraph(Text("Under the projection and translation hypotheses, symmetry of B gives B(w,K₃a − U(a)) = 0 for every w in the descendant span. Expanding the two residuals yields B(K₃a − U(a),K₃b − U(b)) = B(K₃a,K₃b) − (60420/353) B(F(a),F(b))."))),
            DescribeDeclaration("descendant_projection_unique", "uniqueness", "Uniqueness of the component", DescribeRole.Theorem,
                Paragraph(Text("Under the projection and translation hypotheses, assume B restricts nondegenerately to P₉. The Gram matrix has determinant 38124. Testing the difference of two candidates against the two families forces both primary coordinates to vanish. Thus U(a) is the unique vector v in the descendant span satisfying B(K₃a − v,w) = 0 for every w in the span."))))));
}
