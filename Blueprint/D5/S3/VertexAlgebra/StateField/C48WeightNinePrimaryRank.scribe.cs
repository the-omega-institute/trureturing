using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.StateField;

internal sealed class C48WeightNinePrimaryRankDocument : IScribeDocumentDefinition
{
    private const string Source = "D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryRank.";

    private static DocumentBlock DescribeDeclaration(
        string selector, string id, string title, DescribeRole role, params DocumentBlock[] body) =>
        Describe.Lean(DescribeId.Create("c48-weight-nine-rank-" + id),
            DeclarationHandle.Create(Source + selector), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(body), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A complex rank bound for the weight-nine Casimir mode",
        H("A complex rank bound for the weight-nine Casimir mode"),
        Blocks(
            DescribeDeclaration("primarySpace", "primary-space", "Virasoro primary space", DescribeRole.Definition,
                Paragraph(Text("The weight-n primary space consists of grade-n vectors with L₀ eigenvalue n that every positive Virasoro mode annihilates."))),
            DescribeDeclaration("WeightNineDecomposition", "decomposition", "The weight-nine decomposition", DescribeRole.Definition,
                Paragraph(Text("For weight-five primaries s and r, express s₀r as the sum of a weight-nine primary q, eleven level-six descendants of embedded weight-three primaries indexed by the level-six Virasoro words, a vacuum descendant at level nine, and finitely many lower-family descendants. Each lower family starts with a primary x of grade and L₀ eigenvalue k from four through eight. The modes of x obey signed adjunction, with mode n paired with mode 2k−2−n and sign (−1)ᵏ. Its contribution is at descendant level 9−k. Every level-six test descendant of an embedded weight-three primary pairs to zero with the combined vacuum and lower-family remainder."))),
            DescribeDeclaration("projectedModeFive", "projected-mode-five", "The projected mode-five map", DescribeRole.Definition,
                Paragraph(Text("Embed a in grade three by iP, apply its mode five to a grade-twelve vector K, and apply the supplied complex linear map π₉ from grade nine to its primary space. The map in the rank theorem uses the ordinary weight-twelve Casimir minus its vacuum projection."))),
            DescribeDeclaration("projectedModeFive_rank_of_weightNine_grams", "rank-bound", "Totally isotropic kernel and rank lower bound", DescribeRole.Theorem,
                Paragraph(Text("Work over the complex numbers with the central-charge-48 Virasoro relations, finite-dimensional natural grades, and zero grade one. Grade zero and grade two are spanned by the vacuum and conformal vector, with squared bilinear norms 1 and 24. The ambient form is symmetric, and its restrictions are nondegenerate in grades four through eleven. Translation is L₋₁ and the form has Virasoro and signed weight-three mode adjunction. The injective map iP has image the grade-three primary space of the Casimir construction, gives L₀ eigenvalue three, and pulls the ambient form back to the nondegenerate bilinear form B on P. Supply a basis of P with 42,987,519 elements and a grade-three conformal 11-design for the vacuum projection.")),
                Paragraph(Text("Supply a finite basis of weight-five primaries and a weight-nine decomposition for s₀r for every ordered pair (r, s) of basis vectors. Require form(π₉v, q) = form(v, q) for every grade-nine vector v and weight-nine primary q. Write β(a; r, s) for form(iP(a), s₆r). For every a and ordered pair, the projected weight-twelve zero-mode trace of a₋₁(s₀r) plus the unshifted projected lower traces minus the torus lowering correction must equal (−22,836,816/4,376,669) β(a; r, s), where a₋₁ is the mode of iP(a).")),
                Paragraph(Text("Let H₃(a; r, s) be the ordinary grade-three cubic trace of the ordered expression with iP(a) in mode two and commutator [s₄,r₄]. For every a and a′ in P, the sum over all ordered pairs (r, s) of H₃(a; r, s) H₃(a′; r, s) is 3,370,951,972,800 B(a, a′). The sum of β(a; r, s) β(a′; r, s) over the same pairs is (13,476,744,713,575/144) B(a, a′). Both sums use ordinary complex multiplication.")),
                Paragraph(Text("On the kernel of the projected map, pairing preservation kills the residual term in the cubic trace identity, so H₃ equals κβ for κ = −1,412,352/268,943. Subtracting the second Gram identity multiplied by κ² from the first shows that the pairing of any two kernel vectors times the nonzero coefficient 57,137,529,756,878,849,880,000/72,330,337,249 is zero. Thus the kernel lies in its right B-orthogonal complement. Nondegeneracy gives kernel dimension at most 21,493,759, and rank-nullity gives complex rank at least 21,493,760."),
                    Text(" See the "), Ref("D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace"), Text("."))))));
}
