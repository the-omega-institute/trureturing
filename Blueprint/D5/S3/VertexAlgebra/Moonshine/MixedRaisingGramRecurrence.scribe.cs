using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.Moonshine;

internal sealed class MixedRaisingGramRecurrenceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The mixed raising Gram recurrence at central charge 72",
        H("The mixed raising Gram recurrence at central charge 72"),
        Blocks(
            Paragraph(Text("Let P and Q be the supplied full primary spaces of weights three and four in a state-field vertex algebra. For a primary field a, let Aₐ,ₙ be its actual ordinary mode n restricted to Q, with the full weight 6−n target. Put Fₙ(a,b) = Aₐ,ₙ†Aᵦ,ₙ, Cₐ = π₄a₁|P and Tᵦ = π₄β₂|Q. The coordinate maps retain the entire actual mode product. The theorem uses the signed adjoints of a real weight-three field; complex charge coordinates require conjugating the first field argument.")),
            Paragraph(Text("The conditional low c = 72 inputs in the order (b,a) are b₂a = −β − (a,b)Dω/24, b₃a = −(a,b)ω/12, b₄a = 0, b₅a = −(a,b)𝟙 and bⱼa = 0 for j ≥ 6. Here β is the embedded cubic primary B(a,b), and (a,b) is the supplied primary inner product. Translation gives (Dω)₂ = −2ω₁, while ω₁ acts by four on Q. The radial inputs state Aₐ,ₙ† = −π₄a₄₋ₙ on the actual full target, a₄Q = a₅Q = 0 and a₃q = −Cₐ†q after the primary-three inclusion. These are explicit analytic assumptions; none asserts the recurrence.")),
            Describe.Lean(
                DescribeId.Create("mixed-raising-gram-neg-one"),
                DeclarationHandle.Create("D5/S3/VertexAlgebra/Moonshine/MixedRaisingGramRecurrence.mixed_raising_gram_neg_one"),
                H("The mixed n = −1 recurrence on all of Q"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Under these inputs, F₋₁(a,b) = 2F₀(a,b) − F₁(a,b) + CᵦCₐ† − Tᵦ + (5/3)(a,b)I. The ordinary Borcherds identity is used at (p,q,r) = (−1,5,0), (0,4,0) and (1,3,0). The negative binomial row is (1,−1,1,−1,1,−1); its iterate is finite because the actual product states vanish from index six onward. Taking the first row minus twice the second plus the third cancels the unknown zeroth and first iterates.")),
                    Paragraph(Text("Writing Kₚ(b,a) for the compressed commutator [bₚ,a₄₋ₚ], the signed adjoints give K₋₁ = F₋₁, K₀ = F₀ and K₁ = F₁ − CᵦCₐ†. The mode-three lowering path is essential for the last equality. The remaining Ward iterates are W₂ = −Tᵦ + (a,b)I/3, W₃ = −(a,b)I/3, W₄ = 0 and W₅ = −(a,b)I. Thus W₂ − W₃ + W₄ − W₅ = −Tᵦ + (5/3)(a,b)I. No vanishing condition is imposed on the cubic β.")),
                    Paragraph(Text("The crossed contraction CᵦCₐ† keeps its displayed order; positivity of the uncrossed Gram kernel CₐCᵦ† does not justify replacing it. The statement retains all supplied weight-four primaries and full mode targets. It neither constructs an extremal VOA nor decides its existence, and it supplies no weight-seven or weight-eight descendant Gram resolution.")))))));
}
