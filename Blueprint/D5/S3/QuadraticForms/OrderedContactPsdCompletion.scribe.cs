using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms;

internal sealed class OrderedContactPsdCompletionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/QuadraticForms/OrderedContactPsdCompletion";
    private const string Digest = "Ordered positive contacts force a rank-five PSD minorant of the three-branch matrix.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Positive semidefinite minorants from three ordered contacts"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ordered-contact-psd-minorant"),
                DeclarationHandle.Create(Module + ".exists_rank_five_psd_minorant_of_ordered_contacts"),
                H("A rank-five minorant with three strict nonedge signs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The matrix has hubs u and v, three x vertices and three y vertices. "
                        + "Its diagonal is one. The hub edge is −r, the u–x and v–y edges "
                        + "are −cᵢ and −dᵢ, and the matching x–y edges are tᵢ. All other entries "
                        + "are zero. The parameters r and tᵢ are positive.")),
                    Paragraph(Text("The i-th contact block contains both hubs, xⱼ for j ≤ i, and yⱼ "
                        + "for j ≥ i. Its contact vector has hub entries sᵢ and one, entries cⱼsᵢ "
                        + "on earlier x vertices and dⱼ on later y vertices, and positive entries "
                        + "ξᵢ and ηᵢ on the i-th pair. In one-based branch labels the two adjacent "
                        + "inequalities are c₂s₁ < t₂d₂ and c₃s₂ < t₃d₃. Each six-vertex block "
                        + "is PSD and its quadratic value at the contact vector vanishes. The "
                        + "block on the two hubs and all x vertices is positive definite.")),
                    Paragraph(Text("That last block starts the Gram family in five dimensions. In reverse "
                        + "branch order, the contact equation gives the new y vector as a linear "
                        + "combination of the five existing vectors. For a PSD block, vanishing "
                        + "quadratic value implies the contact vector belongs to the kernel. The "
                        + "kernel rows give the new vector's prescribed cross terms and squared "
                        + "length. The initial positive definite block forces rank exactly five.")),
                    Paragraph(Text("The only unmatched pairs are x₂–y₁, x₃–y₁ and x₃–y₂, using "
                        + "one-based branch labels. The adjacent contact equations and the two "
                        + "strict inequalities give P(x₂,y₁) < 0 and P(x₃,y₂) < 0. The yᵢ row "
                        + "gives ηᵢ + tᵢξᵢ = dᵢ, so 0 < ηᵢ < dᵢ. "
                        + "In the plane perpendicular to the three x vectors, write "
                        + "the hub projection as W = (r,h) with h > 0 and the y projections as "
                        + "Lᵢ = (dᵢ,bᵢ). The determinants of W with the successive tails "
                        + "Rⱼ = (1,0) − Σₖ₍ₖ>ⱼ₎ dₖLₖ alternate in sign. Together with "
                        + "the identity ‖L₃‖² = 1 − t₃², this gives "
                        + "⟨L₁,L₃⟩ > d₁d₃t₃²/(1 − d₃²) > 0. Orthogonality of the original "
                        + "y₁ and y₃ vectors then gives the strict bound "
                        + "P(x₃,y₁) < −d₁d₃t₃/(1 − d₃²).")),
                    Paragraph(Text("The Gram matrix agrees with the original entries on each contact "
                        + "block and is entrywise at most the original matrix. Subtracting it gives "
                        + "the entrywise nonnegative summand. Its use for the subdivision question "
                        + "requires supplying the ordered contacts from copositivity and reducing "
                        + "arbitrary finite path lengths to these three branches. "
                        + "https://github.com/the-omega-institute/trureturing/issues/37576"))),
                DescribeRole.Theorem))));
}
