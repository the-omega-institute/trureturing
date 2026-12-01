using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.TotalVariation;

internal sealed class HeightReuseIdentifiabilityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/TotalVariation/HeightReuseIdentifiability.";
    private static Formula V(string name) => F.Id(name);
    private static Formula Subsets() => Seq(V("S"), Sp, Subseteq, Sp, V("I"));
    private static Formula Contrast() => Seq(Delta, Underscore, Grp(V("S")));
    private static Formula Determinant() => Seq(Operatorname, Grp(V("det")), Open, V("K"), Close,
        Sp, Eq, Sp, Prod, Underscore, Grp(Subsets()), Sp, Contrast());
    private static Formula Identifiability() => Seq(
        Open, Forall, Sp, V("p"), Comma, V("q"), Sp, InMacro, Sp, V("P"), Comma, Sp,
        V("K"), V("p"), Sp, Eq, Sp, V("K"), V("q"), Sp, Rightarrow, Sp, V("p"), Eq, V("q"), Close,
        Sp, Iff, Sp, Forall, Sp, Subsets(), Comma, Sp, Contrast(), Sp, Neq, Sp, D(0));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Can the law of observed agreement bits identify an unknown distribution of reuse masks? At one gate, the answer depends on the difference between the reuse and refresh responses. Observing several gates requires a separate condition for every group of gates.",
        H("Which partial height-reuse experiments identify the mask law?"),
        Blocks(
            Paragraph(Text("Let I be a finite set of gates and Z a finite set of latent states with real weights w(z). A mask M⊆I switches gate i from response xᵢ(z) to yᵢ(z) when i∈M. All weights and responses may be real for the determinant identity. For each S⊆I and M⊆I, K(S,M) is the weighted sum over z of the product of the selected responses over i∈S. Use the same subset coordinates on both axes. Define Δ_S as the weighted sum over z of ∏ᵢ∈S(yᵢ(z)−xᵢ(z)). In particular Δ_∅ equals the total latent weight.")),
            Describe.Lean(
                DescribeId.Create("subset-contrast-determinant"), DeclarationHandle.Create(Prefix + "mask_moment_determinant"),
                H("Factorization of the mask moment determinant"),
                StatementSource.FromAuthor(Disp(Determinant())), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Write a selected response as the refresh response plus the contrast multiplied by the indicator of reuse. Expanding the product on S indexes terms by T⊆S. The coefficient of T is the weighted average of the contrast product on T times the refresh-response product on S∖T. A term contributes to column M exactly when T⊆M. Consequently K factors into a subset-lower coefficient matrix and the inclusion matrix with entries 1 for T⊆M. Ordering subsets by cardinality makes both factors triangular. Their diagonal entries are respectively Δ_S and one."))),
                DescribeRole.Theorem),
            Paragraph(Text("Let P be the probability simplex on all masks. A vector p in P has nonnegative entries summing to one. With normalized latent weights the empty row of K consists of ones. For a probability experiment take nonnegative latent weights, sign means in [−1,1], and gate signs independent conditional on the latent state and mask. The Kp entries are then the joint Walsh moments. A full binary agreement table is equivalent to these moments by finite Walsh inversion.")),
            Describe.Lean(
                DescribeId.Create("probability-mask-identification"), DeclarationHandle.Create(Prefix + "mask_moment_identifiability"),
                H("A criterion on the probability simplex"),
                StatementSource.FromAuthor(Disp(Identifiability())), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Assume ∑z w(z)=1. The determinant criterion gives injectivity of K on all real mask weights precisely when every Δ_S is nonzero. To see why restricting to P has the same criterion, take signed vectors u,v with Ku=Kv. Reading the empty row shows they have equal total mass. Add the same offset 1+|u_M|+|v_M| to both at each mask M, then divide both resulting positive vectors by their common total. This preserves equality of the readings and places the vectors in P. Injectivity there implies u=v.")),
                    Paragraph(Text("In the two-height experiment set z=(h,k), xᵢ=aᵢ(h)bᵢ(k) and yᵢ=aᵢ(h)². For a two-gate example, draw h,k independently and uniformly from {1,2}; both families have gate mean 1 at their own index and 0 elsewhere. Each one-gate agreement sign then has mean 1/4 under refresh and 1/2 under reuse. Both singleton contrasts equal 1/4. The joint contrast is zero because the two first gate means never have simultaneous support. The mixture giving equal mass to the empty and full masks and the mixture giving equal mass to the two singleton masks therefore have identical observations. In the order (−,−),(−,+),(+,−),(+,+), both give masses 1/16,1/4,1/4,7/16. Here + means agreement.")),
                    Paragraph(Text("For six prime gates at a finite list of zero ordinates, aᵢ(h)=bᵢ(h)=cos(h log pᵢ). With independent uniform draws of the ordinates counting multiplicity and an independent mask, the criterion uses one contrast average for each of the 64 subsets. Numerical inverse gains at selected octaves are reported with their separate conditioning calculations at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7305927615."))),
                DescribeRole.Theorem))));
}
