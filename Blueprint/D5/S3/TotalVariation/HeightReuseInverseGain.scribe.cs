using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.TotalVariation;

internal sealed class HeightReuseInverseGainDocument : IScribeDocumentDefinition
{
    private static Formula V(string s) => F.Id(s);
    private static Formula Size(Formula e) => Seq(V("v"), Open, e, Close);
    private static Formula Column(string index) => Seq(V("L"), Underscore, Grp(V(index)));
    private static Formula GainCriterion() => Seq(
        Forall, Sp, V("C"), Sp, Ge, Sp, D(0), Comma, Sp,
        Open, Forall, Sp, V("e"), Sp, InMacro, Sp, V("H"), Comma, Sp,
        Size(Seq(V("L"), V("e"))), Sp, Le, Sp, V("C"), Size(V("e")), Close, Sp, Iff, Sp,
        Forall, Sp, V("a"), Comma, V("b"), Sp, InMacro, Sp, V("I"), Comma, Sp,
        Size(Seq(Column("a"), Minus, Column("b"))), Sp, Le, Sp, V("C"));
    private static Formula SharpTensor() => Seq(
        Forall, Sp, V("n"), Sp, InMacro, Sp, Mathbb, Grp(V("N")), Comma, Sp,
        Forall, Sp, V("C"), Sp, Ge, Sp, D(0), Comma, Sp,
        Open, Forall, Sp, V("e"), Sp, InMacro, Sp, V("H"), Underscore, Grp(V("n")), Comma, Sp,
        Size(Seq(V("T"), Underscore, Grp(V("n")), V("e"))), Sp, Le, Sp, V("C"), Size(V("e")), Close,
        Sp, Iff, Sp, D(4), Cdot, D(5), Caret, Grp(V("n")), Sp, Le, Sp, V("C"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two observations of a spectral clock can share their height at some primes and refresh it at the others. How much can a signed error in the observed agreement law change an inferred mask law? The first result measures that sensitivity for any finite real reconstruction matrix. The second computes the exact gain of the independent phase-torus model.",
        H("Sharp total variation gains for height-reuse observations"),
        Blocks(
            Paragraph(Text("Let I and J be finite observation and reconstruction sets. The matrix L has real entries, with Lₐ its column at a∈I. Write v(e)=½∑ᵢ|eᵢ| and let H be the space of real input errors with total mass zero. Reconstructed errors are Le. No positivity of the inverse matrix is assumed.")),
            Describe.Lean(
                DescribeId.Create("sharp-column-test"),
                DeclarationHandle.Create("D5/S3/TotalVariation/HeightReuseInverseGain.signed_gain_iff_columns"),
                H("Two observed outcomes determine the worst error"),
                StatementSource.FromAuthor(Disp(GainCriterion())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For distinct observation states a,b, the error δₐ−δᵦ has unit total variation and maps to Lₐ−Lᵦ. To prove sufficiency, split a nonzero zero-sum error into its positive and negative parts. Both have mass v(e), so after normalization they give probability vectors p,q. The reconstructed difference divided by v(e) equals the average of Lₐ−Lᵦ with weights pₐqᵦ. The triangle inequality bounds its total variation by the largest pairwise column distance. Zero input is immediate.")),
                    Paragraph(Text("If the observation set has at least two states, choose a distinct pair with maximum column distance. The corresponding unit-TV contrast attains the gain even when all columns coincide. For a single observation state the only zero-sum error is zero. In the mask application the forward matrix is an invertible stochastic channel. Start at the uniform interior mask mixture. Its observation law has positive entries, since every row of the forward matrix contains a positive entry. A sufficiently small multiple of the extremizing contrast then preserves nonnegativity and total mass both in the observation law and in the reconstructed mask law."))),
                DescribeRole.Theorem),
            Paragraph(Text("For the independent phase-torus model, fix a mask M. At every gate independently draw two independent uniform phases θ and φ on the circle, with all these pairs independent across gates. The first report uses θ. The second uses the same θ on a reused gate and φ on a refreshed gate. Given the phases and M, all ±1 sign reports at every gate, including the two at a reused gate, are conditionally independent. A report at phase θ has mean cos θ. For refresh, the product mean averages to (E cos θ)²=0. For reuse it averages to E cos²θ=1/2. Thus, with observations ordered disagreement then agreement, the agreement probabilities are 1/2 and 3/4 respectively. With rows ordered refresh, reuse, the one-bit inverse therefore has columns (3,−2) and (−1,2). For n≥0 let Tₙ be its tensor product over n+1 coordinates, and Hₙ the zero-sum errors on the 2ⁿ⁺¹ observation words.")),
            Describe.Lean(
                DescribeId.Create("tensor-gain"),
                DeclarationHandle.Create("D5/S3/TotalVariation/HeightReuseInverseGain.height_reuse_tensor_gain"),
                H("Sharp gain for every positive number of bits"),
                StatementSource.FromAuthor(Disp(SharpTensor())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Tensor column ℓ¹ norms factor. An observation containing an agreement has column norm at most 3·5ⁿ, whereas the all-disagreement column has norm 5ⁿ⁺¹. Every distinct pair contains an observation with an agreement. The triangle inequality thus bounds their total variation distance by (5ⁿ⁺¹+3·5ⁿ)/2. Equality is attained by comparing all disagreements with agreement on the first bit alone. The two column entries have opposite signs in every reconstruction row and their absolute difference factors as 4 times the product of the absolute values of the remaining n one-bit entries. Six coordinates give 4·5⁵=12,500.")),
                    Paragraph(Text("For actual ordinates in an octave, a common random height couples the six primes 2,3,5,7,11,13. One draws Γ and Γ′ independently and uniformly, with replacement, from the ordinates in the same octave, counting multiplicities. The reuse mask M is independent of both draws. The first sign at every prime p uses Γ. The second uses Γ on M and Γ′ elsewhere. Conditional on the heights and mask, all sign coins are independent, with mean cos(γ log p) at assigned height γ. Write each observed agreement as +1 and disagreement as −1. Writing c_S(γ)=∏ₚ∈S cos(γ log p), the Walsh moment of the agreement signs on S conditioned on M is E[c_S c_{S∩M}] E[c_{S∖M}]. Inverting the corresponding 64-cell joint channel and comparing all 2,016 column pairs gives approximate gains 48,851.7762 for [200,400), 24,237.9238 for [600,1200), and 18,923.4627 for [1500,3000). These finite-octave interval calculations in the linked source use the observed heights. The Lean tensor formula applies to the independent phase-torus inverse displayed above. The source includes the finite-channel code, bit ordering, and the separate effect of independent reporting noise at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7305927615."))),
                DescribeRole.Theorem))));
}
