using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.TotalVariation;

internal sealed class SharedHeightAgreementDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/TotalVariation/SharedHeightAgreement.";
    private static Formula V(string name) => F.Id(name);
    private static Formula Indexed(string name, string index) =>
        Seq(V(name), Underscore, Grp(V(index)));
    private static Formula At(string name, string index, string argument) =>
        Seq(Indexed(name, index), Open, V(argument), Close);
    private static Formula Average(string variable, string weight, Formula integrand) =>
        Seq(Open, Sum, Underscore, Grp(V(variable)), Sp, Call(weight, V(variable)), Sp, integrand, Close);
    private static Formula MomentProduct() =>
        Seq(Average("h", "w", Seq(At("c", "S", "h"), Sp, At("c", "A", "h"))), Sp,
            Average("k", "v", At("d", "B", "k")));
    private static Formula Moment() =>
        Seq(Forall, Sp, V("S"), Sp, Subseteq, Sp, V("I"), Comma, Sp,
            Sum, Underscore, Grp(V("o")), Sp, At("X", "S", "o"), At("P", "M", "o"),
            Sp, Eq, Sp, MomentProduct());
    private static Formula Cell() =>
        Seq(Forall, Sp, V("o"), Comma, Sp, D(2), Caret, Grp(Lvert, Sp, V("I"), Rvert),
            Sp, At("P", "M", "o"), Sp, Eq, Sp, Sum, Underscore,
            Grp(V("S"), Sp, Subseteq, Sp, V("I")), Sp, At("X", "S", "o"), Sp, MomentProduct());

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A comparison can refresh the sampling height at some gates and reuse it at others. Given the two heights, each gate tosses its own pair of sign coins. Once the heights are hidden, agreement outcomes at different gates can be dependent. Their joint distribution can be calculated directly from the gate means.",
        H("Agreement laws under partial height reuse"),
        Blocks(
            Paragraph(Text("Let I be a finite set of gates, H and K finite sets of heights, and M⊆I the gates that reuse their height. Assign real weights w(h), v(k) and real gate means aᵢ(h), bᵢ(k). The pair (h,k) has product weight w(h)v(k). At a fixed pair, gate i draws its first sign with mean aᵢ(h). The second sign uses mean aᵢ(h) again on M and bᵢ(k) elsewhere. A sign s∈{−1,1} with mean x has mass (1+sx)/2. Multiply all conditional sign-coin masses and sum over the heights and sign pairs yielding the agreement word o to obtain P_M(o). These finite sums are polynomial identities for arbitrary real inputs. Nonnegative weights of total mass one on each height space and gate means in [−1,1] give their probability interpretation.")),
            Paragraph(Text("For a subset S⊆I put A=S∩M and B=S∖M. Write c_S(h)=∏ᵢ∈S aᵢ(h), d_S(k)=∏ᵢ∈S bᵢ(k), and X_S(o) for the product of the observed signs on S, assigning +1 to agreement and −1 to disagreement. The empty product is one. All displayed identities hold for each choice of the finite sets, weights, means and reuse mask.")),
            Describe.Lean(
                DescribeId.Create("shared-height-moments"), DeclarationHandle.Create(Prefix + "agreement_walsh_moments"),
                H("How the reuse mask enters a joint moment"),
                StatementSource.FromAuthor(Disp(Moment())), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The agreement sign is the product of the two sign coins. Conditional independence therefore gives its mean as the product of their means. Summing at every gate outside S gives one. Inside S, the first height contributes c_S(h) from the first coins and c_A(h) from the reused second coins. The refreshed second coins contribute d_B(k). Summing with product weight separates the two height averages.")),
                    Paragraph(Text("Consider two gates, an empty reuse mask and independent uniform heights h,k∈{−1,1}. Set a₁(h)=a₂(h)=h and b₁(k)=b₂(k)=k. Both agreement signs equal hk. Each gate agrees with probability one half, but the two gates agree together with probability one half and their joint sign moment is one. Multiplying the marginal agreement probabilities would give one quarter."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("agreement-word-masses"), DeclarationHandle.Create(Prefix + "agreement_cell_reconstruction"),
                H("Reconstruction of every agreement word"),
                StatementSource.FromAuthor(Disp(Cell())), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For words o,u the sum of X_S(o)X_S(u) over all S is the product over i of one plus the product of their signs at i. Equal words give 2 to the power |I|. Distinct words have a differing coordinate whose factor vanishes. This isolates P_M(o) in the inverse Walsh sum.")),
                    Paragraph(Text("In the six-prime comparison, take I={2,3,5,7,11,13}, let h and k range independently over the same finite list of ordinates in one octave, and give each occurrence uniform weight. Both gate families have mean cos(h log p) at ordinate h. A fixed mask gives one 64-cell column by this formula. If the mask is random and independent of the heights, mixing these columns with its probabilities gives the observation law. The experimental protocol and interval calculations are recorded at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7305927615."))),
                DescribeRole.Theorem))));
}
