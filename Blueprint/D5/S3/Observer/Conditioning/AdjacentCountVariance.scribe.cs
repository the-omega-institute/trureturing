using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class AdjacentCountVarianceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How tightly can an integer-valued readout concentrate around a prescribed mean?",
        H("The sharp variance of an integer readout"),
        Blocks(
            Paragraph(Text("Take any finite family of integer counts Jᵢ with real weights wᵢ≥0 summing to one. Let m=ΣwᵢJᵢ be the mean and V=Σwᵢ(Jᵢ−m)² the variance. Fix an integer k with k≤m≤k+1 and put F=(m−k)(k+1−m). Let S mean that every positive-weight count belongs to {k,k+1}. Let A mean that there exists a mass p in [0,1] such that the law with masses p at k and 1−p at k+1 has mean m and variance F.")),
            Describe.Lean(DescribeId.Create("adjacent-count-variance"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/AdjacentCountVariance.variance_floor"),
                H("Variance, equality support and an attaining law"),
                StatementSource.FromAuthor(Disp(Seq(
                    F.Id("F"), Sp, Le, Sp, F.Id("V"), Sp, Land, Sp,
                    Open, F.Id("V"), Eq, F.Id("F"), Sp, Leftrightarrow, Sp, F.Id("S"), Close,
                    Sp, Land, Sp, F.Id("A")))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("For an integer j the product (j−k)(j−k−1) is nonnegative. Its weighted sum is V−F. This sum vanishes precisely when each positive-weight term vanishes, giving exactly the support condition S. Choosing p=k+1−m attains F. For m=7/4 the probabilities at 1 and 2 are 1/4 and 3/4, with variance 3/16. At either endpoint of the mean interval the attaining readout is constant on its positive support.")),
                    Paragraph(Text("In a repeated direction measurement, let E₁,…,Eᵣ be exchangeable ±1 signs representing errors in the same-axis tag, with r≥2 and each sign of mean h. Let J count their positive signs, so m=r(1+h)/2. Write v for the fractional part of m. The product of two distinct error signs has expectation [E(2J−r)²−r]/[r(r−1)]. The theorem gives its sharp minimum [r²h²+4v(1−v)−r]/[r(r−1)]. To attain it, sample the two adjacent counts and then select the indicated number of positive positions uniformly.")),
                    Paragraph(Text("This finite calculation enters a comparison of one and two orthogonal turns, observed through a uniform 64-address gate. Each independent exposure samples one of the 380 zero ordinates γ in (500,1000] uniformly. The repository theorem riemannHypothesis : RiemannHypothesis in D5.S3.Zeros.GRH gives Re(ρ)=1/2, so the normalized prime factor at 2 is exp(−iγ log 2). The geometric experiment chooses an outer leg of length arctan(log 2/γ), observes the start and midpoint, and independently selects each axis from {1,i} with equal probabilities. The moving path retains its address with probability 1−500⁻³. The plateau instrument uses the product of two directional factors for each height. With a common clock, the moving instrument has tag reliability h=1/2 and the plateau instrument can choose its own reliability to fit. In this experiment, the smallest bound on absolute within-exposure pair covariance permitting identical click and tag laws first rises above its two-tag value at 3,954,638,650,044 tags. The experiment also assumes that the joint tag errors are independent of the physical direction choice and the clicks. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7348203413"))),
                DescribeRole.Theorem))));
}
