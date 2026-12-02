using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class PhaseApertureStabilityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How tightly do the first two phase moments constrain the center of a covering arc?",
        H("A certificate for the center of the shortest phase arc"),
        Blocks(
            Paragraph(Text("Let a finite phase law P put nonnegative masses summing to one on unit points Z=(X,Y). For a unit phase ξ=(a,b), multiply each mass by |Z−ξ|². Its new total M and its two-coordinate first moment N are determined by the original moments μ=EZ and q=EZ², using complex coordinates. Explicitly M=2−2Re(μ conj ξ) and N=2μ−q conj ξ−ξ. Suppose M>0 and N/M=t e with t>0 and e a unit direction. Let c be another unit direction and suppose every phase of positive original mass has c·Z≥s. Write D=t|c−e|²/2, and let H mean that every phase of positive mass either equals ξ or satisfies c·Z=s.")),
            Describe.Lean(DescribeId.Create("sharp-center-bound"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/PhaseApertureStability.sharp_center_bound"),
                H("Threshold loss bounds the displacement of the arc center"),
                StatementSource.FromAuthor(Disp(Seq(
                    F.Id("D"),Le,Sp,F.Id("t"),Minus,F.Id("s"),Comma,Sp,
                    Open,F.Id("D"),Eq,F.Id("t"),Minus,F.Id("s"),Sp,Leftrightarrow,Sp,F.Id("H"),Close,Comma,Sp,
                    Open,F.Id("t"),Le,Sp,F.Id("s"),Sp,Rightarrow,Sp,F.Id("c"),Eq,F.Id("e"),Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("The tilted mean projects to te·c. Subtract the threshold s and average the pointwise residual (c·Z−s)|Z−ξ|² with the original masses. Its sum is M(t−s−D), because 1−e·c=|c−e|²/2. Each term is nonnegative, and its vanishing for all positive masses is exactly H. If a competing threshold reaches t, the squared center displacement vanishes. For the example P concentrated at (1,0), ξ=(−1,0), t=1, choose c=(−1,0) and s=−1. Both D and t−s equal two. The equality case permits a center different from e when the threshold is below t.")),
                    Paragraph(Text("In the six-prime sign experiment, the frozen repository theorem riemannHypothesis : RiemannHypothesis in D5.S3.Zeros.GRH puts the nontrivial zeros on the critical line; dividing out the factor p^(−1/2) gives a unit phase. The separate sampling model samples height uniformly on [999,1001]. The target signs are independent given the sampled height. The target means are cos(t₀ log p) for p=2,3,5,7 and cos(t₀(log p+π/2000)) for p=11,13, where t₀ is the sampled height. For the latter two primes the reference means are cos(t₀ log p+θ), with a common spatial rotation θ sampled independently of height. Conditional on both height and θ, the six signs of the spatial instrument are independent. The resulting address probabilities for this mixture of rotations depend only on μ=E exp(i(θ−π/2)) and q=E exp(2i(θ−π/2)). The rotation moments closest in total variation to the target are unique for this input. Minimize the covering half-aperture jointly over finite angle laws realizing those moments and over the choice of center. The minimum is attained by an arc with physical center 2.755853201226136418 radians and half-aperture 69.014015370898050630 degrees. Choose ξ at its interior rotation and express it in the same coordinates as μ. The interval argument in the source constructs an arc attaining t=cos(half-aperture) and verifies the orientation of N/M. The theorem bounds every covering arc for every finite realization of those moments. Every arc attaining the minimum has the displayed center. Other realizations of the same moments may require a wider arc. https://github.com/the-omega-institute/trureturing/issues/38395#issuecomment-7346829817"))),
                DescribeRole.Theorem))));
}
