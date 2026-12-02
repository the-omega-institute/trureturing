using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class PhaseChordReconstructionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "What does an extremal second phase moment determine about its emitting circle law?",
        H("The boundary of the second phase moment determines the chord law"),
        Blocks(
            Paragraph(Text("Let m=(x,y) have squared norm less than one. A directed unit vector u=(c,s) parametrizes the line through the mean by m+tu. For a law on the two endpoints write a<0<b for their signed displacements and p for the mass at a. Put k=xc+ys, D=1−x²−y², and h=√(k²+D).")),
            Paragraph(Text("Let L mean that a<0<b, 0<p<1, both endpoints have unit norm and pa+(1−p)b=0. Write R for a=−k−h, b=−k+h and p=b/(b−a). Write V for pa²+(1−p)b²=D.")),
            Describe.Lean(DescribeId.Create("chord-law"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/PhaseChordReconstruction.chord_law_iff"),
                H("Directed offsets, barycentric masses and signed chord displacement variance"),
                StatementSource.FromAuthor(Disp(Seq(
                    Open,F.Id("L"),Sp,Leftrightarrow,Sp,F.Id("R"),Close,Sp,Land,Sp,
                    Open,F.Id("R"),Sp,Rightarrow,Sp,F.Id("V"),Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Substitution in the unit circle gives t²+2kt−D=0. Since D>0, the two roots have opposite signs. Their mean displacement fixes p, and averaging the quadratic identity gives V. For m=(1/2,0) and u=(1,0), the offsets are −3/2 and 1/2, the negative endpoint has mass 1/4, and the variance of signed Euclidean displacement along the chord is 3/4."))),
                DescribeRole.Theorem),
            Paragraph(Text("Now rotate coordinates so that the tested chord is horizontal. Let a finite probability law have masses wᵢ≥0 summing to one and mean (x,y). Write each observed point as (x+dᵢ,y+nᵢ), with ∑wᵢdᵢ=∑wᵢnᵢ=0. Every positive-mass point lies on the unit circle. Choose a,b,p from R for u=(1,0). Define H=∑wᵢ(dᵢ²−nᵢ²). This is the real component of the centered second complex moment in this frame. Let B mean that every positive-mass point has nᵢ=0 and dᵢ∈{a,b}, and that ∑_{dᵢ=a}wᵢ=p.")),
            Describe.Lean(DescribeId.Create("boundary-support"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/PhaseChordReconstruction.boundary_support"),
                H("Saturation characterizes the two-endpoint support and its total masses"),
                StatementSource.FromAuthor(Disp(Seq(
                    Open,F.Id("H"),Sp,Eq,Sp,F.Id("D"),Close,Sp,Leftrightarrow,Sp,F.Id("B")))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Averaging the unit equations gives ∑wᵢ(dᵢ²+nᵢ²)=D. The deficit D−H=2∑wᵢnᵢ² vanishes exactly when nᵢ=0 on every positive-mass point. The chord law supplies the two distinct roots and the zero-mean balance. Factoring the unit equation at each remaining displacement puts it at a or b. Grouping all the weights at a and b and using the first moment forces their totals to be p and 1−p. Repeated endpoints and zero-mass entries are allowed. Conversely, support on these endpoints makes every weighted normal square zero.")),
                    Paragraph(Text("For a finite rotation mixture, write Z=exp(i(θ−π/2)), μ=E Z and q=E Z². When |μ|<1 and |q−μ²|=1−|μ|², choose a unit u with u²=(q−μ²)/(1−|μ|²). In coordinates rotated by the conjugate of u, the centered second moment is real and equals D. The support theorem recovers every positive-mass phase and the two total masses. Changing the sign of u exchanges the labels.")),
                    Paragraph(Text("In the six-prime readout the repository theorem D5.S3.Zeros.GRH.riemannHypothesis supplies the critical-line real part. Normalizing each prime factor by its modulus then yields a unit phase. The model samples a continuous uniform height T on [1000−r,1000+r]. Its target signs are conditionally independent given T, with means cos(T log p) for p=2,3,5,7 and cos(T(log p+π/2000)) for p=11,13. The spatial instrument samples one common angle θ independently of T. Given (T,θ) its six signs are independent, with the last two means replaced by cos(T log p+θ). With just two angle-dependent factors the address probabilities involve only the first two harmonics. A separate interval calculation places the optimal moments on the non-pure boundary at r=1/16,1/8,8 and in the interior at r=1. https://github.com/the-omega-institute/trureturing/issues/38350#issuecomment-7346081979"))),
                DescribeRole.Theorem))));
}
