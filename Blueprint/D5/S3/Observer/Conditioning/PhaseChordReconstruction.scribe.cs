using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class PhaseChordReconstructionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How does an interior mean determine the masses on a directed chord of the unit circle?",
        H("Reconstructing the two phase angles"),
        Blocks(
            Paragraph(Text("Let m=(x,y) have squared norm less than one, and let u=(c,s) have norm one. Parametrize an oriented chord through the mean by m+tu. An ordered two-point law has one negative displacement a, one positive displacement b and mass p at a. Put k=xc+ys, D=1−x²−y², and h=√(k²+D).")),
            Paragraph(Text("Write L for the following law: a<0<b, 0<p<1, the two points m+au and m+bu have unit norm, and pa+(1−p)b=0. Write R for a=−k−h, b=−k+h and p=b/(b−a), and V for pa²+(1−p)b²=D. The following statement both characterizes the law and gives the variance of the explicit reconstruction.")),
            Describe.Lean(DescribeId.Create("chord-law"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/PhaseChordReconstruction.chord_law_iff"),
                H("The chord offsets, their barycentric masses and the angular variance"),
                StatementSource.FromAuthor(Disp(Seq(
                    Open,F.Id("L"),Sp,Leftrightarrow,Sp,F.Id("R"),Close,Sp,Land,Sp,
                    Open,F.Id("R"),Sp,Rightarrow,Sp,F.Id("V"),Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Both endpoints lie on the circle with a<0<b, 0<p<1 and mean displacement zero exactly for the displayed triple. For that triple the displacement variance pa²+(1−p)b² is D. Substituting m+tu into the circle equation gives t²+2kt−D=0. Its roots have opposite signs because D is positive. Balancing their masses gives the displayed p, and averaging the quadratic identity gives the variance. For m=(1/2,0) and u=(1,0) the offsets are −3/2 and 1/2, the negative endpoint has mass 1/4, and the variance is 3/4.")),
                    Paragraph(Text("In the six-prime readout, the frozen repository theorem riemannHypothesis : RiemannHypothesis in D5.S3.Zeros.GRH places nontrivial zeros on the critical line; removing the factor p^(−1/2) leaves a unit phase. The observation model uses a continuous uniform height on [1000−r,1000+r] and independent signs conditional on height. The target uses means cos(t log p) for p=2,3,5,7 and cos(t(log p+π/2000)) for p=11,13. The spatial instrument replaces those last two by cos(t log p+θ), with one common angle. Each address probability has at most two angular harmonics. For an angle mixture let Z=exp(i(θ−π/2)), μ=E Z and q=E Z². If |μ|<1 and |q−μ²|=1−|μ|², choose u with u²=(q−μ²)/(1−|μ|²). The chord law gives the two unit phases μ+au, μ+bu and masses p,1−p. Its second centered moment is (1−|μ|²)u²=q−μ². The linked interval calculation proves that the closest rotating mixture in total variation has this boundary condition at widths r=1/16,1/8,8. At r=1 the minimizing moments lie in the interior and require three angles. https://github.com/the-omega-institute/trureturing/issues/38350#issuecomment-7346081979"))),
                DescribeRole.Theorem))));
}
