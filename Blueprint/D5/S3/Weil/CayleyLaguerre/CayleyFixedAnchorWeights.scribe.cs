using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.CayleyLaguerre;

internal sealed class CayleyFixedAnchorWeightsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How sensitive is the cubic energy residual to each lower harmonic at fixed anchors?",
        H("Directional sensitivity of the third Cayley harmonic"),
        Blocks(
            Describe.Lean(DescribeId.Create("fixed-anchor-moment-sensitivity"),
                DeclarationHandle.Create("D5/S3/Weil/CayleyLaguerre/CayleyFixedAnchorWeights.fixed_anchor_moment_sensitivity"),
                H("Exact sensitivity at a fixed model"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("fixedAnchorLaw"),Open,F.Id("reading"),Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Fix the unit anchors 1,u,v and normalized real model weights. Take a finite unit-circle source with real weights summing to one. Put s=1+u+v, C₁=−2 conj(s)−conj(uv)s², C₂=2 conj(uv)s. The least coefficients bounding the absolute energy residual by A|Δm₁|+B|Δm₂| are 2|C₁| and 2|C₂|. They vanish together exactly when u²+u+1=0 and v=u², the equilateral configuration.")),
                    Paragraph(Text("Five fixed rational points 1,−1,i,−i,(3+4i)/5 realize arbitrary first and second complex moments with normalized signed weights. In particular, either error may point along the conjugate of its coefficient while the other stays zero.")),
                    Paragraph(Text("When the three model points are distinct and their weights strictly positive, every sufficiently small change in their first two complex moments is achieved by another three distinct positive points with the first at 1. Write x,y for stereographic coordinates of the two free points and A₀,B₀ for their rescaled positive masses. The strict minor A₀B₀(x−y)² and the east-point mass times that minor stay positive under small perturbations. The anchored quadrature theorem realizes each perturbed pair. Conversely, every normalized positive three-node realization with these anchor conditions gives strictly positive minors, so the same tests characterize the full complex moment region. The two optimal bounds persist on this smaller set of sources. In the repository the frozen theorem riemannHypothesis in D5.S3.Zeros.GRH supplies the RiemannHypothesis argument in the zero-packet law. It places each nontrivial zero on the critical line, so its Cayley phase has unit norm. In a normalized packet with nonnegative weights, three distinct nontrivial zeros of positive weight supply a positive off-anchor energy term. Write E for the sum of all weighted squared vanishing-polynomial values, K for the calibrated error budget and G for the measured third-harmonic gap. Then E−K ≤ G ≤ E+K. The lower bound certifies G>0 whenever E>K, even if each individual energy is below K. At E=K the gap is nonnegative. It vanishes precisely when each complex product CⱼΔmⱼ has real part equal to |Cⱼ| |Δmⱼ|. A zero product satisfies this equality."))),
                DescribeRole.Theorem))));
}
