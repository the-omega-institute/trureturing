using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class TwoQuadraturePhaseFitDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Can one rigid phase reproduce two measured quadratures to their separate error tolerances?",
        H("Testing a common phase against an uncertainty rectangle"),
        Blocks(
            Paragraph(Text("Let B have rows (a,b) and (c,d), with determinant Δ=ad−bc≠0. A phase point (x,y) of squared radius R reports u=ax+by and v=cx+dy. The two measurements specify a closed rectangle J=[l,h]×[s,t] with l≤h and s≤t. Write Fit for existence of a point with x²+y²=R whose readouts lie in J. Define Q(u,v)=(du−bv)²+(av−cu)² and k=db+ca. On the unit circle R=1 and x=cos θ, y=sin θ cover every phase.")),
            Paragraph(Text("Form a finite lower list from the origin if it belongs to J and one point on each of the four edges. For u fixed at l or h, clip ku/(a²+b²) to [s,t] to obtain v. For v fixed at s or t, clip kv/(c²+d²) to [l,h] to obtain u. Clipping means taking the nearer endpoint when the value lies outside the interval. The determinant hypothesis gives positive denominators. Let L be the least Q on this list, H the greatest Q at the four corners, and E=Δ²R. Repetitions are permitted when either readout is exact.")),
            Describe.Lean(DescribeId.Create("uncertainty-rectangle"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/TwoQuadraturePhaseFit.uncertainty_rectangle"),
                H("A finite necessary and sufficient test"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("Fit"),Sp,Leftrightarrow,Sp,
                    F.Id("L"),Le,Sp,F.Id("E"),Le,Sp,F.Id("H")))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Compactness gives a least point of Q. Along each edge, completing the square gives the clipped point above. At an interior least point both unconstrained coordinate minima are attained, so (c²+d²)u=kv and (a²+b²)v=ku. Their determinant is Δ² and their common solution is the origin. Each coordinate section is convex, so one endpoint in each coordinate gives a corner at least as high as any chosen point. The line joining a least point to a greatest corner lies in the rectangle. Continuity along it realizes every intermediate energy E. The adjugate map then reconstructs x=(du−bv)/Δ and y=(av−cu)/Δ with x²+y²=R.")),
                    Paragraph(Text("For B with rows (1,1) and (0,1), report u=1 and 0≤v≤1. The two corners both have Q=1, while the middle point v=1/2 gives Q=1/2. Squared radius 3/4 is attainable in the interior of this segment. For two exact coordinates the criterion reduces to Q(u,v)=Δ²R. It also accepts the origin at R=0 precisely when both reported intervals contain zero.")),
                    Paragraph(Text("For an application, the repository declaration riemannHypothesis : RiemannHypothesis in D5.S3.Zeros.GRH fixes Re(ρ)=1/2 for a nontrivial zero. At prime p this leaves the normalized phase exp(i Im(ρ) log p). In the continuous comparison take a uniform height Γ on [992,1008]. In each law use conditionally independent ±1 signs at the same Γ. The first conditional mean is cos(Γ log 5) in both laws. The reference second conditional mean is cos(Γ log p + θ), where θ is one real angle independent of Γ. The target second conditional mean is cos(Γ(log p + π/2000)). The two rows of B are the cosine and negative sine coefficients for the reference second mean and product mean after averaging over Γ. The first marginal agrees, so a total variation tolerance ε is equivalent to bounding both remaining moment errors by 2ε. Minimizing over θ independently for each prime, the certified optimal total variations are approximately 0.00003986550452370974 for p=11 and 0.00003776249251288218 for p=13. Both B matrices are invertible. The finite criterion tests these moment rectangles at squared radius one. The experimental derivation includes the interval computation. https://github.com/the-omega-institute/trureturing/issues/38316#issuecomment-7343292865"))),
                DescribeRole.Theorem))));
}
