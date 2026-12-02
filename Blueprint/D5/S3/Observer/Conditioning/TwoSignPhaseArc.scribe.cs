using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class TwoSignPhaseArcDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How tightly do two calibrated viewpoints determine the largest difference between two sign laws at a pair of opposite phase angles?",
        H("Two orthogonal observations bound the full opposite-angle error"),
        Blocks(
            Paragraph(Text("Assume the first marginal of two sign laws agrees. Write a,b for the differences of the second sign mean and the two-sign product mean. Their four address differences are t(a+sb)/4 at signs s,t=±1. Write T(a,b) for their total variation and N(a,b)=max(|a|,|b|). Let x,y be corresponding discrepancies at the orthogonal phase. At phase increments ±θ the new discrepancies are (ca±sx,cb±sy) for c=cos θ and s=sin θ, up to the choice of orientation for the orthogonal axis. Both readings use the same preparation.")),
            Paragraph(Text("For arbitrary real c,s put W=max(N(ca+sx,cb+sy),N(ca−sx,cb−sy)) and H=max(|c||a|+|s||x|,|c||b|+|s||y|). Fix U,V≥0. Let I be the set of W over all signed pairs with N(a,b)=U and N(x,y)=V. Put L=max(|c|U,|s|V), R=|c|U+|s|V, and T=T(a,b), N=N(a,b). These formulas describe unrestricted signed calibration coordinates; imposing a particular hidden law can restrict their attainable values.")),
            Describe.Lean(DescribeId.Create("minimax-arc"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/TwoSignPhaseArc.minimax_arc"),
                H("Exact total variation, paired response and attainable interval"),
                StatementSource.FromAuthor(Disp(Seq(D(2),F.Id("T"),Eq,Sp,F.Id("N"),Sp,Land,Sp,
                    F.Id("W"),Eq,Sp,F.Id("H"),Sp,Land,Sp,Open,F.Id("M"),InMacro,Sp,F.Id("I"),
                    Sp,Leftrightarrow,Sp,F.Id("L"),Le,Sp,F.Id("M"),Le,Sp,F.Id("R"),Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("The identity max(|p+q|,|p−q|)=|p|+|q| follows by choosing the orientation that aligns the two summands. Applying it to p=a+b, q=a−b gives |a+b|+|a−b|=2N(a,b), which yields the address distance. Apply the first identity separately to each coordinate and commute the two finite maxima to obtain W=H. Its lower bound follows because dropping either nonnegative term leaves the corresponding calibrated magnitude. Its upper bound follows by bounding both absolute coordinates by the two measured maxima.")),
                    Paragraph(Text("When |s|>0, any requested M between L and R is realized by (a,b)=(U,0) and (x,y)=((M−|c|U)/|s|,V). The first orthogonal coordinate lies in [0,V], the first combined coordinate has value M, and the second is at most M. At s=0 the interval consists only of |c|U. In particular exact agreement at the reference angle forces U=0. Every fixed preparation satisfying that agreement then has total variation |sin θ|V/2 throughout the arc. Minimizing this quantity over a common family of exact-reference weights preserves the same minimizing weights whenever sin θ is nonzero.")),
                    Paragraph(Text("In the prime-pair installation the frozen declaration riemannHypothesis : RiemannHypothesis in D5.S3.Zeros.GRH supplies Re(ρ)=1/2 and therefore exp(i Im(ρ) log p) for the normalized mode at prime p. The uniform height window [992,1008] and the five-node comparison at zero ranks 644, 649, 651, 652 and 653 specify the preparations. Conditional on height, the signs are independent. Keep the first sign at p=5 and rotate only the phase of the second. For each of p=11 and p=13 a reference-matching five-node law preserves the first sign marginal and has U=0. This is a common-preparation application of the displayed identity. An angle-dependent retuning of the weights can yield a different law at each phase."))),
                DescribeRole.Theorem))));
}
