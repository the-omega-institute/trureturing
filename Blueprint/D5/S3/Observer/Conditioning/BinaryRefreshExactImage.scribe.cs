using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class BinaryRefreshExactImageDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which post-observation means are possible when only the inherited first two moments of a hidden bit probability are constrained?",
        H("Every attainable post-observation mean has a unique deterministic parameter on the increasing branch"),
        Blocks(
            Paragraph(Text("Fix a>0, 0≤b≤a and r>0. A latent probability x in [0,1] has inherited mean z and second moment w. Its feasible moment region is 0≤z≤1, z²≤w≤z. Indeed, at a fixed z a point mass at z realizes w=z² and a Bernoulli law on zero and one realizes w=z. Mixtures realize the intervening values. Write Q(z,w)=(b+rw)/(a+rz). In a binary retain-or-redraw experiment, orient x as the probability of the bit just observed. For physical retention 0<r<1 and positive stationary bit probability e=E[x], use a=(1−r)e and b=(1−r)E[x²]. Before that bit is observed, the latent law is the mixture of a stationary redraw with weight 1−r and an inherited law with weight r. Bayes reweighting by x gives conditional mean Q(z,w). Another retain-or-redraw transition yields the next probability of the same bit, (1−r)e+rQ(z,w).")),
            Paragraph(Text("Put c=(√(a²+rb)−a)/r and U=(b+r)/(a+r). Denote by A the set of Q(z,w) for all feasible pairs. Let N(y) count the parameters z in [c,1] satisfying Q(z,z²)=y. The theorem describes every real y under these constraints.")),
            Describe.Lean(DescribeId.Create("attainable-interval"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/BinaryRefreshExactImage.attainable_interval"),
                H("Exact image under feasible moment inheritance"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("y"),InMacro,Sp,F.Id("A"),Leftrightarrow,Sp,
                    D(2),F.Id("c"),Le,Sp,F.Id("y"),Le,Sp,F.Id("U"),Leftrightarrow,Sp,
                    F.Id("N"),Open,F.Id("y"),Close,Eq,Sp,D(1)))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("The square-root equation gives b=2ac+rc² and 0≤c≤1. For any feasible pair the numerator of Q−2c is r((z−c)²+w−z²), a sum of nonnegative terms. The lower endpoint is attained at z=c, w=c². For the upper endpoint use w≤z, then (b+rz)/(a+rz)≤(b+r)/(a+r), since r(a−b)(1−z)≥0. The value z=w=1 attains this endpoint. On [c,1] the denominator of Q(z,z²) is strictly positive. Continuity and the intermediate value theorem give a witness for every y between the endpoints. To prove uniqueness, take c≤z<t≤1. The difference Q(t,t²)−Q(z,z²), multiplied by both positive denominators, is r(t−z)[a((t−c)+(z−c))+r(tz−c²)]. The first term in brackets is positive and the second is nonnegative, so the curve is strictly increasing throughout [c,1].")),
                    Paragraph(Text("The exact image concerns inheritance under the feasible moment constraint alone. Histories reachable from a fixed hidden process may give a smaller set. When the observed bit is failure, use x equal to the failure probability and complement the next failure prediction to recover a success prediction. The boundary r=0 gives the stationary next-bit probability. Under pure retention r=1 the positive-likelihood domain requires z>0, and Q=w/z ranges over (0,1], since the deterministic choice w=z² realizes any prescribed value z in (0,1]."))),
                DescribeRole.Theorem))));
}
