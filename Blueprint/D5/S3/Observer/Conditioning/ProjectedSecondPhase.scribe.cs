using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class ProjectedSecondPhaseDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How many spatial angles suffice when two sign measurements specify a mean and one product?",
        H("Realizing one projection of the second phase moment"),
        Blocks(
            Paragraph(Text("Fix a complex mean m with |m|<1, complex coefficient S and real readout y. A law on phase angles has unit points Z=exp(iθ). Write F(y) when there exist two unit points z,w with strictly positive weights p,1−p, satisfying pz+(1−p)w=m and Re(S(pz²+(1−p)w²))=y. Interior m forces the two points to be distinct. Put C=Re(Sm²) and R=|S|(1−|m|²).")),
            Describe.Lean(DescribeId.Create("projected-second"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/ProjectedSecondPhase.projected_iff"),
                H("Every value of the closed projected interval has a two-angle realization"),
                StatementSource.FromAuthor(Disp(Seq(
                    F.Id("F"),Open,F.Id("y"),Close,Sp,Leftrightarrow,Sp,
                    Lvert,Sp,F.Id("y"),Minus,F.Id("C"),Rvert,Le,Sp,F.Id("R")))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Write D=1−|m|² and q=pz²+(1−p)w². Then q−m²=p(1−p)(z−w)² and p(1−p)|z−w|²=D, giving the necessary inequality. Conversely choose a unit direction u with Re(Su²)=(y−C)/D. If S=0 this target vanishes and any direction works. Otherwise choose a complex number of modulus |S| with the required real part, divide it by S, and take a unit square root. Apply the ordered chord reconstruction to the line m+tu. Its two offsets have zero mean and variance D, so the resulting second moment equals m²+Du². The endpoints of the projected interval are included. For m=0 and S=1 take equal weights at opposite phases exp(iθ),−exp(iθ). Their projected readout is cos(2θ), realizing every real number from −1 to 1.")),
                    Paragraph(Text("For the empirical zero experiment near 1000, the frozen repository theorem riemannHypothesis : RiemannHypothesis in D5.S3.Zeros.GRH puts each nontrivial zero ρ=1/2+iT on the critical line; the cosine component of p^(−ρ)/p^(−1/2) is cos(T log p). At half-width 6/5 select the two positive zero ordinates with indices 648 and 649 with equal probability. Given T the target signs at p=11,13 are independent, with respective means cos((log p+π/2000)T). The comparison draws an independent angle θ and, given T and θ, takes independent signs with means cos(T log p+θ). Write g=log 11 and h=log 13. Matching the two aggregate marginal means uniquely determines m=E exp(iθ), with |m|² approximately 0.9971063748569. The product-to-sum identity cancels the difference-frequency term. The remaining product constraint has S=E exp(iT(g+h)) and y=E cos(T(g+h+2π/2000)). The quantity R−|y−C| is approximately 0.001228772460508 and is strictly positive by the interval certificate. Thus the two-angle law reproduces both signs jointly at this width. The four unrotated reference signs give additional observables when they are retained. https://github.com/the-omega-institute/trureturing/issues/38407#issuecomment-7348032082"))),
                DescribeRole.Theorem))));
}
