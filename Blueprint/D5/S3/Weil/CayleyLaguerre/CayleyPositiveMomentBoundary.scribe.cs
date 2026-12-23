using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.CayleyLaguerre;

internal sealed class CayleyPositiveMomentBoundaryDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How does the support of an anchored model constrain its first two moment errors?",
        H("Positive moment budgets at boundary models"),
        Blocks(
            Paragraph(Text("The third-harmonic energy gap contains corrections from the first two observed moments. Restricting the source to nonnegative weights changes which moment perturbations are possible when several model locations coincide.")),
            Describe.Lean(DescribeId.Create("coalesced-positive-budget"),
                DeclarationHandle.Create("D5/S3/Weil/CayleyLaguerre/CayleyPositiveMomentBoundary.coalesced_positive_budget"),
                H("One moment is sufficient at a collapsed positive model"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("coalescedLaw"),Open,F.Id("reading"),Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Collapse the three model anchors at 1 and let their three real weights sum to one. These model weights may have either sign. For any finite unit-circle source with nonnegative real weights summing to one, the absolute cubic energy residual is at most 30 times the negative real part of the first moment error, and hence at most 30 times its modulus. Equality in either bound occurs exactly when every positive-mass atom is at 1 or −1. Even among strictly positive distinct three-node sources anchored at 1, every finite nonnegative second-error allowance requires first coefficient at least 30.")),
                    Paragraph(Text("Write X=1−Re m₁ and Y=1−Re m₂. Each unit point satisfies 0≤1−Re z²≤4(1−Re z). Averaging gives 0≤Y≤4X. The residual is 30X−12Y, whose absolute value is at most 30X. Equality requires Y=0. The distinct anchors 1,−1,i with weights t,1−2t,t have residual tending to 60 while the first error tends to −2 and the second tends to zero.")),
                    Paragraph(Text("For a finite packet of nontrivial zeta zeros with nonnegative source weights summing to one, the frozen theorem riemannHypothesis in D5.S3.Zeros.GRH supplies the RiemannHypothesis argument. For ρᵢ=1/2+iγᵢ, the Cayley critical-line criterion gives a unit phase zᵢ. Put uᵢ=1/4+γᵢ². The frozen theorem two_hundred_forty_le_norm_prod_of_riemannZeta_eq_zero_of_re_eq_half in D5.S3.Weil.Mertens.Cryptids.VonMangoldtCount.Foundation gives 240≤‖ρᵢ−1‖·‖ρᵢ‖·‖ρᵢ+1‖. Squaring yields uᵢ²(uᵢ+2)≥57600. The real displacement xᵢ=1−Re zᵢ=1/(2uᵢ) therefore satisfies 460800xᵢ³≤1+4xᵢ. The packet may include repeated zeros and zero weights.")),
                    Paragraph(Text("Let c be the unique positive root of 460800c³=1+4c. A positive scalar t satisfies the cubic inequality exactly when t≤c, so c is the endpoint allowed by the product estimate. Write X=Σᵢpᵢxᵢ=−Re Δm₁ and Q=Σᵢpᵢxᵢ². The total cubic energy E and measured gap G satisfy G−E=18X−24Q. At the endpoint Q≤cX and G−E≥(18−24c)X. For every positive b with 1+4b<460800b³, every xᵢ<b, Q<bX and G−E>(18−24b)X. In particular b=2/151 gives (18−48/151)X<G−E<18X. Each atom contributes at most E, which lies strictly below G. An atom contributes positive energy exactly when its weight is positive."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("two-support-sensitivity"),
                DeclarationHandle.Create("D5/S3/Weil/CayleyLaguerre/CayleyPositiveMomentBoundary.two_support_sensitivity"),
                H("The positive directions at a two-point model"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("twoSupportLaw"),Open,F.Id("reading"),Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Give the east point 1 and one other circle point positive masses summing to one. The second point has real stereographic coordinate x by the circle-node coverage theorem. Divide the second mass by (1+x²)² to obtain A. In the real moment coordinates (a,b,c,d), the model is (A,Ax,Ax²,Ax³). Its first two complex moments are 1−2(a+c)+2i(b+d) and 1−8c+4i(d−b). A direction (α,β,γ,δ) permits a positive step to three positive distinct nodes with the east point fixed if and only if L=γ−2xβ+x²α is positive. For L>0 every sufficiently small positive step is possible.")),
                    Paragraph(Text("The mean square of (Im z−x(1−Re z))/2 is the moment functional c−2xb+x²a. It is zero on the two model points and strictly positive on an injective triple with positive weights. In the reverse direction the leading two-by-two and three-by-three moment determinants at a step e equal e times polynomials whose values at zero are A L and the east mass times A L. The anchored quadrature supplies a design wherever both determinants are positive.")),
                    Paragraph(Text("The absolute error estimate is invariant under reversing both first- and second-moment directions. This gives the same bound on the negative side, and tangential vectors follow by limits of inward vectors. Thus whenever the three-slot model is anchored at the east point, has positive masses summing to one, and has at least two distinct unit locations, the sharp coefficients on positive distinct anchored source triples are again 2|C₁| and 2|C₂|."))),
                DescribeRole.Theorem))));
}
