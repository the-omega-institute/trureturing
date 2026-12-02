using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class WeightedMedianAngularStabilityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How far must the error grow when an angular correction moves away from a preferred value?",
        H("Outward slopes of weighted absolute loss"),
        Blocks(
            Paragraph(Text("Let a finite family of locations rᵢ carry nonnegative weights wᵢ, and set L(x)=Σᵢ wᵢ|x−rᵢ|. At a chosen pivot x write W₋, W₀, W₊ for the total weights strictly below, equal to, and strictly above x. Moving right has outward slope R=W₋+W₀−W₊. Moving left has outward slope A=W₊+W₀−W₋, with distance increasing in the leftward direction. Both include the mass at the pivot with positive sign.")),
            Paragraph(Text("For the statement below, G means that both outward estimates Rd≤L(x+d)−L(x) and Ad≤L(x−d)−L(x) hold for every d≥0. E means that there exists one ε>0 for which both estimates are equalities for every 0≤d≤ε. U means that every real y≠x has L(y)>L(x).")),
            Describe.Lean(DescribeId.Create("sharp-median"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/WeightedMedianAngularStability.sharp_median"),
                H("Global growth, local equality and uniqueness at a weighted median"),
                StatementSource.FromAuthor(Disp(Seq(
                    F.Id("G"),Sp,Land,Sp,F.Id("E"),Sp,Land,Sp,Open,F.Id("U"),Sp,
                    Leftrightarrow,Sp,Open,D(0),Lt,F.Id("R"),Sp,Land,Sp,D(0),Lt,F.Id("A"),
                    Close,Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("The inequalities hold for every d≥0. There exists ε>0 such that both become equalities for every 0≤d≤ε. The pivot strictly minimizes L over all real numbers exactly when R and A are both positive. Each summand gives a supporting line on its ray. It agrees with that line up to the next location on that ray. Finiteness supplies a common positive distance on the two rays. If either outward slope vanishes, the corresponding segment is flat. A negative outward slope gives a strict decrease there. The conclusions include repeated locations, zero weights and an empty family.")),
                    Paragraph(Text("For example take locations −1,0,2 with weights 1,3,2 and pivot zero. The two outward slopes are R=2 and A=4, with L(0)=5. Moving right a distance 1 costs 2, whereas moving left the same distance costs 4. With weights 1,0,1 at the same locations, L is constant on [−1,2].")),
                    Paragraph(Text("In the six-prime readout example the frozen repository theorem riemannHypothesis : RiemannHypothesis in D5.S3.Zeros.GRH puts the nontrivial zeros on real part one half. Removing p^(−1/2) from the critical-line prime factor gives a unit phase. The distinct modeling inputs are a continuous height T uniform on [1000−h,1000+h], primes (2,3,5,7,11,13), and six conditionally independent signs with cosine means. The target delays the last two frequencies by π/2000 and the comparison rotates the same two phases by a common angle. A symmetric-window expansion about the matching central angle gives address discrepancies Bₐ−Vₐk for the order-h² angular correction k. The leading total variation is ½Σₐ|Bₐ−Vₐk|. Each Vₐ≠0 contributes location Bₐ/Vₐ with weight |Vₐ|/2. A zero Vₐ adds a constant. For this input the optimum occurs at the location of address 50 (prime 2 is the most significant bit). The outward left and right slopes there are approximately 0.0054415652 and 0.0068692451. The theorem makes an angular displacement d increase this limiting loss by at least the corresponding slope times d. The normalized coefficients and their bounds come from the linked window calculation. https://github.com/the-omega-institute/trureturing/issues/38350#issuecomment-7344580653"))),
                DescribeRole.Theorem))));
}
