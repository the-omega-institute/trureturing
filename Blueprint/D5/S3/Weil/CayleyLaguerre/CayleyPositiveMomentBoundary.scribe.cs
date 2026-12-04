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
            Paragraph(Text("The third-harmonic energy gap contains corrections from the first two observed moments. Restricting the source to positive weights changes which moment perturbations are possible when several model locations coincide.")),
            Describe.Lean(DescribeId.Create("coalesced-positive-budget"),
                DeclarationHandle.Create("D5/S3/Weil/CayleyLaguerre/CayleyPositiveMomentBoundary.coalesced_positive_budget"),
                H("One moment is sufficient at a collapsed positive model"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("coalescedLaw"),Open,F.Id("reading"),Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Collapse the three model anchors at 1 and let their three real weights sum to one. These model weights may have either sign. For any finite unit-circle source with nonnegative real weights summing to one, the absolute cubic energy residual is at most 30 times the negative real part of the first moment error, and hence at most 30 times its modulus. Equality in either bound occurs exactly when every positive-mass atom is at 1 or −1. Even among strictly positive distinct three-node sources anchored at 1, every finite nonnegative second-error allowance requires first coefficient at least 30.")),
                    Paragraph(Text("Write X=1−Re m₁ and Y=1−Re m₂. Each unit point satisfies 0≤1−Re z²≤4(1−Re z). Averaging gives 0≤Y≤4X. The residual is 30X−12Y, whose absolute value is at most 30X. Equality requires Y=0. The distinct anchors 1,−1,i with weights t,1−2t,t have residual tending to 60 while the first error tends to −2 and the second tends to zero.")),
                    Paragraph(Text("For a finite positive normalized packet of nontrivial zeta zeros, the frozen theorem riemannHypothesis in D5.S3.Zeros.GRH supplies the critical line. Distinct zeros then have distinct unit Cayley phases different from 1. Two such phases exclude equality in the preceding estimate. With strictly positive source weights of total mass one and the same normalized model, the energy of either distinguished atom, less 30 times the first-moment error modulus, is strictly below the observed third-harmonic gap."))),
                DescribeRole.Theorem))));
}
