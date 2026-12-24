using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Asymptotics;

internal sealed class SpectralBandMinimaxDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Analytic/Asymptotics/SpectralBandMinimax";
    private const string Digest = "A finite phase band imposes a sharp two-time cosine-defect minimax bound.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Sharp two-time minimax error in a finite phase band"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("spectral-band-minimax"),
                DeclarationHandle.Create(Gid + ".spectral_band_minimax"),
                H("Sharp band-edge bound and optimal two-time error"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let b, S and R be real numbers with 0 < b < π, S ≥ 0 and R ≥ 0. "
                        + "Write D = 1−cos(b), d = 1−cos(b/2), c = d/D and assume R ≥ cS. "
                        + "On a finite index type, let w(i) be nonnegative real weights summing to one "
                        + "and u(i) real phases satisfying |u(i)| ≤ b. Define "
                        + "Lfull = ∑ᵢ w(i)(1−cos(u(i))) and Lhalf = ∑ᵢ w(i)(1−cos(u(i)/2)). "
                        + "Then Lhalf ≤ c Lfull. The maximum of |Lfull−S| and |Lhalf−R| "
                        + "is at least E = max((R−cS)/(1+c), max(S−D,R−d)). "
                        + "There exists p in [0,1] for which max(|pD−S|,|pd−R|) = E.")),
                    Paragraph(Text(
                        "Cosine monotonicity on [0,π] bounds Lfull by D and Lhalf by d. "
                        + "The identity 1−cos(u) = 2(1+cos(u/2))(1−cos(u/2)) "
                        + "gives the sharper relation Lhalf ≤ c Lfull by summing a pointwise "
                        + "inequality with nonnegative weights. If both losses have errors at most e, "
                        + "then R−e ≤ Lhalf ≤ c Lfull ≤ c(S+e). Together with the "
                        + "two individual upper bounds on the losses, this implies e ≥ E.")),
                    Paragraph(Text(
                        "The optimal edge weight is p = min(1,(S+R)/(D+d)). "
                        + "If S+R ≤ D+d, the two signed errors pD−S and R−pd are equal "
                        + "and nonnegative. Otherwise p = 1 and the maximum absolute error "
                        + "equals max(S−D,R−d). In the finite cosine model the edge weight "
                        + "can be realized by weight p at phase b and weight 1−p at zero. "
                        + "The same losses arise when p is split equally between phases b and −b. "
                        + "These are bounds on real cosine defects for a finite normalized spectral "
                        + "distribution and prescribed two-time targets."))),
                DescribeRole.Theorem))));
}
