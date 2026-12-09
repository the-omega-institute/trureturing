using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic;

internal sealed class FiniteReadoutEnvelopeDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Analytic/FiniteReadoutEnvelope";
    private const string Digest = "A finite outcome energy budget fixes the sharp weighted readout remainder.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "evidence-not-specified-by-formal-manifest"),
        H("The sharp remainder of a weighted finite readout"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("sharp-finite-readout-envelope"),
                DeclarationHandle.Create(Gid + ".sharp_finite_readout_envelope"),
                H("Finite energy controls the change in the optimal weighted score"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Each candidate has primary score A−d and a transverse score. "
                        + "Contributions of finitely many outcomes bound the increase over "
                        + "the transverse reference V. Their change is bounded by L times "
                        + "the product of the two outcome norms. The first squared-norm "
                        + "sum is at most N and the second is at most d/g².")),
                    Paragraph(Text(
                        "Cauchy–Schwarz bounds the increase in the transverse score by "
                        + "K√d, with K=L√N/g. When weights 2−ε and ε are applied, "
                        + "the best possible improvement over (2−ε)A+εV is at most "
                        + "ε²K²/[4(2−ε)]. The baseline candidate gives the lower bound. "
                        + "The completed square also bounds the primary deficit of an optimizer.")),
                    Paragraph(Text(
                        "A one-outcome real model with two candidates realizes the upper "
                        + "bound. Its first energy is N and its second candidate has "
                        + "√d=εK/[2(2−ε)]. The theorem assumes L,N≥0, g>0 and 0≤ε<2. "
                        + "These give a positive energy-control coefficient and primary "
                        + "penalty, while allowing N or either gain factor to be zero."))),
                DescribeRole.Theorem))));
}
