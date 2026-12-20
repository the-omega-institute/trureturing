using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZetaExplicit;

internal sealed class MontgomeryUnitBandUpperDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Weil/ZetaExplicit/MontgomeryUnitBandUpper";

    private static readonly LibraryNoteRef PairCorrelation =
        LibraryNoteRef.Create("D5/L/Weil/baluyotgoldstonsuriajayaturnagebutterbaugh2024paircorrelation");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The actual Montgomery pair correlation has a uniform upper bound on the unit band.",
        H("Montgomery pair correlation on the unit frequency band"),
        Blocks(
            Describe.Lean(DescribeId.Create("actual-montgomery-unit-band-upper"),
                DeclarationHandle.Create(Owner + ".actual_montgomery_unit_band_upper"),
                H("Uniform upper bound for the actual zeta zeros"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(PairCorrelation),
                Blocks(
                    Paragraph(Text("There is an absolute positive constant C such that "
                        + "F(α,T) ≤ C(1 + log T exp(−2α log T)) for T ≥ 2 and 0 ≤ α ≤ 1. "
                        + "The endpoints of the frequency interval are included.")),
                    Paragraph(Text("The frozen riemannHypothesis identifies the real part of "
                        + "each nontrivial zero with 1/2. Reindexing by the canonical enumeration "
                        + "preserves the analytic multiplicities. The centered explicit formula "
                        + "and the full Cauchy sum differ by the common unit phase exp(−it log x)."),
                        Ref("D5/S3/Zeros/GRH"),
                        Ref("D5/S3/Analytic/Oscillation/MontgomeryCauchyInterior")),
                    Paragraph(Text("With x = exp(α log T), the four squared component norms are "
                        + "integrable on [0,T]. The forward prime estimate contributes at scale T log T. "
                        + "The pole estimate gives an integrated bound of order x. The reflected "
                        + "prime series and the centered Gamma estimate give bounds of order "
                        + "T/x² and T(1 + log²(T+2)/x²), respectively."),
                        Ref("D5/S3/Weil/ZetaExplicit/MontgomeryFullFormula"),
                        Ref("D5/S3/Weil/ZetaExplicit/MontgomeryForwardPrimeEnergy"),
                        Ref("D5/S3/Weil/ZetaExplicit/MontgomeryGammaRemainder"),
                        Ref("D5/S3/Weil/ZetaExplicit/MontgomeryPoleReflection")),
                    Paragraph(Text("The localization error is bounded by a constant times "
                        + "log³(T+3), which is at most 108 T log T for T ≥ 2. The bound uses "
                        + "a square norm inequality for the four terms. The leading asymptotic "
                        + "and the separate contributions of the cross terms remain open here."))),
                DescribeRole.Theorem))));
}
