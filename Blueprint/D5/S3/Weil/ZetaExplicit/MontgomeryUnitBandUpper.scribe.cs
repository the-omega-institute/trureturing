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
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(PairCorrelation),
                Blocks(
                    Paragraph(Text("The sum F(α,T) runs over ordered pairs of nontrivial zeta zeros "
                        + "with ordinates γ and γ′ in (0,T]. An ordinate of analytic multiplicity m "
                        + "contributes with weight m in each entry. Each pair contributes "
                        + "cos(α log T (γ − γ′)) multiplied by 4/(4 + (γ − γ′)²), "
                        + "and the total is multiplied by 2π/(T log T).")),
                    Paragraph(Text("There is an absolute positive constant C such that "
                        + "F(α,T) ≤ C(1 + log T exp(−2α log T)) for T ≥ 2 and 0 ≤ α ≤ 1. "
                        + "The endpoints of the frequency interval are included.")),
                    Paragraph(Text("The frozen riemannHypothesis identifies the real part of "
                        + "each nontrivial zero with 1/2. Reindexing by the canonical enumeration "
                        + "preserves the analytic multiplicities. The centered zero sum in the explicit formula "
                        + "is the full signed sum of Lemma 4 multiplied by exp(−it log x). "
                        + "This phase has unit modulus. The sum of Lemma 4 uses numerator 2, "
                        + "giving a factor 2π relative to the sum of unit Cauchy densities."),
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
                    Paragraph(Text("If Z is the integral over [0,T] of the squared norm of the full "
                        + "signed sum of Lemma 4, localization gives "
                        + "|(T log T) F/(2π) − Z/(2π)| ≤ D log³(T+3) for a positive constant D. "
                        + "Thus the error in (T log T) F is bounded by 2πD log³(T+3). "
                        + "The inequality log³(T+3) ≤ 108 T log T for T ≥ 2 absorbs this error "
                        + "after division by T log T.")),
                    Paragraph(Text("Theorem 1 and equations (1.1)–(1.4) of the cited paper give "
                        + "a stronger uniform asymptotic as T tends to infinity. On any bounded range "
                        + "2 ≤ T ≤ M, the finite zero count at M also bounds the pair sum. "
                        + "The proof here uses a square norm inequality for the four terms. "
                        + "A formal proof of the leading asymptotic and separate cross-term estimates "
                        + "remain open."))),
                DescribeRole.Theorem))));
}
