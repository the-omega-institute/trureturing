using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.GramGeometry;

internal sealed class AnchoredFiveByFiveDefectSpectrumDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The reference spectrum and the leading-eigenvalue defect of a fixed real Gram perturbation.",
        H("Spectrum of the fixed five-by-five Gram perturbation"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("anchored-five-by-five-defect-perturbation-ratio"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveDefectSpectrum.concrete_perturbation_ratio_of_pos_lt_quarter"),
                H("Leading-eigenvalue defect ratio"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "On Fin 5 × Fin 5, let S and W be the real casts of the fixed rational matrices " +
                        "SQ = I + A + C + D and WQ = (2/25)A + (1/10)C + (1/25)D. Write R(t) = S − tW. " +
                        "The decreasing raw spectrum of S is 5, 4, 4, 4, 2, 2, 2, 2 followed by 17 zeros. " +
                        "For 0 < t < 1/4, the real symmetric Weyl bound separates the top root of the " +
                        "invariant plane from the second eigenvalue of R(t).")),
                    Paragraph(Text(
                        "For 0 < t < 1/4, let h = 5 − λmax(R(t)). Then h > 0 and " +
                        "125/44 < ‖S − R(t)‖²_F/h² ≤ 125/44 + t/100. " +
                        "The squared Frobenius numerator is (44/125)t²."))),
                DescribeRole.Theorem))));
}
