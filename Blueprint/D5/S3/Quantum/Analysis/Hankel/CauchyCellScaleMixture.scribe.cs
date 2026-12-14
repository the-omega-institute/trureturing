using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Hankel;

internal sealed class CauchyCellScaleMixtureDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Analysis/Hankel/CauchyCellScaleMixture";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/loning2026cauchycellstrictdecrease");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Scale mixture for the equal-cell Cauchy field",
        H("Scale mixture for the equal-cell Cauchy field"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cauchy-scale-density-mixture"),
                DeclarationHandle.Create(Owner + ".density_scale_mixture"),
                H("The signed scale identity holds at all positive widths"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Appendix H gives the mixture for increasing widths. Commuting the convolution and solving the identity gives the reversed ordering. Equal widths give an atom weight of one. The two-rate Fourier owner supplies the scalar convolution."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-scale-duration-mass"),
                DeclarationHandle.Create(Owner + ".exponentialMeasure_probability"),
                H("Positive exponential widths define probability measures"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The mass is the integral of the normalized causal density."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-scale-duration-null-sets"),
                DeclarationHandle.Create(Owner + ".exponentialMeasure_ae_iff"),
                H("The duration law and the positive ray have the same null sets"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The causal density is strictly positive on the open ray and vanishes on its complement."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-scale-duration-bochner-integral"),
                DeclarationHandle.Create(Owner + ".integral_exponentialMeasure_eq"),
                H("The duration integral has its ordinary density form"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Bochner integration under a measure with density gives integration against the real nonnegative weight."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-scale-all-phase-integrability"),
                DeclarationHandle.Create(Owner + ".modulatedPhaseSample_exponential_integrable"),
                H("Exponential averages exist at every output phase"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("In the Appendix H argument, the geometric bound controls the one-sided alias series and the compressed projection integral gives the other part. Circle representatives transport the bound to all phases."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-scale-circle-mixture"),
                DeclarationHandle.Create(Owner + ".equalCellCircleField_scale_mixture"),
                H("The physical circle field satisfies the signed scale identity at positive widths"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("In the Appendix H argument, the causal density identity transfers to both the alias sum and the continuous compression. The atom and modulated delay integral give the exact field for either ordering. Increasing widths give the convex mixture used to compare the profiles."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-scale-convex-profile"),
                DeclarationHandle.Create(Owner + ".profile_le_scale_average"),
                H("The larger width obeys the convex bound from the phase average"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For 0<a≤b, the profile at b is bounded by a/b times the profile at a plus 1−a/b times the phase average of the trace norm of the width-a field after averaging it under the width-b exponential law. The pointwise triangle inequality applied to the signed field identity gives this bound."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-scale-phase-mean-antitone"),
                DeclarationHandle.Create(Owner + ".profile_antitoneOn"),
                H("The equal-cell Cauchy mean is antitone for positive widths"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The atom has unchanged trace norm and the finite-measure phase estimate bounds the delay component. Their weights sum to one."))),
                DescribeRole.Theorem))));
}
