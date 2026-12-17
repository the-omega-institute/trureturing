using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation;

internal sealed class TimeEnergyDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeEnergy";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Time derivatives of the stationary contact energy",
        H("Time derivatives of the stationary contact energy"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("stationary-contact-germ"),
                DeclarationHandle.Create(Module + ".stationary_contact_germ"),
                H("Stationary branch uniqueness near contact"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A continuous stationary solution through the contact point agrees locally with the canonical smooth branch. Its zero-time slice is (k,w)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("actual-cutoff-contact-root-of-ratio"),
                DeclarationHandle.Create(Module + ".actual_cutoff_contact_root_of_ratio"),
                H("The contact pair has zero gap"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The smooth quotient identifies the gap off the contact curve. Continuity extends the zero-gap relation to the curve itself."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("contact-ratio-at-zero"),
                DeclarationHandle.Create(Module + ".contact_ratio_at_zero"),
                H("Value of the contact quotient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Along the punctured zero-time slice the quotient is one. Continuity gives that value at the contact point."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stationary-branch-time-jet"),
                DeclarationHandle.Create(Module + ".stationary_branch_time_jet"),
                H("Time velocity of the stationary pair"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("At zero time, differentiation of the stationary gradient equations gives the two depth velocities for nearby w."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("actual-energy-chart-time-jet"),
                DeclarationHandle.Create(Module + ".actual_energy_chart_time_jet"),
                H("Derivative of the moving-offset energy"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The derivative has diagonal terms 7kH and 7kD, a cross term and a cubic term from the chart offset. Motion of the direction adds the differential of the contact quadratic form."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("actual-cutoff-face-level-time-jet"),
                DeclarationHandle.Create(Module + ".actual_cutoff_face_level_time_jet"),
                H("Time derivative of the face level"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("At u=D/(H+D), the derivative of the face level is 9ka−2E₁₂u(1−u)+(4H/(3k))W′(0)u³. The changing face direction contributes 2ka."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/SmoothData"))
        ]));
}
