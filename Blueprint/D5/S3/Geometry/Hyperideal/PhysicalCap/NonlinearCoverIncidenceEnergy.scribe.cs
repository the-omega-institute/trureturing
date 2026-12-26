using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;

internal sealed class NonlinearCoverIncidenceEnergyDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Nonlinear owner-incidence sensitivity energy",
        H("Nonlinear owner-incidence sensitivity energy"), Blocks(
            Describe.Lean(DescribeId.Create("nonlinear-occurrence-energy-locality"),
                DeclarationHandle.Create(
                    "D5/S3/Geometry/Hyperideal/PhysicalCap/NonlinearCoverIncidenceEnergy.occurrence_energy_locality"),
                H("Exact owner-incidence weighted exponential error bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a finite owner-incidence map, each owner may have a different certified separation " +
                    "depth in the existing away predicate. The general nonlinear observation estimate and " +
                    "the frozen occurrence-square identity give a degree-weighted squared error bound, " +
                    "summed over actual incidences rather than a single owner. The update maps, their " +
                    "contraction, and their observation locality are explicit hypotheses. This is an " +
                    "owner-incidence interface estimate, not a kernel proof of the hyperideal interval " +
                    "derivative certificate or global curvature realization."))), DescribeRole.Theorem))));
}
