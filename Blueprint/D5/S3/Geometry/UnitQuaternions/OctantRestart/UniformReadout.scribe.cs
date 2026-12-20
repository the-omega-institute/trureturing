using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.OctantRestart;

internal sealed class OctantRestartUniformReadoutDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/UnitQuaternions/OctantRestart/UniformReadout.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026octantrestart");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Optimal directional events for uniform area", H("Optimal directional events for uniform area"), Blocks(
            Result("uniform-corner-density", "conditional_uniform_density", "The normalized conditional area density", "The Jacobian is a reciprocal cube. The total area of the retained cell supplies the quadratic normalization."),
            Result("uniform-corner-optimum", "corner_all_events_optimum", "The maximizing cap over all Borel events", "At positive depth the normalized density crosses one at the cube-root cut. The positive region maximizes the signed integral, and complements account for the absolute difference. At depth zero the density is one everywhere and every event has discrepancy zero."),
            Result("seven-corner-returns", "seven_returns_variation", "The exact variation after seven returns", "The positive cube root is two, giving a maximizing discrepancy of twenty-seven forty-ninths."),
            Result("uniform-corner-complement", "uniform_variation_complement", "The exact complement of uniform variation", "Subtract the exact uniform optimum from one to obtain the rational expression used in the rate."),
            Result("uniform-corner-rate", "uniform_variation_asymptotic", "The uniform complement rate", "Divide the exact complement formula by the leading powers of the positive cube root to compute the limit."))));

    private static DocumentBlock Result(string id, string declaration, string title, string content) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Owner + declaration),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(content))),
            DescribeRole.Theorem);
}
