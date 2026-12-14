using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.ProjectiveDepth;

internal sealed class RealProbeFibersDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/ProjectiveDepth/RealProbeFibers";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026projectivedepth");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rational representatives of real observation fibers", H("Rational representatives of real observation fibers"), Blocks(
            Describe.Lean(DescribeId.Create("real-probe-fibers-rational"),
                DeclarationHandle.Create(Owner + ".real_probe_fibers_rational"),
                H("Every nonzero real probe has the same fibers as a rational one"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text("Record the signs and zero tests of the finitely many quaternion output differences. A rational probe with the same pattern gives exactly the same observed coincidences."))),
                DescribeRole.Theorem))));
}
