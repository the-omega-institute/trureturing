using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Hankel;

internal sealed class CarlemanPhaseVariationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Analysis/Hankel/CarlemanPhaseVariation";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Scalar variation over a phase period",
        H("Scalar variation over a phase period"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("carleman-scalar-phase-variation"),
                DeclarationHandle.Create(Owner + ".carlemanSpectrum_phasePartitionVariation_le"),
                H("The sum of the scalar mode changes is at most one half"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(
                    LibraryNoteRef.Create("D5/L/LinearAlgebra/loning2026uniformwidth")),
                Blocks(Paragraph(Text("The adjacent samples for each integer mode lie in its own "
                    + "frequency interval. Adjacent intervals meet at their endpoints. Add the "
                    + "variation on finitely many of them in order, then take the supremum over the "
                    + "finite families. The full-line variation bounds the result by one half. "
                    + "Evenness gives the same estimate for negative scale. At zero scale all "
                    + "frequency arguments are zero under Lean's division convention."))),
                DescribeRole.Theorem))));
}
