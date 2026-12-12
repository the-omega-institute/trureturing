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
                H("The scalar mode changes along a nondecreasing prefix of span at most one "
                    + "period sum to at most one half"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(
                    LibraryNoteRef.Create("D5/L/LinearAlgebra/loning2026uniformwidth")),
                Blocks(Paragraph(Text("Only the samples from index zero through the last index "
                    + "enter the bound. For each integer mode these samples advance through an "
                    + "interval whose endpoints are the first and last rescaled samples. The span "
                    + "condition keeps the intervals ordered across modes. Add the variation on "
                    + "finitely many of them in order, then take the supremum over the "
                    + "finite families. The full-line variation bounds the result by one half. "
                    + "Evenness gives the same estimate for negative scale. At zero scale all "
                    + "frequency arguments are zero under Lean's division convention, so the "
                    + "bound is strict. It is also strict for a span shorter than one period. "
                    + "Extend the prefix to complete the period. At nonzero scale an alias on "
                    + "one side of the spectral maximum contributes a positive additional change.")),
                    Paragraph(Text("For a nonzero scale, a step from zero to one period reaches "
                    + "one half by telescoping the alias changes on the two half-lines. Returning "
                    + "from one period to zero doubles the sum while retaining the endpoint span. "
                    + "Advancing one more period also doubles the sum and retains monotonicity. "
                    + "These sharpness and necessity examples are analytic and have not been "
                    + "checked in Lean."))),
                DescribeRole.Theorem))));
}
